import OMAStatements.S_mo_23163
-- Schmidt subspace theorem, adapted for Lean 4.33.1 from
-- https://github.com/fbarroero/heights/tree/de7138dce35b3eaa60ef862af8f42fe5f7664811/Heights/SubspaceTheorem
-- Compound
section
open Matrix Set.powersetCard
namespace Schmidt
variable {ι R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]
noncomputable def compound (L : Matrix ι ι R) (m : ℕ) :
    Matrix (Set.powersetCard ι m) (Set.powersetCard ι m) R :=
  Matrix.of fun s t ↦ (L.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det
omit [Fintype ι] in
lemma compound_apply (L : Matrix ι ι R) (m : ℕ) (s t : Set.powersetCard ι m) :
    compound L m s t = (L.submatrix (ofFinEmbEquiv.symm s) (ofFinEmbEquiv.symm t)).det := rfl
theorem compound_eq_toMatrix_map (L : Matrix ι ι R) (m : ℕ) :
    compound L m = LinearMap.toMatrix ((Pi.basisFun R ι).exteriorPower m)
      ((Pi.basisFun R ι).exteriorPower m) (exteriorPower.map m (Matrix.toLin' L)) := by
  ext s t
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMultiDual_apply_ιMulti, compound_apply, ← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.toLin'_apply]
theorem compound_one (m : ℕ) : compound (1 : Matrix ι ι R) m = 1 := by
  rw [compound_eq_toMatrix_map, Matrix.toLin'_one, exteriorPower.map_id, LinearMap.toMatrix_id]
theorem compound_mul (L M : Matrix ι ι R) (m : ℕ) :
    compound (L * M) m = compound L m * compound M m := by
  simp only [compound_eq_toMatrix_map, Matrix.toLin'_mul, exteriorPower.map_comp,
    LinearMap.toMatrix_comp _ ((Pi.basisFun R ι).exteriorPower m)]
theorem compound_det_ne_zero {K : Type*} [Field K] (L : Matrix ι ι K) (hL : L.det ≠ 0) (m : ℕ) :
    (compound L m).det ≠ 0 := by
  refine Matrix.det_ne_zero_of_right_inverse (B := compound L⁻¹ m) ?_
  rw [← compound_mul, Matrix.mul_nonsing_inv L (Ne.isUnit hL), compound_one]
omit [Fintype ι] in
theorem isAlgebraic_compound (L : Matrix ι ι ℝ) (hL : ∀ i j, IsAlgebraic ℚ (L i j)) (m : ℕ)
    (s t : Set.powersetCard ι m) : IsAlgebraic ℚ (compound L m s t) := by
  rw [isAlgebraic_iff_isIntegral, ← mem_integralClosure_iff, compound_apply, Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ ↦ ?_
  rw [Units.smul_def]
  refine Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun i _ ↦ ?_) _
  rw [mem_integralClosure_iff, ← isAlgebraic_iff_isIntegral]
  exact hL _ _
end Schmidt
end
-- Defs
section
open Matrix
namespace Schmidt
variable {ι κ : Type*} [Fintype ι]
def eval (L : Matrix κ ι ℝ) (x : ι → ℤ) : κ → ℝ :=
  L *ᵥ fun j ↦ (x j : ℝ)
lemma eval_apply (L : Matrix κ ι ℝ) (x : ι → ℤ) (i : κ) : eval L x i = ∑ j, L i j * x j := rfl
@[simp]
lemma eval_zero (L : Matrix κ ι ℝ) : eval L 0 = 0 := by
  ext i; simp [eval_apply]
lemma eval_add (L : Matrix κ ι ℝ) (x y : ι → ℤ) : eval L (x + y) = eval L x + eval L y := by
  ext i; simp [eval_apply, mul_add, Finset.sum_add_distrib]
lemma eval_neg (L : Matrix κ ι ℝ) (x : ι → ℤ) : eval L (-x) = -eval L x := by
  ext i; simp [eval_apply]
lemma eval_smul (L : Matrix κ ι ℝ) (k : ℤ) (x : ι → ℤ) : eval L (k • x) = (k : ℝ) • eval L x := by
  ext i; simp [eval_apply, Finset.mul_sum, mul_left_comm]
def solutionSet (L : Matrix ι ι ℝ) (ε : ℝ) : Set (ι → ℤ) :=
  {x | |∏ i, eval L x i| ≤ ‖x‖ ^ (-ε)}
lemma mem_solutionSet {L : Matrix ι ι ℝ} {ε : ℝ} {x : ι → ℤ} :
    x ∈ solutionSet L ε ↔ |∏ i, eval L x i| ≤ ‖x‖ ^ (-ε) := Iff.rfl
def CoveredByProperSubspaces (S : Set (ι → ℤ)) : Prop :=
  ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
    ∀ x ∈ S, ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V
namespace CoveredByProperSubspaces
variable {S S' : Set (ι → ℤ)}
omit [Fintype ι] in
lemma mono (h : CoveredByProperSubspaces S') (hS : S ⊆ S') : CoveredByProperSubspaces S := by
  obtain ⟨T, hT, h⟩ := h
  exact ⟨T, hT, fun x hx ↦ h x (hS hx)⟩
omit [Fintype ι] in
lemma empty : CoveredByProperSubspaces (∅ : Set (ι → ℤ)) :=
  ⟨∅, by simp, by simp⟩
omit [Fintype ι] in
lemma union (h : CoveredByProperSubspaces S) (h' : CoveredByProperSubspaces S') :
    CoveredByProperSubspaces (S ∪ S') := by
  classical
  obtain ⟨T, hT, h⟩ := h
  obtain ⟨T', hT', h'⟩ := h'
  refine ⟨T ∪ T', fun V hV ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Finset.mem_union.mp hV with hV | hV
    exacts [hT V hV, hT' V hV]
  · rcases hx with hx | hx
    · obtain ⟨V, hV, hxV⟩ := h x hx
      exact ⟨V, Finset.mem_union_left _ hV, hxV⟩
    · obtain ⟨V, hV, hxV⟩ := h' x hx
      exact ⟨V, Finset.mem_union_right _ hV, hxV⟩
omit [Fintype ι] in
lemma biUnion {α : Type*} (s : Finset α) (S : α → Set (ι → ℤ))
    (h : ∀ i ∈ s, CoveredByProperSubspaces (S i)) :
    CoveredByProperSubspaces (⋃ i ∈ s, S i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using empty
  | insert a s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
omit [Fintype ι] in
lemma iUnion {α : Type*} [Finite α] (S : α → Set (ι → ℤ))
    (h : ∀ i, CoveredByProperSubspaces (S i)) : CoveredByProperSubspaces (⋃ i, S i) := by
  have := Fintype.ofFinite α
  simpa using biUnion Finset.univ S fun i _ ↦ h i
lemma of_real_form (c : ι → ℝ) (hc : c ≠ 0) :
    CoveredByProperSubspaces {x : ι → ℤ | ∑ i, c i * x i = 0} := by
  classical
  let f : (ι → ℚ) →ₗ[ℚ] ℝ := ∑ i, (LinearMap.toSpanSingleton ℚ ℝ (c i)) ∘ₗ (LinearMap.proj i)
  have hf (v : ι → ℚ) : f v = ∑ i, c i * (v i : ℝ) := by
    simp [f, LinearMap.sum_apply, Rat.smul_def, mul_comm]
  refine ⟨{LinearMap.ker f}, fun V hV htop ↦ ?_, fun x hx ↦ ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · rw [Finset.mem_singleton] at hV
    subst hV
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hc
    have : Pi.single j (1 : ℚ) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hf, Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp)] at this
    exact hj (by simpa using this)
  · rw [LinearMap.mem_ker, hf]
    simpa using hx
lemma of_dotProduct (c : ι → ℤ) (hc : c ≠ 0) :
    CoveredByProperSubspaces {x : ι → ℤ | c ⬝ᵥ x = 0} := by
  have hc' : (fun i ↦ (c i : ℝ)) ≠ 0 := fun h ↦ hc <| by
    ext i
    simpa using congrFun h i
  refine (of_real_form _ hc').mono fun x hx ↦ ?_
  have : ((c ⬝ᵥ x : ℤ) : ℝ) = 0 := by rw [hx]; simp
  simpa [dotProduct] using this
lemma of_normals (T : Finset (ι → ℤ)) (hT : ∀ c ∈ T, c ≠ 0)
    (h : ∀ x ∈ S, ∃ c ∈ T, c ⬝ᵥ x = 0) : CoveredByProperSubspaces S := by
  refine (biUnion T (fun c ↦ {x : ι → ℤ | c ⬝ᵥ x = 0}) fun c hc ↦
    of_dotProduct c (hT c hc)).mono fun x hx ↦ ?_
  obtain ⟨c, hc, hcx⟩ := h x hx
  exact Set.mem_biUnion hc hcx
lemma singleton [Nontrivial ι] (x : ι → ℤ) : CoveredByProperSubspaces {x} := by
  classical
  refine ⟨{Submodule.span ℚ {fun i ↦ (x i : ℚ)}}, fun V hV htop ↦ ?_, fun y hy ↦
    ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · rw [Finset.mem_singleton] at hV
    subst hV
    have h1 := finrank_span_finset_le_card (R := ℚ) ({fun i ↦ (x i : ℚ)} : Finset (ι → ℚ))
    rw [Set.finrank, Finset.coe_singleton, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Finset.card_singleton] at h1
    exact absurd h1 (not_le.mpr Fintype.one_lt_card)
  · rw [Set.mem_singleton_iff.mp hy]
    exact Submodule.mem_span_singleton_self _
lemma of_finite [Nontrivial ι] (hS : S.Finite) : CoveredByProperSubspaces S := by
  have := (biUnion hS.toFinset (fun x ↦ {x}) fun x _ ↦ singleton x)
  refine this.mono fun x hx ↦ ?_
  simpa using hx
end CoveredByProperSubspaces
def box (L : Matrix κ ι ℝ) (a : κ → ℝ) : Set (ι → ℤ) :=
  {x | ∀ i, |eval L x i| ≤ a i}
lemma mem_box {L : Matrix κ ι ℝ} {a : κ → ℝ} {x : ι → ℤ} :
    x ∈ box L a ↔ ∀ i, |eval L x i| ≤ a i := Iff.rfl
lemma zero_mem_box {L : Matrix κ ι ℝ} {a : κ → ℝ} (ha : ∀ i, 0 ≤ a i) : 0 ∈ box L a := by
  simpa [mem_box] using ha
lemma neg_mem_box {L : Matrix κ ι ℝ} {a : κ → ℝ} {x : ι → ℤ} (hx : x ∈ box L a) :
    -x ∈ box L a := by
  simpa [mem_box, eval_neg] using hx
noncomputable def size [Fintype κ] (a : κ → ℝ) : ℝ :=
  ⨆ i, max (a i) (a i)⁻¹
section size
variable [Fintype κ] {a : κ → ℝ}
lemma le_size (a : κ → ℝ) (i : κ) : a i ≤ size a :=
  (le_max_left _ _).trans (le_ciSup (f := fun i ↦ max (a i) (a i)⁻¹) (Finite.bddAbove_range _) i)
lemma inv_le_size (a : κ → ℝ) (i : κ) : (a i)⁻¹ ≤ size a :=
  (le_max_right _ _).trans (le_ciSup (f := fun i ↦ max (a i) (a i)⁻¹) (Finite.bddAbove_range _) i)
lemma size_le [Nonempty κ] {B : ℝ} (h : ∀ i, a i ≤ B) (h' : ∀ i, (a i)⁻¹ ≤ B) : size a ≤ B :=
  ciSup_le fun i ↦ max_le (h i) (h' i)
lemma one_le_size [Nonempty κ] (ha : ∀ i, 0 < a i) : 1 ≤ size a := by
  obtain ⟨i⟩ := ‹Nonempty κ›
  rcases le_total 1 (a i) with h | h
  · exact h.trans (le_size a i)
  · exact ((one_le_inv₀ (ha i)).mpr h).trans (inv_le_size a i)
lemma inv_size_le (ha : ∀ i, 0 < a i) (i : κ) : (size a)⁻¹ ≤ a i := by
  have := inv_le_size a i
  exact inv_le_of_inv_le₀ (ha i) this
end size
end Schmidt
end
-- Minkowski
section
open Matrix
namespace Schmidt
variable {ι : Type*} [Fintype ι]
noncomputable def castLin : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) :=
  ((Int.castAddHom ℝ).compLeft ι).toIntLinearMap
omit [Fintype ι] in
@[simp]
lemma castLin_apply (x : ι → ℤ) (i : ι) : castLin x i = (x i : ℝ) := rfl
omit [Fintype ι] in
lemma castLin_injective : Function.Injective (castLin : (ι → ℤ) → (ι → ℝ)) := by
  intro x y h
  ext i
  simpa using congrFun h i
lemma castLin_mem_span (x : ι → ℤ) :
    castLin x ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨x, ?_⟩
  ext i
  simp [Finset.sum_apply, Pi.single_apply]
lemma setFinrank_le_finrank (S : Set (ι → ℤ)) (V : Submodule ℝ (ι → ℝ))
    (h : ∀ x ∈ S, castLin x ∈ V) : Set.finrank ℤ S ≤ Module.finrank ℝ V := by
  have hdisc : DiscreteTopology (Submodule.span ℤ (castLin '' S)) := by
    have hle : Submodule.span ℤ (castLin '' S) ≤
        Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) :=
      Submodule.span_le.mpr (by rintro _ ⟨x, -, rfl⟩; exact castLin_mem_span x)
    exact DiscreteTopology.of_continuous_injective (f := Submodule.inclusion hle)
      (continuous_subtype_val.subtype_mk _) (Submodule.inclusion_injective hle)
  have h1 : Set.finrank ℤ S = Set.finrank ℤ (castLin '' S) := by
    rw [Set.finrank, Set.finrank, Submodule.span_image]
    exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ castLin_injective _)
  rw [h1, ← Real.finrank_eq_int_finrank_of_discrete hdisc, Set.finrank]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact h x hx))
lemma exists_greedy (F : (ι → ℤ) → ℝ) (hfin : ∀ R, {x | F x ≤ R}.Finite) :
    ∃ g : Fin (Fintype.card ι) → ι → ℤ, Monotone (F ∘ g) ∧ LinearIndependent ℝ (castLin ∘ g) ∧
      ∀ j x, F x < F (g j) → castLin x ∈ Submodule.span ℝ (castLin ∘ g '' Set.Iio j) := by
  classical
  have himg : ∀ (g : ℕ → ι → ℤ) (m : ℕ),
      (castLin ∘ g) '' Set.Iio m = Set.range fun i : Fin m ↦ castLin (g i) := by
    intro g m
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
  have key : ∀ m, m ≤ Fintype.card ι → ∃ g : ℕ → ι → ℤ,
      (∀ i j, i ≤ j → j < m → F (g i) ≤ F (g j)) ∧
      LinearIndependent ℝ (fun i : Fin m ↦ castLin (g i)) ∧
      ∀ j < m, ∀ x, F x < F (g j) → castLin x ∈ Submodule.span ℝ (castLin ∘ g '' Set.Iio j) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨fun _ ↦ 0, fun _ _ _ h ↦ absurd h (Nat.not_lt_zero _), linearIndependent_empty_type,
        fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨g, h1, h2, h3⟩ := ih (by omega)
      set V := Submodule.span ℝ (Set.range fun i : Fin m ↦ castLin (g i)) with hV
      have hex : ∃ x : ι → ℤ, castLin x ∉ V := by
        by_contra! h
        have htop : V = ⊤ := by
          rw [eq_top_iff, ← (Pi.basisFun ℝ ι).span_eq, Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          have : (Pi.basisFun ℝ ι) i = castLin (Pi.single i 1) := by
            ext k
            simp [Pi.single_apply]
          rw [SetLike.mem_coe, this]
          exact h _
        have hle : Module.finrank ℝ V ≤ m := by
          have := finrank_range_le_card (R := ℝ) fun i : Fin m ↦ castLin (g i)
          rwa [Set.finrank, Fintype.card_fin] at this
        rw [htop, finrank_top, Module.finrank_fintype_fun_eq_card] at hle
        omega
      obtain ⟨x₀, hx₀⟩ := hex
      obtain ⟨a, ⟨haC, -⟩, hamin⟩ := Set.exists_min_image
        ({x | castLin x ∉ V} ∩ {x | F x ≤ F x₀}) F ((hfin _).subset Set.inter_subset_right)
        ⟨x₀, hx₀, show F x₀ ≤ F x₀ from le_refl _⟩
      have hmin : ∀ y, castLin y ∉ V → F a ≤ F y := fun y hy ↦ by
        by_cases hy' : F y ≤ F x₀
        · exact hamin y ⟨hy, hy'⟩
        · exact (hamin x₀ ⟨hx₀, show F x₀ ≤ F x₀ from le_refl _⟩).trans (le_of_not_ge hy')
      have hVi : ∀ i ≤ m, Submodule.span ℝ (castLin ∘ g '' Set.Iio i) ≤ V := fun i hi ↦ by
        rw [hV, ← himg]
        exact Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hi))
      have hga : ∀ i < m, F (g i) ≤ F a := fun i hi ↦ by
        by_contra! hlt
        exact haC (hVi i hi.le (h3 i hi a hlt))
      let g' : ℕ → ι → ℤ := fun i ↦ if i < m then g i else a
      have hg'm : g' m = a := by simp [g']
      have hg'lt : ∀ i < m, g' i = g i := fun i hi ↦ by simp [g', hi]
      have hspan : ∀ j ≤ m, castLin ∘ g' '' Set.Iio j = castLin ∘ g '' Set.Iio j := fun j hj ↦
        Set.image_congr fun i hi ↦ by simp [hg'lt i (lt_of_lt_of_le hi hj)]
      refine ⟨g', fun i j hij hj ↦ ?_, ?_, fun j hj x hx ↦ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [hg'lt i (by omega), hg'lt j hj]
          exact h1 i j hij hj
        · rcases eq_or_lt_of_le hij with rfl | hi
          · exact le_refl _
          · rw [hg'lt i hi, hg'm]
            exact hga i hi
      · have : (fun i : Fin (m + 1) ↦ castLin (g' i)) =
            Fin.snoc (fun i : Fin m ↦ castLin (g i)) (castLin a) := by
          funext i
          refine Fin.lastCases ?_ (fun i ↦ ?_) i
          · simp [hg'm]
          · simp [hg'lt i i.2]
        rw [this]
        exact h2.finSnoc haC
      · rw [hspan j (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · rw [hg'lt j hj] at hx
          exact h3 j hj x hx
        · rw [hg'm] at hx
          rw [himg, ← hV]
          by_contra hxV
          exact absurd (hmin x hxV) (not_le.mpr hx)
  obtain ⟨g, h1, h2, h3⟩ := key _ le_rfl
  refine ⟨fun j ↦ g j, fun i j hij ↦ h1 i j hij j.2, h2, fun j x hx ↦ ?_⟩
  have : castLin ∘ (fun j : Fin (Fintype.card ι) ↦ g j) '' Set.Iio j =
      castLin ∘ g '' Set.Iio (j : ℕ) := by
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, lt_trans hi j.2⟩, hi, rfl⟩
  rw [this]
  exact h3 j j.2 x hx
lemma exists_linearMap_one_le (b : Fin (Fintype.card ι) → ι → ℝ) (lam : Fin (Fintype.card ι) → ℝ)
    (hmono : Monotone lam) (hpos : ∀ j, 0 < lam j) (W : Set (ι → ℝ))
    (hW : ∀ v ∈ W, ∀ k, v ∉ Submodule.span ℝ (b '' Set.Iio k) → lam k ≤ ‖v‖) :
    ∃ T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), LinearMap.det T = (∏ j, lam j)⁻¹ ∧
      ∀ v ∈ W, v ≠ 0 → 1 ≤ ∑ i, T v i ^ 2 := by
  classical
  let P : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ ι) = Fintype.card (Fin (Fintype.card ι)) := by
    simp
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis hfin (fun j ↦ P (b j))
  let D : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι :=
    e.toBasis.constr ℝ fun j ↦ (lam j)⁻¹ • e j
  have hD : ∀ u j, e.repr (D u) j = (lam j)⁻¹ * e.repr u j := by
    intro u j
    simp [D, Module.Basis.constr_apply_fintype, map_sum, map_smul, OrthonormalBasis.repr_self,
      Pi.single_apply, mul_comm]
  refine ⟨P.symm.toLinearMap ∘ₗ D ∘ₗ P.symm.symm.toLinearMap, ?_, ?_⟩
  · rw [LinearMap.det_conj, ← LinearMap.det_toMatrix e.toBasis, ← Finset.prod_inv_distrib]
    have : LinearMap.toMatrix e.toBasis e.toBasis D = Matrix.diagonal fun j ↦ (lam j)⁻¹ := by
      ext i j
      simp [LinearMap.toMatrix_apply, hD, Matrix.diagonal_apply]
    rw [this, Matrix.det_diagonal]
  · intro v hv hv0
    set w := e.repr (P v) with hw
    have hnorm : ∀ u : EuclideanSpace ℝ ι, ‖u‖ ^ 2 = ∑ j, (e.repr u j) ^ 2 := fun u ↦ by
      rw [← EuclideanSpace.real_norm_sq_eq, LinearIsometryEquiv.norm_map]
    have hsum : ∑ i, (P.symm (D (P v))) i ^ 2 = ∑ j, ((lam j)⁻¹ * w j) ^ 2 := by
      have : ∑ i, (P.symm (D (P v))) i ^ 2 = ‖D (P v)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; rfl
      rw [this, hnorm]
      simp_rw [hD, hw]
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.symm_symm]
    rw [hsum]
    have hw0 : w ≠ 0 := by
      intro h
      apply hv0
      have : P v = 0 := e.repr.injective (by rw [← hw, h, map_zero])
      simpa using congrArg P.symm this
    obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
      by_contra! h
      exact hw0 (by ext j; simpa using h j)
    set K := Finset.univ.filter fun j ↦ w j ≠ 0
    have hK : K.Nonempty := ⟨j₀, by simp [K, hj₀]⟩
    set k := K.max' hK
    have hwk : w k ≠ 0 := by simpa [K] using K.max'_mem hK
    have hwj : ∀ j, k < j → w j = 0 := fun j hj ↦ by
      by_contra h
      exact absurd (K.le_max' j (by simp [K, h])) (not_le.mpr hj)
    have hnot : v ∉ Submodule.span ℝ (b '' Set.Iio k) := by
      intro hmem
      have h1 := Submodule.apply_mem_span_image_of_mem_span P.toLinearMap hmem
      rw [← Set.image_comp] at h1
      have h2 : Submodule.span ℝ ((P.toLinearMap ∘ b) '' Set.Iio k) ≤
          LinearMap.ker (innerₛₗ ℝ (e k)) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hfin (fun j ↦ P (b j)) hi
      have h3 := h2 h1
      rw [LinearMap.mem_ker, innerₛₗ_apply_apply] at h3
      exact hwk (by rw [hw, OrthonormalBasis.repr_apply_apply]; exact h3)
    have hlam : lam k ≤ ‖P v‖ := by
      refine (hW v hv k hnot).trans ?_
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
      exact PiLp.norm_apply_le (P v) i
    have hk0 := hpos k
    calc (1 : ℝ) ≤ (lam k)⁻¹ ^ 2 * ‖P v‖ ^ 2 := by
          rw [← mul_pow]
          refine one_le_pow₀ ?_
          rw [inv_mul_eq_div, one_le_div hk0]
          exact hlam
      _ = ∑ j, ((lam k)⁻¹ * w j) ^ 2 := by
          rw [hnorm, Finset.mul_sum, ← hw]
          simp_rw [mul_pow]
      _ ≤ ∑ j, ((lam j)⁻¹ * w j) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hjk : j ≤ k
          · rw [mul_pow, mul_pow]
            gcongr
            · exact hpos j
            · exact hmono hjk
          · simp [hwj j (not_le.mp hjk)]
lemma one_le_det_of_forall [Nonempty ι] (T : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (hT : LinearMap.det T ≠ 0)
    (h : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ ∑ i, T (castLin x) i ^ 2) :
    1 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι * |LinearMap.det T| := by
  classical
  set n := Fintype.card ι with hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hnR : (0 : ℝ) < n := by linarith
  by_contra hlt
  push Not at hlt
  have hbij : Function.Bijective T :=
    (Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hT))
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective T hbij
  let B : Module.Basis ι ℝ (ι → ℝ) := (Pi.basisFun ℝ ι).map e
  have hB : ∀ i, B i = T (Pi.single i 1) := fun i ↦ by
    simp [B, e, LinearEquiv.ofBijective_apply]
  have hdetB : (Matrix.of B).det = LinearMap.det T := by
    rw [← LinearMap.det_toMatrix', ← Matrix.det_transpose]
    congr 1
  set r : ℝ := (n : ℝ)⁻¹ with hr
  have hr0 : 0 < r := inv_pos.mpr hnR
  let s : Set (ι → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo (-r) r
  have : Countable (Submodule.span ℤ (Set.range B)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range B)))
  have hvol : MeasureTheory.volume (ZSpan.fundamentalDomain B) * 2 ^ Module.finrank ℝ (ι → ℝ) <
      MeasureTheory.volume s := by
    rw [ZSpan.volume_fundamentalDomain, hdetB, Real.volume_pi_Ioo,
      Module.finrank_fintype_fun_eq_card, Finset.prod_const, Finset.card_univ, ← hn,
      ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_lt_ofReal_iff (pow_pos (by linarith) _)]
    have h1 : |LinearMap.det T| < r ^ n := by
      rw [hr, inv_pow, ← one_div, lt_div_iff₀ (by positivity)]
      linarith
    calc |LinearMap.det T| * 2 ^ n < r ^ n * 2 ^ n := by gcongr
      _ = (r - -r) ^ n := by rw [← mul_pow]; ring_nf
  obtain ⟨z, hz0, hzs⟩ := MeasureTheory.exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' B MeasureTheory.volume)
    (s := s) (fun x hx ↦ by
      simp only [s, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies, Pi.neg_apply] at hx ⊢
      exact fun i ↦ ⟨by linarith [(hx i).2], by linarith [(hx i).1]⟩)
    (convex_pi fun i _ ↦ convex_Ioo _ _) hvol
  have hzmem : (z : ι → ℝ) ∈ Submodule.span ℤ (Set.range B) := z.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hzmem
  obtain ⟨k, hk⟩ := hzmem
  have hkz : T (castLin k) = z := by
    rw [← hk]
    have : castLin k = ∑ i, (k i : ℝ) • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, hB, Int.cast_smul_eq_zsmul]
  have hk0 : k ≠ 0 := by
    rintro rfl
    apply hz0
    ext1
    rw [← hkz]
    simp
  have h1 := h k hk0
  rw [hkz] at h1
  have h2 : ∑ i, (z : ι → ℝ) i ^ 2 < ∑ _i : ι, r ^ 2 := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    simp only [s, Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies] at hzs
    exact sq_lt_sq' (hzs i).1 (hzs i).2
  have h3 : ∑ _i : ι, r ^ 2 ≤ 1 := by
    rw [Finset.sum_const, Finset.card_univ, ← hn, nsmul_eq_mul, hr]
    field_simp
    exact hn1
  linarith
noncomputable def scaleMap  [DecidableEq ι] (L : Matrix ι ι ℝ) (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  Matrix.toLin' (diagonal (fun i ↦ (a i)⁻¹) * L)
lemma scaleMap_castLin  [DecidableEq ι] (L : Matrix ι ι ℝ) (a : ι → ℝ) (x : ι → ℤ) (i : ι) :
    scaleMap L a (castLin x) i = eval L x i / a i := by
  simp only [scaleMap, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, mulVec_diagonal, eval]
  rw [div_eq_inv_mul]
  rfl
lemma det_scaleMap  [DecidableEq ι] (L : Matrix ι ι ℝ) (a : ι → ℝ) :
    LinearMap.det (scaleMap L a) = (∏ i, a i)⁻¹ * L.det := by
  rw [scaleMap, LinearMap.det_toLin', det_mul, det_diagonal, Finset.prod_inv_distrib]
lemma mem_box_smul_iff [DecidableEq ι] [Nonempty ι] (L : Matrix ι ι ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (x : ι → ℤ) (t : ℝ) : x ∈ box L (t • a) ↔ ‖scaleMap L a (castLin x)‖ ≤ t := by
  have hiff : ∀ i, |eval L x i| ≤ (t • a) i ↔ ‖scaleMap L a (castLin x) i‖ ≤ t := fun i ↦ by
    rw [scaleMap_castLin, Real.norm_eq_abs, abs_div, abs_of_pos (ha i), div_le_iff₀ (ha i),
      Pi.smul_apply, smul_eq_mul]
  rw [mem_box]
  simp_rw [hiff]
  constructor
  · intro h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h i))).mpr h
  · exact fun h i ↦ (norm_le_pi_norm _ i).trans h
lemma finite_setOf_norm_scaleMap_le  [DecidableEq ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0) {a : ι → ℝ}
    (ha : ∀ i, 0 < a i) (R : ℝ) : {x | ‖scaleMap L a (castLin x)‖ ≤ R}.Finite := by
  have hdet : LinearMap.det (scaleMap L a) ≠ 0 := by
    rw [det_scaleMap]
    exact mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ha i).ne')) hL
  have hinj : Function.Injective (scaleMap L a) :=
    ((Module.End.isUnit_iff _).mp
      ((LinearMap.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdet))).injective
  obtain ⟨K, -, hK⟩ := (scaleMap L a).injective_iff_antilipschitz.mp hinj
  refine ((isCompact_closedBall (0 : ι → ℤ) (K * R)).finite_of_discrete).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖x‖ ≤ ‖castLin x‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
    have := norm_le_pi_norm (castLin x) i
    simpa [Int.norm_eq_abs, Real.norm_eq_abs] using this
  have h2 := ZeroHomClass.bound_of_antilipschitz (scaleMap L a) hK (castLin x)
  calc ‖x‖ ≤ ‖castLin x‖ := h1
    _ ≤ K * ‖scaleMap L a (castLin x)‖ := h2
    _ ≤ K * R := by gcongr; exact hx
lemma finrank_span_image_Iio_le {n : ℕ} (f : Fin n → ι → ℝ) (j : Fin n) :
    Module.finrank ℝ (Submodule.span ℝ (f '' Set.Iio j)) ≤ j := by
  classical
  rw [← Finset.coe_Iio, ← Finset.coe_image]
  refine (finrank_span_finset_le_card _).trans (Finset.card_image_le.trans ?_)
  simp
theorem exists_successive_minima [DecidableEq ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ (lam : Fin (Fintype.card ι) → ℝ) (g : Fin (Fintype.card ι) → ι → ℤ),
      Monotone lam ∧ (∀ j, 0 < lam j) ∧ LinearIndependent ℤ g ∧
      (∀ j, g j ∈ box L (lam j • a)) ∧
      (∀ j, ∀ t < lam j, Set.finrank ℤ (box L (t • a)) ≤ j) ∧
      (∏ j, lam j) * ∏ i, a i ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι * |L.det| := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ _ ↦ le_rfl, fun _ ↦ one_pos, ?_, ?_, ?_, ?_⟩
    · have : IsEmpty (Fin (Fintype.card ι)) := by rw [Fintype.card_eq_zero]; infer_instance
      exact linearIndependent_empty_type
    · intro j; exact (Fin.elim0 (Fintype.card_eq_zero (α := ι) ▸ j))
    · intro j; exact (Fin.elim0 (Fintype.card_eq_zero (α := ι) ▸ j))
    · simp [Matrix.det_isEmpty]
  set A := scaleMap L a
  set F : (ι → ℤ) → ℝ := fun x ↦ ‖A (castLin x)‖ with hFdef
  have hdetA : LinearMap.det A ≠ 0 := by
    rw [det_scaleMap]
    exact mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (ha i).ne')) hL
  have hAinj : Function.Injective A := by
    have := LinearMap.isUnit_iff_isUnit_det A |>.mpr (Ne.isUnit hdetA)
    exact (Module.End.isUnit_iff A).mp this |>.injective
  have hF : ∀ x, x ≠ 0 → 0 < F x := fun x hx ↦ norm_pos_iff.mpr fun h ↦
    hx (castLin_injective (hAinj (h.trans (map_zero A).symm) |>.trans (map_zero _).symm))
  obtain ⟨g, hmono, hind, hgreedy⟩ :=
    exists_greedy F (finite_setOf_norm_scaleMap_le L hL ha)
  have hgpos : ∀ j, 0 < F (g j) := fun j ↦ hF _ fun h ↦ hind.ne_zero j (by simp [h])
  obtain ⟨T, hTdet, hT⟩ := exists_linearMap_one_le (fun j ↦ A (castLin (g j))) (F ∘ g) hmono
    hgpos (Set.range fun x ↦ A (castLin x)) (by
      rintro _ ⟨x, rfl⟩ k hk
      by_contra hlt
      refine hk ?_
      have := Submodule.apply_mem_span_image_of_mem_span A (hgreedy k x (not_le.mp hlt))
      rwa [← Set.image_comp] at this)
  have hdet : LinearMap.det (T ∘ₗ A) ≠ 0 := by
    rw [LinearMap.det_comp, hTdet]
    exact mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hgpos j).ne')) hdetA
  have key := one_le_det_of_forall (T ∘ₗ A) hdet fun x hx ↦ hT _ ⟨x, rfl⟩ fun h ↦
    (hF x hx).ne' (by simp [hFdef, h])
  refine ⟨F ∘ g, g, hmono, hgpos, LinearIndependent.of_comp castLin (hind.restrict_scalars' ℤ),
    fun j ↦ (mem_box_smul_iff L ha _ _).mpr le_rfl, fun j t ht ↦ ?_, ?_⟩
  · refine le_trans (setFinrank_le_finrank _ _ fun x hx ↦ hgreedy j x ?_)
      (finrank_span_image_Iio_le _ j)
    exact ((mem_box_smul_iff L ha x t).mp hx).trans_lt ht
  · rw [LinearMap.det_comp, hTdet, det_scaleMap] at key
    have hP : 0 < ∏ j, (F ∘ g) j := Finset.prod_pos fun j _ ↦ hgpos j
    have hQ : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
    rw [abs_mul, abs_mul, abs_inv, abs_inv, abs_of_pos hP, abs_of_pos hQ] at key
    have : (∏ j, (F ∘ g) j) * (∏ i, a i) * 1 ≤
        (∏ j, (F ∘ g) j) * (∏ i, a i) * ((Fintype.card ι : ℝ) ^ Fintype.card ι *
          ((∏ j, (F ∘ g) j)⁻¹ * ((∏ i, a i)⁻¹ * |L.det|))) := by gcongr
    convert this using 1
    · ring
    · field_simp
end Schmidt
end
-- UnipotentReduction
section
open Matrix
namespace Schmidt
private lemma sum_two_pow_le (n : ℕ) : ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [pow_succ]
    linarith
private lemma exists_pivot {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (hM : M.det ≠ 0) :
    ∃ (p : Fin (n + 1)) (β : Fin n → ℝ), (∀ i, |β i| ≤ 1) ∧
      (∀ j : Fin n, M p j.castSucc = ∑ i, β i * M (p.succAbove i) j.castSucc) ∧
      (M.submatrix p.succAbove Fin.castSucc).det ≠ 0 := by
  classical
  have hN : (M.updateCol (Fin.last n) 0).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last n) fun i => by simp
  obtain ⟨a, ha0, haN⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hN
  have haj : ∀ j : Fin n, ∑ i, a i * M i j.castSucc = 0 := by
    intro j
    have := congrFun haN j.castSucc
    simpa [Matrix.vecMul, dotProduct, Matrix.updateCol_apply, Fin.castSucc_ne_last] using this
  obtain ⟨p, -, hp⟩ :=
    Finset.exists_max_image Finset.univ (fun i => |a i|) ⟨0, Finset.mem_univ _⟩
  have hap : a p ≠ 0 := by
    intro h0
    apply ha0
    funext i
    have := hp i (Finset.mem_univ _)
    rw [h0, abs_zero] at this
    simpa using abs_nonpos_iff.mp this
  have hrel : ∀ j : Fin n, M p j.castSucc =
      ∑ i, (-a (p.succAbove i) / a p) * M (p.succAbove i) j.castSucc := by
    intro j
    have h1 := haj j
    rw [Fin.sum_univ_succAbove _ p] at h1
    have h2 : ∑ i, (-a (p.succAbove i) / a p) * M (p.succAbove i) j.castSucc =
        (-∑ i, a (p.succAbove i) * M (p.succAbove i) j.castSucc) / a p := by
      rw [← Finset.sum_neg_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h2, eq_div_iff hap]
    linarith
  refine ⟨p, fun i => -a (p.succAbove i) / a p, fun i => ?_, hrel, ?_⟩
  · rw [abs_div, abs_neg]
    exact div_le_one_of_le₀ (hp _ (Finset.mem_univ _)) (abs_nonneg _)
  · intro hdet
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    have hcj : ∀ j : Fin n, ∑ i, c i * M (p.succAbove i) j.castSucc = 0 := by
      intro j
      have := congrFun hc j
      simpa [Matrix.vecMul, dotProduct] using this
    have hc'j : ∀ j : Fin n, ∑ i, (p.insertNth 0 c : Fin (n + 1) → ℝ) i * M i j.castSucc = 0 := by
      intro j
      rw [Fin.sum_univ_succAbove _ p]
      simp [hcj j]
    have hd : (fun i => (∑ k, (p.insertNth 0 c : Fin (n + 1) → ℝ) k * M k (Fin.last n)) * a i -
        (∑ k, a k * M k (Fin.last n)) * (p.insertNth 0 c : Fin (n + 1) → ℝ) i) ᵥ* M = 0 := by
      funext j
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, sub_mul, Finset.sum_sub_distrib,
        mul_assoc, ← Finset.mul_sum]
      induction j using Fin.lastCases with
      | last => ring
      | cast j => rw [haj j, hc'j j]; ring
    have hd0 := Matrix.eq_zero_of_vecMul_eq_zero hM hd
    have hrc : ∑ k, (p.insertNth 0 c : Fin (n + 1) → ℝ) k * M k (Fin.last n) = 0 := by
      have := congrFun hd0 p
      simpa [hap] using this
    have hc'M : (p.insertNth 0 c : Fin (n + 1) → ℝ) ᵥ* M = 0 := by
      funext j
      induction j using Fin.lastCases with
      | last => simpa [Matrix.vecMul, dotProduct] using hrc
      | cast j => simpa [Matrix.vecMul, dotProduct] using hc'j j
    have hc'0 := Matrix.eq_zero_of_vecMul_eq_zero hM hc'M
    apply hc0
    funext i
    have := congrFun hc'0 (p.succAbove i)
    simpa using this
private lemma exists_round {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.det ≠ 0)
    (c : Fin n → ℝ) :
    ∃ (ξ : Fin n → ℤ) (δ : Fin n → ℝ), (∀ j, |δ j| ≤ 1 / 2) ∧
      ∀ i, c i + ∑ j, A i j * (ξ j : ℝ) = ∑ j, A i j * δ j := by
  have hAt : A *ᵥ (A⁻¹ *ᵥ (-c)) = -c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]
  generalize A⁻¹ *ᵥ (-c) = t at hAt
  refine ⟨fun j => round (t j), fun j => round (t j) - t j, fun j => ?_, fun i => ?_⟩
  · rw [abs_sub_comm]
    exact abs_sub_round (t j)
  · have h1 := congrFun hAt i
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply] at h1
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
private lemma exists_perm_extend {n : ℕ} (κ₀ : Equiv.Perm (Fin n)) (p : Fin (n + 1)) :
    ∃ κ : Equiv.Perm (Fin (n + 1)),
      (∀ i, κ i.castSucc = p.succAbove (κ₀ i)) ∧ κ (Fin.last n) = p :=
  ⟨finSuccEquivLast.trans ((Equiv.optionCongr κ₀).trans (finSuccEquiv' p).symm),
    fun i => by simp, by simp⟩
private lemma exists_matrix_extend {n : ℕ} (U₀ : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℤ) :
    ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ,
      (∀ k j : Fin n, U k.castSucc j.castSucc = U₀ k j) ∧
      (∀ j : Fin n, U (Fin.last n) j.castSucc = 0) ∧
      (∀ k : Fin n, U k.castSucc (Fin.last n) = w k) ∧ U (Fin.last n) (Fin.last n) = 1 :=
  ⟨fun k j => Fin.lastCases (motive := fun _ => ℤ)
      (Fin.lastCases (motive := fun _ => ℤ) 1 (fun k' => w k') k)
      (fun j' => Fin.lastCases (motive := fun _ => ℤ) 0 (fun k' => U₀ k' j') k) j,
    fun k j => by simp, fun j => by simp, fun k => by simp, by simp⟩
private lemma exists_unipotent_mul_le_aux (n : ℕ) :
    ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.det ≠ 0 → ∀ μ : Fin n → ℝ, Monotone μ →
      (∀ i j, |M i j| ≤ μ j) →
      ∃ (κ : Equiv.Perm (Fin n)) (U : Matrix (Fin n) (Fin n) ℤ),
        (∀ j, U j j = 1) ∧ (∀ k j, j < k → U k j = 0) ∧
        ∀ i j, |(M * U.map (Int.cast : ℤ → ℝ)) (κ i) j| ≤ 2 ^ ((i : ℕ) + j + 2) * μ i ∧
          |(M * U.map (Int.cast : ℤ → ℝ)) (κ i) j| ≤ 2 ^ ((i : ℕ) + j + 2) * μ j := by
  induction n with
  | zero =>
    intro M _ μ _ _
    exact ⟨1, 1, fun j => j.elim0, fun k => k.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro M hM μ hμ h
    obtain ⟨p, β, hβ, hrel, hdet⟩ := exists_pivot M hM
    obtain ⟨κ₀, U₀, hU₀d, hU₀t, hb₀⟩ := ih (M.submatrix p.succAbove Fin.castSucc) hdet
      (μ ∘ Fin.castSucc) (hμ.comp Fin.strictMono_castSucc.monotone) (fun i j => h _ _)
    have hAdet : (M.submatrix p.succAbove Fin.castSucc * U₀.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
      have hU : (U₀.map (Int.cast : ℤ → ℝ)).det = 1 := by
        rw [Matrix.det_of_isUpperTriangular]
        · simp [hU₀d]
        · intro i j hij
          simp [hU₀t i j hij]
      rw [Matrix.det_mul, hU, mul_one]
      exact hdet
    generalize hA : M.submatrix p.succAbove Fin.castSucc * U₀.map (Int.cast : ℤ → ℝ) = A
      at hAdet hb₀
    obtain ⟨ξ, δ, hδ, hξ⟩ := exists_round A hAdet (fun i => M (p.succAbove i) (Fin.last n))
    obtain ⟨κ, hκc, hκl⟩ := exists_perm_extend κ₀ p
    obtain ⟨U, hUcc, hUlc, hUcl, hUll⟩ := exists_matrix_extend U₀ (U₀ *ᵥ ξ)
    have hb1 : ∀ i j : Fin n, |A (κ₀ i) j| ≤ 2 ^ ((i : ℕ) + j + 2) * μ i.castSucc :=
      fun i j => (hb₀ i j).1
    have hb2 : ∀ i j : Fin n, |A (κ₀ i) j| ≤ 2 ^ ((i : ℕ) + j + 2) * μ j.castSucc :=
      fun i j => (hb₀ i j).2
    have hξ' : ∀ i, M (p.succAbove i) (Fin.last n) + ∑ j, A i j * (ξ j : ℝ) = ∑ j, A i j * δ j :=
      hξ
    have hδ1 : ∀ j, |δ j| ≤ 1 := fun j => (hδ j).trans (by norm_num)
    have hμ0 : ∀ j, 0 ≤ μ j := fun j => (abs_nonneg _).trans (h 0 j)
    have hμl : ∀ j, μ j ≤ μ (Fin.last n) := fun j => hμ (Fin.le_last j)
    have hG := sum_two_pow_le n
    have hG0 : 0 ≤ ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) := Finset.sum_nonneg fun i _ => by positivity
    have hE1 : ∀ i (j : Fin n), (M * U.map (Int.cast : ℤ → ℝ)) i j.castSucc =
        ∑ k : Fin n, M i k.castSucc * (U₀ k j : ℝ) := by
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp [hUcc, hUlc]
    have hE2 : ∀ i, (M * U.map (Int.cast : ℤ → ℝ)) i (Fin.last n) = M i (Fin.last n) +
        ∑ j : Fin n, (∑ k : Fin n, M i k.castSucc * (U₀ k j : ℝ)) * (ξ j : ℝ) := by
      intro i
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [Matrix.map_apply, hUcl, hUll, Int.cast_one, mul_one, Matrix.mulVec, dotProduct,
        Int.cast_sum, Int.cast_mul]
      rw [add_comm]
      congr 1
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    have hA1 : ∀ i j : Fin n,
        ∑ k : Fin n, M (p.succAbove i) k.castSucc * (U₀ k j : ℝ) = A i j := by
      intro i j
      simp [← hA, Matrix.mul_apply]
    have hAp : ∀ j : Fin n, ∑ k : Fin n, M p k.castSucc * (U₀ k j : ℝ) = ∑ i, β i * A i j := by
      intro j
      simp only [← hA1, hrel, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    refine ⟨κ, U, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => exact hUll
      | cast j => rw [hUcc]; exact hU₀d j
    · intro k j hjk
      induction k using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact absurd hjk (lt_irrefl _)
        | cast j => exact hUlc j
      | cast k =>
        induction j using Fin.lastCases with
        | last => exact absurd hjk (not_lt.mpr (Fin.le_last _))
        | cast j => rw [hUcc]; exact hU₀t k j (Fin.castSucc_lt_castSucc_iff.mp hjk)
    · intro i j
      induction i using Fin.lastCases with
      | cast i =>
        induction j using Fin.lastCases with
        | cast j =>
          rw [hκc, hE1, hA1]
          simp only [Fin.val_castSucc]
          exact ⟨hb1 i j, hb2 i j⟩
        | last =>
          rw [hκc, hE2]
          simp only [hA1, Fin.val_castSucc, Fin.val_last]
          rw [hξ']
          have key : |∑ j, A (κ₀ i) j * δ j| ≤ 2 ^ ((i : ℕ) + n + 2) * μ i.castSucc := by
            calc |∑ j, A (κ₀ i) j * δ j| ≤ ∑ j, |A (κ₀ i) j * δ j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin n, 2 ^ ((i : ℕ) + j + 2) * μ i.castSucc :=
                  Finset.sum_le_sum fun j _ => by
                    rw [abs_mul]
                    exact (mul_le_of_le_one_right (abs_nonneg _) (hδ1 j)).trans (hb1 i j)
              _ = (∑ j : Fin n, (2 : ℝ) ^ (j : ℕ)) * (2 ^ ((i : ℕ) + 2) * μ i.castSucc) := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun j _ => by ring
              _ ≤ 2 ^ n * (2 ^ ((i : ℕ) + 2) * μ i.castSucc) :=
                  mul_le_mul_of_nonneg_right hG (mul_nonneg (by positivity) (hμ0 _))
              _ = 2 ^ ((i : ℕ) + n + 2) * μ i.castSucc := by ring
          exact ⟨key, key.trans (mul_le_mul_of_nonneg_left (hμl _) (by positivity))⟩
      | last =>
        induction j using Fin.lastCases with
        | cast j =>
          rw [hκl, hE1, hAp]
          simp only [Fin.val_castSucc, Fin.val_last]
          have key : |∑ i, β i * A i j| ≤ 2 ^ (n + (j : ℕ) + 2) * μ j.castSucc := by
            calc |∑ i, β i * A i j| ≤ ∑ i, |β i * A i j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i, |A i j| := Finset.sum_le_sum fun i _ => by
                    rw [abs_mul]
                    exact mul_le_of_le_one_left (abs_nonneg _) (hβ i)
              _ = ∑ i, |A (κ₀ i) j| := (Equiv.sum_comp κ₀ (fun i => |A i j|)).symm
              _ ≤ ∑ i : Fin n, 2 ^ ((i : ℕ) + j + 2) * μ j.castSucc :=
                  Finset.sum_le_sum fun i _ => hb2 i j
              _ = (∑ i : Fin n, (2 : ℝ) ^ (i : ℕ)) * (2 ^ ((j : ℕ) + 2) * μ j.castSucc) := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun i _ => by ring
              _ ≤ 2 ^ n * (2 ^ ((j : ℕ) + 2) * μ j.castSucc) :=
                  mul_le_mul_of_nonneg_right hG (mul_nonneg (by positivity) (hμ0 _))
              _ = 2 ^ (n + (j : ℕ) + 2) * μ j.castSucc := by ring
          exact ⟨key.trans (mul_le_mul_of_nonneg_left (hμl _) (by positivity)), key⟩
        | last =>
          rw [hκl, hE2]
          simp only [hAp, Fin.val_last, and_self]
          have hxi : ∀ i, ∑ j, A i j * (ξ j : ℝ) =
              ∑ j, A i j * δ j - M (p.succAbove i) (Fin.last n) := fun i => by
            linarith [hξ' i]
          have hsw : ∑ j, (∑ i, β i * A i j) * (ξ j : ℝ) =
              ∑ i, β i * (∑ j, A i j * δ j - M (p.succAbove i) (Fin.last n)) := by
            simp only [← hxi, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
          rw [hsw]
          have hS : ∑ i, ∑ j, |A i j| ≤ 2 ^ n * (2 ^ n * (4 * μ (Fin.last n))) := by
            have h4 : 0 ≤ 4 * μ (Fin.last n) := mul_nonneg (by norm_num) (hμ0 _)
            calc ∑ i, ∑ j, |A i j| = ∑ i, ∑ j, |A (κ₀ i) j| :=
                  (Equiv.sum_comp κ₀ (fun i => ∑ j, |A i j|)).symm
              _ ≤ ∑ i : Fin n, ∑ j : Fin n, 2 ^ ((i : ℕ) + j + 2) * μ (Fin.last n) :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
                    (hb2 i j).trans (mul_le_mul_of_nonneg_left (hμl _) (by positivity))
              _ = (∑ i : Fin n, (2 : ℝ) ^ (i : ℕ)) *
                    ((∑ j : Fin n, (2 : ℝ) ^ (j : ℕ)) * (4 * μ (Fin.last n))) := by
                  simp only [Finset.sum_mul, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
              _ ≤ 2 ^ n * (2 ^ n * (4 * μ (Fin.last n))) :=
                  mul_le_mul hG (mul_le_mul_of_nonneg_right hG h4) (mul_nonneg hG0 h4)
                    (by positivity)
          have hT : ∑ i, |β i * (∑ j, A i j * δ j - M (p.succAbove i) (Fin.last n))| ≤
              1 / 2 * ∑ i, ∑ j, |A i j| + n * μ (Fin.last n) := by
            calc ∑ i, |β i * (∑ j, A i j * δ j - M (p.succAbove i) (Fin.last n))|
                ≤ ∑ i : Fin n, (1 / 2 * ∑ j, |A i j| + μ (Fin.last n)) :=
                  Finset.sum_le_sum fun i _ => by
                    rw [abs_mul]
                    refine (mul_le_of_le_one_left (abs_nonneg _) (hβ i)).trans ?_
                    refine (abs_sub _ _).trans (add_le_add ?_ (h _ _))
                    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [abs_mul, mul_comm]
                    exact mul_le_mul_of_nonneg_right (hδ j) (abs_nonneg _)
              _ = 1 / 2 * ∑ i, ∑ j, |A i j| + n * μ (Fin.last n) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
                  simp
          have hn1 : (n : ℝ) + 1 ≤ 2 ^ n := by
            have : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
            exact_mod_cast this
          have hx1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
          have h1 : ((n : ℝ) + 1) * μ (Fin.last n) ≤ 2 ^ n * 2 ^ n * μ (Fin.last n) :=
            mul_le_mul_of_nonneg_right
              (hn1.trans (le_mul_of_one_le_right (by positivity) hx1)) (hμ0 _)
          have h2 : 0 ≤ (2 : ℝ) ^ n * 2 ^ n * μ (Fin.last n) :=
            mul_nonneg (by positivity) (hμ0 _)
          have h3 : (2 : ℝ) ^ (n + n + 2) * μ (Fin.last n) =
              4 * (2 ^ n * 2 ^ n * μ (Fin.last n)) := by
            ring
          rw [h3]
          refine (abs_add_le _ _).trans ?_
          have h5 := (Finset.abs_sum_le_sum_abs
            (fun i => β i * (∑ j, A i j * δ j - M (p.succAbove i) (Fin.last n)))
            Finset.univ).trans hT
          have h6 := h p (Fin.last n)
          linarith
theorem exists_unipotent_mul_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.det ≠ 0)
    (μ : Fin n → ℝ) (hμ : Monotone μ) (h : ∀ i j, |M i j| ≤ μ j) :
    ∃ (κ : Equiv.Perm (Fin n)) (U : Matrix (Fin n) (Fin n) ℤ),
      (∀ j, U j j = 1) ∧ (∀ k j, j < k → U k j = 0) ∧
      ∀ i j, |(M * U.map (Int.cast : ℤ → ℝ)) (κ i) j| ≤ 2 ^ ((i : ℕ) + j + 2) * μ (min i j) := by
  obtain ⟨κ, U, hd, ht, hb⟩ := exists_unipotent_mul_le_aux n M hM μ hμ h
  refine ⟨κ, U, hd, ht, fun i j => ?_⟩
  rcases le_total i j with hij | hij
  · rw [min_eq_left hij]
    exact (hb i j).1
  · rw [min_eq_right hij]
    exact (hb i j).2
end Schmidt
end
-- CompoundBox
section
open Matrix Set.powersetCard
namespace Schmidt
variable {ι : Type*} [Fintype ι]
noncomputable def sprod {m : ℕ} (a : ι → ℝ) (s : Set.powersetCard ι m) : ℝ :=
  ∏ i ∈ (s : Finset ι), a i
noncomputable def C0 (ι : Type*) [Fintype ι] (m : ℕ) : ℝ :=
  4 ^ Fintype.card (Set.powersetCard ι m) * m.factorial
noncomputable def altCoord [LinearOrder ι] {m : ℕ} (c : Set.powersetCard ι m → ℤ)
    (f : Fin m → ι) : ℤ :=
  open Classical in
  if h : ∃ (s : Set.powersetCard ι m) (π : Equiv.Perm (Fin m)), f = ofFinEmbEquiv.symm s ∘ π then
    Equiv.Perm.sign h.choose_spec.choose * c h.choose else 0
noncomputable def Phi [LinearOrder ι] : (m : ℕ) → (Set.powersetCard ι m → ℤ) → ι → ℤ
  | 0, _ => fun _ ↦ 1
  | _ + 1, c =>
    open Classical in
    if h : ∃ s, c s ≠ 0 then
      fun j ↦ altCoord c (Fin.snoc (ofFinEmbEquiv.symm h.choose ∘ Fin.castSucc) j)
    else fun _ ↦ 1
structure MinimaData [DecidableEq ι] (L : Matrix ι ι ℝ) (ε C : ℝ) (a lam : ι → ℝ) (G : Matrix ι ι ℤ)
    (T : Finset ι) (ρ : ℝ) : Prop where
  lam_pos : ∀ j, 0 < lam j
  det_ne : G.det ≠ 0
  eval_le : ∀ i j, |eval L (fun l ↦ G l j) i| ≤ a i * lam j
  prod_le : (∏ j, lam j) * ∏ i, a i ≤ C
  lam_ge : ∀ j, 1 ≤ C * lam j * size a
  card_pos : 0 < T.card
  card_lt : T.card < Fintype.card ι
  rho_pos : 0 < ρ
  rho_le_one : ρ ≤ 1
  rho_le : ρ ≤ C * size a ^ (-(ε / (Fintype.card ι * ((Fintype.card ι : ℝ) - 1))))
  le_rho_mul : ∀ i ∉ T, ∀ j ∈ T, lam i ≤ ρ * lam j
  rho_ge : ∃ j ∈ T, 1 ≤ C * (ρ * lam j) * size a
  ker : ∀ x ∈ box L a, ∀ j ∈ T, ((G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i ↦ (x i : ℚ)) j = 0
lemma abs_det_le {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) (r c : κ → ℝ)
    (h : ∀ i j, |M i j| ≤ r i * c j) :
    |M.det| ≤ (Fintype.card κ).factorial * ((∏ i, r i) * ∏ j, c j) := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ σ : Equiv.Perm κ, |Equiv.Perm.sign σ • ∏ i, M (σ i) i| ≤
      (∏ i, r i) * ∏ j, c j := by
    intro σ
    rw [Units.smul_def, zsmul_eq_mul, abs_mul, Finset.abs_prod]
    have h1 : |(((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [h1, one_mul]
    calc ∏ i, |M (σ i) i| ≤ ∏ i, (r (σ i) * c i) :=
          Finset.prod_le_prod (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ h _ _)
      _ = _ := by rw [Finset.prod_mul_distrib, Equiv.prod_comp σ r]
  refine (Finset.sum_le_sum fun σ _ ↦ key σ).trans ?_
  simp [Finset.card_univ, Fintype.card_perm]
lemma abs_det_le_of_eval_le {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ)
    (X : Matrix κ κ ℤ) (hX : X.det ≠ 0) (r c : κ → ℝ)
    (h : ∀ i j, |eval M (fun l ↦ X l j) i| ≤ r i * c j) :
    |M.det| ≤ (Fintype.card κ).factorial * ((∏ i, r i) * ∏ j, c j) := by
  have h1 : ∀ i j, (M * X.map (Int.cast : ℤ → ℝ)) i j = eval M (fun l ↦ X l j) i := fun i j ↦ by
    simp [Matrix.mul_apply, eval_apply]
  have h2 := abs_det_le (M * X.map (Int.cast : ℤ → ℝ)) r c (fun i j ↦ by rw [h1]; exact h i j)
  rw [Matrix.det_mul, abs_mul] at h2
  have h3 : (1 : ℝ) ≤ |(X.map (Int.cast : ℤ → ℝ)).det| := by
    have : (X.map (Int.cast : ℤ → ℝ)).det = ((X.det : ℤ) : ℝ) := by
      simpa using (RingHom.map_det (Int.castRingHom ℝ) X).symm
    rw [this, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hX
  nlinarith [abs_nonneg M.det]
omit [Fintype ι] in
lemma compound_map {R S : Type*} [CommRing R] [CommRing S] [LinearOrder ι] (f : R →+* S)
    (A : Matrix ι ι R) (m : ℕ) : compound (A.map f) m = (compound A m).map f := by
  ext s t
  simp only [compound_apply, Matrix.map_apply]
  rw [RingHom.map_det]
  rfl
lemma altCoord_eq [LinearOrder ι] {m : ℕ} (c : Set.powersetCard ι m → ℤ) (f : Fin m → ι)
    (s : Set.powersetCard ι m) (π : Equiv.Perm (Fin m)) (hf : f = ofFinEmbEquiv.symm s ∘ π) :
    altCoord c f = Equiv.Perm.sign π * c s := by
  have h : ∃ (s' : Set.powersetCard ι m) (π' : Equiv.Perm (Fin m)),
      f = ofFinEmbEquiv.symm s' ∘ π' := ⟨s, π, hf⟩
  simp only [altCoord, h, ↓reduceDIte]
  have h2 := h.choose_spec.choose_spec
  generalize h.choose_spec.choose = π' at h2 ⊢
  generalize h.choose = s' at h2 ⊢
  have hr : Set.range (ofFinEmbEquiv.symm s') = Set.range (ofFinEmbEquiv.symm s) := by
    have h3 := congrArg Set.range (h2.symm.trans hf)
    rwa [EquivLike.range_comp, EquivLike.range_comp] at h3
  have hs : s' = s := by
    refine Subtype.ext (Finset.ext fun i ↦ ?_)
    have h4 := mem_range_ofFinEmbEquiv_symm_iff_mem s' i
    have h5 := mem_range_ofFinEmbEquiv_symm_iff_mem s i
    rw [hr] at h4
    exact (h4.symm.trans h5)
  subst hs
  have hπ : π' = π := by
    refine Equiv.ext fun j ↦ (ofFinEmbEquiv.symm s').injective ?_
    exact congrFun (h2.symm.trans hf) j
  rw [hπ]
lemma cast_altCoord_eq [LinearOrder ι] {m : ℕ} (c : Set.powersetCard ι m → ℤ) (μ : ℚ)
    (H : Matrix (Fin m) ι ℚ)
    (hc : ∀ s, (c s : ℚ) = μ * (H.submatrix id (ofFinEmbEquiv.symm s)).det) (f : Fin m → ι) :
    (altCoord c f : ℚ) = μ * (H.submatrix id f).det := by
  by_cases h : ∃ (s : Set.powersetCard ι m) (π : Equiv.Perm (Fin m)),
      f = ofFinEmbEquiv.symm s ∘ π
  · obtain ⟨s, π, rfl⟩ := h
    rw [altCoord_eq c _ s π rfl]
    have h1 : H.submatrix id (ofFinEmbEquiv.symm s ∘ π) =
        (H.submatrix id (ofFinEmbEquiv.symm s)).submatrix id π := rfl
    rw [h1, Matrix.det_permute', Int.cast_mul, hc]
    ring
  · have hf : ¬ Function.Injective f := by
      intro hf
      apply h
      let s : Set.powersetCard ι m := ofFinEmb m ι ⟨f, hf⟩
      have hmem : ∀ j, ∃ k, ofFinEmbEquiv.symm s k = f j := fun j ↦ by
        have : f j ∈ s := (mem_ofFinEmb_iff_mem_range m ι ⟨f, hf⟩ (f j)).mpr ⟨j, rfl⟩
        exact (mem_range_ofFinEmbEquiv_symm_iff_mem s (f j)).mpr this
      choose g hg using hmem
      have ginj : Function.Injective g := fun i j hij ↦ hf (by rw [← hg i, ← hg j, hij])
      refine ⟨s, Equiv.ofBijective g (Finite.injective_iff_bijective.mp ginj), ?_⟩
      funext j
      exact (hg j).symm
    simp only [altCoord, h, ↓reduceDIte]
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, f i = f j ∧ i ≠ j := by
      simpa [Function.Injective] using hf
    rw [Matrix.det_zero_of_column_eq hne (fun k ↦ by simp [hij])]
    simp
lemma Phi_ne_zero [LinearOrder ι] [Nonempty ι] (m : ℕ) (c : Set.powersetCard ι m → ℤ) :
    Phi m c ≠ 0 := by
  have h1 : (fun _ : ι ↦ (1 : ℤ)) ≠ 0 := fun h ↦ by
    simpa using congrFun h (Classical.arbitrary ι)
  cases m with
  | zero => exact h1
  | succ m =>
    rw [Phi]
    split_ifs with h
    · intro h0
      have h2 := congrFun h0 (ofFinEmbEquiv.symm h.choose (Fin.last m))
      have key : (Fin.snoc (α := fun _ ↦ ι) (ofFinEmbEquiv.symm h.choose ∘ Fin.castSucc)
          (ofFinEmbEquiv.symm h.choose (Fin.last m)) : Fin (m + 1) → ι) =
          ofFinEmbEquiv.symm h.choose ∘ (1 : Equiv.Perm (Fin (m + 1))) := by
        funext i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp
      simp only [Pi.zero_apply] at h2
      rw [altCoord_eq c _ _ 1 key] at h2
      simp only [Equiv.Perm.sign_one, Units.val_one, one_mul] at h2
      exact h.choose_spec h2
    · exact h1
lemma Phi_dotProduct_eq_zero [LinearOrder ι] (m : ℕ) (hm : 0 < m)
    (c : Set.powersetCard ι m → ℤ) (hc : c ≠ 0)
    (G : Matrix ι ι ℤ) (hG : G.det ≠ 0) (T : Set.powersetCard ι m)
    (hcT : ∀ τ, τ ≠ T → c ⬝ᵥ (fun σ ↦ compound G m σ τ) = 0) (x : ι → ℤ)
    (hx : ∀ j ∈ (T : Finset ι), ((G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i ↦ (x i : ℚ)) j = 0) :
    Phi m c ⬝ᵥ x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  set Gq : Matrix ι ι ℚ := G.map (Int.cast : ℤ → ℚ) with hGq
  have hGq' : Gq = G.map (Int.castRingHom ℚ) := rfl
  have hdet : Gq.det ≠ 0 := by
    have h1 := (RingHom.map_det (Int.castRingHom ℚ) G).symm
    rw [RingHom.mapMatrix_apply] at h1
    rw [hGq', h1]
    simpa using hG
  have hinv : compound Gq (m + 1) * compound Gq⁻¹ (m + 1) = 1 := by
    rw [← compound_mul, Matrix.mul_nonsing_inv Gq (Ne.isUnit hdet), compound_one]
  set μ : ℚ := ∑ σ, (c σ : ℚ) * compound Gq (m + 1) σ T with hμ
  have hrow : (fun σ ↦ (c σ : ℚ)) ᵥ* compound Gq (m + 1) = fun τ ↦ if τ = T then μ else 0 := by
    funext τ
    by_cases hτ : τ = T
    · subst hτ
      simp [Matrix.vecMul, dotProduct, hμ]
    · have h1 := congrArg (Int.cast : ℤ → ℚ) (hcT τ hτ)
      simp only [hτ, ↓reduceIte]
      rw [← Int.cast_zero, ← h1, hGq', compound_map]
      simp [Matrix.vecMul, dotProduct]
  have hcρ : ∀ ρ, (c ρ : ℚ) = μ * compound Gq⁻¹ (m + 1) T ρ := by
    intro ρ
    have h1 : (fun σ ↦ (c σ : ℚ)) = ((fun σ ↦ (c σ : ℚ)) ᵥ* compound Gq (m + 1)) ᵥ*
        compound Gq⁻¹ (m + 1) := by
      rw [Matrix.vecMul_vecMul, hinv, Matrix.vecMul_one]
    rw [hrow] at h1
    have h2 := congrFun h1 ρ
    simpa [Matrix.vecMul, dotProduct] using h2
  set H : Matrix (Fin (m + 1)) ι ℚ := Gq⁻¹.submatrix (ofFinEmbEquiv.symm T) id with hH
  have hHx : H *ᵥ (fun i ↦ (x i : ℚ)) = 0 := by
    funext k
    have h1 := hx (ofFinEmbEquiv.symm T k)
      ((mem_range_ofFinEmbEquiv_symm_iff_mem T _).mp ⟨k, rfl⟩)
    simpa [hH, Matrix.mulVec, dotProduct] using h1
  have halt := cast_altCoord_eq c μ H (fun s ↦ by rw [hcρ s]; rfl)
  have hex : ∃ s, c s ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hPhi : Phi (m + 1) c = fun j ↦ altCoord c
      (Fin.snoc (α := fun _ ↦ ι) (ofFinEmbEquiv.symm hex.choose ∘ Fin.castSucc) j) := by
    simp only [Phi, hex, ↓reduceDIte]
  set s₀ := hex.choose
  set B₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ := H.submatrix id (ofFinEmbEquiv.symm s₀)
  have hdetj : ∀ j, (H.submatrix id (Fin.snoc (α := fun _ ↦ ι)
      (ofFinEmbEquiv.symm s₀ ∘ Fin.castSucc) j)).det =
      Matrix.cramer B₀ (fun k ↦ H k j) (Fin.last m) := by
    intro j
    rw [Matrix.cramer_apply]
    congr 1
    ext k l
    refine Fin.lastCases ?_ (fun l ↦ ?_) l
    · simp [B₀]
    · simp [B₀, Fin.castSucc_ne_last]
  have hsum : ∑ j, Matrix.cramer B₀ (fun k ↦ H k j) (Fin.last m) * (x j : ℚ) = 0 := by
    have h1 : H *ᵥ (fun i ↦ (x i : ℚ)) = ∑ j, (x j : ℚ) • (fun k ↦ H k j) := by
      funext k
      simp [Matrix.mulVec, dotProduct, mul_comm]
    have h2 := congrArg (fun v ↦ Matrix.cramer B₀ v (Fin.last m)) h1
    simp only [hHx, map_zero, map_sum, map_smul, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] at h2
    rw [h2]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hfinal : ((Phi (m + 1) c ⬝ᵥ x : ℤ) : ℚ) = 0 := by
    rw [hPhi]
    simp only [dotProduct, Int.cast_sum, Int.cast_mul]
    simp_rw [halt, hdetj, mul_assoc]
    rw [← Finset.mul_sum, hsum, mul_zero]
  exact_mod_cast hfinal
lemma card_le_setFinrank {κ κ' : Type*} [Fintype κ] [Fintype κ'] (v : κ' → κ → ℤ)
    (hv : LinearIndependent ℤ v) (S : Set (κ → ℤ)) (h : ∀ i, v i ∈ S) :
    Fintype.card κ' ≤ Set.finrank ℤ S := by
  let v' : κ' → Submodule.span ℤ S := fun i ↦ ⟨v i, Submodule.subset_span (h i)⟩
  have hv' : LinearIndependent ℤ v' := LinearIndependent.of_comp (Submodule.span ℤ S).subtype hv
  exact hv'.fintype_card_le_finrank
lemma exists_forall_lt_rpow (K : ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ R : ℝ, ∀ Q : ℝ, R ≤ Q → K < Q ^ γ :=
  Filter.eventually_atTop.mp ((tendsto_rpow_atTop hγ).eventually_gt_atTop K)
lemma exists_norm_bound [DecidableEq ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ (x : ι → ℤ) (B : ℝ), x ≠ 0 → (∀ i, |eval L x i| ≤ B) → 1 ≤ P * B := by
  have hS : 0 ≤ ∑ i, ∑ j, |L⁻¹ i j| :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _
  refine ⟨1 + ∑ i, ∑ j, |L⁻¹ i j|, by linarith, fun x B hx hB ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB i₀)
  have h1 : (x i₀ : ℝ) = ∑ j, L⁻¹ i₀ j * eval L x j := by
    have h2 : L⁻¹ *ᵥ eval L x = fun j ↦ (x j : ℝ) := by
      rw [eval, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul L (Ne.isUnit hL), Matrix.one_mulVec]
    exact (congrFun h2 i₀).symm
  have h3 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hi₀
  have h4 : |(x i₀ : ℝ)| ≤ (∑ j, |L⁻¹ i₀ j|) * B := by
    rw [h1, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
  have h5 : ∑ j, |L⁻¹ i₀ j| ≤ ∑ i, ∑ j, |L⁻¹ i j| :=
    Finset.single_le_sum (f := fun i ↦ ∑ j, |L⁻¹ i j|)
      (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
  linarith [mul_le_mul_of_nonneg_right h5 hB0]
lemma exists_ratio_le (f : ℕ → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (s d : ℕ)
    (h : f s ≤ ρ ^ (d + 1) * f (s + d + 1)) :
    ∃ j, s ≤ j ∧ j ≤ s + d ∧ f j ≤ ρ * f (j + 1) := by
  induction d with
  | zero => exact ⟨s, le_rfl, le_rfl, by simpa using h⟩
  | succ d ih =>
    by_cases hc : f (s + d + 1) ≤ ρ * f (s + d + 1 + 1)
    · exact ⟨s + d + 1, by omega, by omega, hc⟩
    · push Not at hc
      have h1 : f s ≤ ρ ^ (d + 1) * f (s + d + 1) := by
        change f s ≤ ρ ^ (d + 1 + 1) * f (s + d + 1 + 1) at h
        refine h.trans ?_
        have h2 : ρ ^ (d + 1 + 1) * f (s + d + 1 + 1) =
            ρ ^ (d + 1) * (ρ * f (s + d + 1 + 1)) := by
          rw [pow_succ ρ (d + 1)]
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left hc.le (by positivity)
      obtain ⟨j, h1, h2, h3⟩ := ih h1
      exact ⟨j, h1, by omega, h3⟩
lemma inv_mulVec_eq_zero_of_finrank_le [DecidableEq ι] (L : Matrix ι ι ℝ) (a : ι → ℝ)
    (G : Matrix ι ι ℤ) (hG : G.det ≠ 0) (I : Finset ι)
    (hI : ∀ j ∈ I, (fun i ↦ G i j) ∈ box L a) (hrank : Set.finrank ℤ (box L a) ≤ I.card)
    (x : ι → ℤ) (hx : x ∈ box L a) (j : ι) (hj : j ∉ I) :
    ((G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i ↦ (x i : ℚ)) j = 0 := by
  by_contra hne
  set Gq : Matrix ι ι ℚ := G.map (Int.cast : ℤ → ℚ) with hGq
  have hGq' : Gq = G.map (Int.castRingHom ℚ) := rfl
  have hGqdet : Gq.det ≠ 0 := by
    have h1 := (RingHom.map_det (Int.castRingHom ℚ) G).symm
    rw [RingHom.mapMatrix_apply] at h1
    rw [hGq', h1]
    simpa using hG
  have h1 : Matrix.cramer Gq (fun i ↦ (x i : ℚ)) j =
      Gq.det * (Gq⁻¹ *ᵥ fun i ↦ (x i : ℚ)) j := by
    rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.inv_def, Ring.inverse_eq_inv',
      Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hGqdet]
  have h2 : (G.updateCol j x).det ≠ 0 := by
    intro h0
    have h3 : (G.updateCol j x).map (Int.castRingHom ℚ) =
        Gq.updateCol j (fun i ↦ (x i : ℚ)) := by
      ext i k
      by_cases hk : k = j <;> simp [hk, hGq]
    have h4 := RingHom.map_det (Int.castRingHom ℚ) (G.updateCol j x)
    rw [RingHom.mapMatrix_apply, h3, h0] at h4
    rw [← Matrix.cramer_apply, h1] at h4
    simp only [map_zero, zero_eq_mul] at h4
    rcases h4 with h4 | h4
    · exact hGqdet h4
    · exact hne h4
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero h2
  have hli' := hli.comp (Subtype.val : (↥(insert j I)) → ι) Subtype.val_injective
  have h5 := card_le_setFinrank _ hli' (box L a) (fun k ↦ by
    change (fun i ↦ (G.updateCol j x) i k) ∈ box L a
    by_cases hk : (k : ι) = j
    · have h6 : (fun i ↦ (G.updateCol j x) i k) = x := by
        funext i
        simp [hk]
      rw [h6]
      exact hx
    · have h6 : (fun i ↦ (G.updateCol j x) i k) = fun i ↦ G i k := by
        funext i
        simp [hk]
      rw [h6]
      exact hI k ((Finset.mem_insert.mp k.2).resolve_left hk))
  rw [Fintype.card_coe, Finset.card_insert_of_notMem hj] at h5
  omega
lemma exists_minimaData [DecidableEq ι] [Nontrivial ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ Q₀ : ℝ, ∀ a : ι → ℝ, (∀ i, 0 < a i) → ∏ i, a i < size a ^ (-ε) →
      Q₀ ≤ size a → (∃ x ∈ box L a, x ≠ 0) →
      ∃ (lam : ι → ℝ) (G : Matrix ι ι ℤ) (T : Finset ι) (ρ : ℝ), MinimaData L ε C a lam G T ρ := by
  have hn2 : 2 ≤ (Fintype.card ι) := Fintype.one_lt_card
  have hnR : (2 : ℝ) ≤ (Fintype.card ι) := by exact_mod_cast hn2
  have hn1 : (0 : ℝ) < ((Fintype.card ι) : ℝ) - 1 := by linarith
  obtain ⟨P, hP1, hP⟩ := exists_norm_bound L hL
  have hdet : 0 < |L.det| := abs_pos.mpr hL
  have hfac : (0 : ℝ) < ((Fintype.card ι)).factorial := by exact_mod_cast Nat.factorial_pos _
  set c₀ : ℝ := |L.det| / ((Fintype.card ι)).factorial with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set β : ℝ := 1 / (((Fintype.card ι) : ℝ) * (((Fintype.card ι) : ℝ) - 1)) with hβ
  have hβpos : 0 < β := by positivity
  set C : ℝ := 1 + ((Fintype.card ι) : ℝ) ^ (Fintype.card ι) * |L.det| + P + c₀ ^ (-β) with hC
  have hcβ : 0 < c₀ ^ (-β) := Real.rpow_pos_of_pos hc₀pos _
  have hD0 : 0 ≤ ((Fintype.card ι) : ℝ) ^ (Fintype.card ι) * |L.det| := by positivity
  obtain ⟨R, hR⟩ := exists_forall_lt_rpow (1 / c₀) hε
  refine ⟨C, by linarith, R, fun a ha hprod hQ hx ↦ ?_⟩
  obtain ⟨lam, g, hmono, hpos, hli, hbox, hmin, hprodle⟩ := exists_successive_minima L hL a ha
  set Q := size a with hQdef
  have hQ1 : 1 ≤ Q := one_le_size ha
  have hQpos : 0 < Q := by linarith
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  set G : Matrix ι ι ℤ := Matrix.of fun l j ↦ g (e j) l with hGdef
  have hcol : ∀ j, (fun l ↦ G l j) = g (e j) := fun j ↦ rfl
  have hG : G.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hli' := hli.comp e e.injective
    rw [Fintype.linearIndependent_iff] at hli'
    apply hv0
    funext k
    refine hli' v ?_ k
    funext l
    have := congrFun hv l
    simpa [Matrix.mulVec, dotProduct, hGdef, mul_comm] using this
  have heval : ∀ i j, |eval L (fun l ↦ G l j) i| ≤ a i * lam (e j) := by
    intro i j
    rw [hcol, mul_comm]
    exact hbox (e j) i
  have hprod' : ∏ j, lam (e j) = ∏ j, lam j := Equiv.prod_comp e lam
  have hF1 := abs_det_le_of_eval_le L G hG a (fun j ↦ lam (e j)) heval
  rw [hprod'] at hF1
  have hapos : 0 < ∏ i, a i := Finset.prod_pos fun i _ ↦ ha i
  have hlampos : 0 < ∏ j, lam j := Finset.prod_pos fun i _ ↦ hpos i
  set last : Fin (Fintype.card ι) := ⟨(Fintype.card ι) - 1, by omega⟩ with hlast
  have hle_last : ∀ j, lam j ≤ lam last := fun j ↦
    hmono (Fin.mk_le_mk.mpr (by have := j.2; omega))
  have hprodlast : ∏ j, lam j ≤ lam last ^ (Fintype.card ι) := by
    have := Finset.prod_le_prod (s := Finset.univ) (fun j _ ↦ (hpos j).le)
      (fun j _ ↦ hle_last j)
    simpa using this
  set A := Q ^ ε with hA
  have hApos : 0 < A := Real.rpow_pos_of_pos hQpos _
  have hprodA : (∏ i, a i) < A⁻¹ := by rwa [hA, ← Real.rpow_neg hQpos.le]
  have hlastn : c₀ * A < lam last ^ (Fintype.card ι) := by
    have h1 : |L.det| < ((Fintype.card ι)).factorial * (A⁻¹ * lam last ^ (Fintype.card ι)) := by
      calc |L.det| ≤ ((Fintype.card ι)).factorial * ((∏ i, a i) * ∏ j, lam j) := hF1
        _ < ((Fintype.card ι)).factorial * (A⁻¹ * lam last ^ (Fintype.card ι)) :=
          mul_lt_mul_of_pos_left
            (mul_lt_mul hprodA hprodlast hlampos (inv_pos.mpr hApos).le) hfac
    rw [hc₀, div_mul_eq_mul_div, div_lt_iff₀ hfac]
    calc |L.det| * A < ((Fintype.card ι)).factorial * (A⁻¹ * lam last ^ (Fintype.card ι)) * A :=
          mul_lt_mul_of_pos_right h1 hApos
      _ = lam last ^ (Fintype.card ι) * ((Fintype.card ι)).factorial := by field_simp
  have hRQ := hR Q hQ
  have hcA : 1 < c₀ * A := by
    rw [div_lt_iff₀ hc₀pos] at hRQ
    linarith
  have hlast1 : 1 < lam last := by
    by_contra h
    push Not at h
    have := pow_le_one₀ (hpos last).le h (n := (Fintype.card ι))
    linarith
  set lamN : ℕ → ℝ := fun i ↦ if h : i < (Fintype.card ι) then lam ⟨i, h⟩ else lam last with hlamN
  have hlamN_fin : ∀ j : Fin (Fintype.card ι), lamN j = lam j := fun j ↦ by simp [hlamN, j.2]
  have hlamN_lt : ∀ i (h : i < (Fintype.card ι)), lamN i = lam ⟨i, h⟩ := fun i h ↦ by simp [hlamN, h]
  have hlamN_pos : ∀ i, 0 < lamN i := fun i ↦ by
    simp only [hlamN]
    split_ifs <;> exact hpos _
  have hlamN_mono : Monotone lamN := by
    intro i k hik
    simp only [hlamN]
    split_ifs with h1 h2 h2
    · exact hmono (Fin.mk_le_mk.mpr hik)
    · exact hle_last _
    · omega
    · exact le_rfl
  have hex : ∃ j, 1 < lamN j :=
    ⟨(Fintype.card ι) - 1, by rw [hlamN_lt ((Fintype.card ι) - 1) (by omega)]; exact hlast1⟩
  set j₂ := Nat.find hex with hj₂def
  have hj₂ : 1 < lamN j₂ := Nat.find_spec hex
  have hj₂min : ∀ i, i < j₂ → lamN i ≤ 1 := fun i hi ↦ not_lt.mp (Nat.find_min hex hi)
  have hj₂n : j₂ ≤ (Fintype.card ι) - 1 :=
    Nat.find_min' hex (by rw [hlamN_lt ((Fintype.card ι) - 1) (by omega)]; exact hlast1)
  have hj₂lt : j₂ < (Fintype.card ι) := by omega
  have hrank : Set.finrank ℤ (box L a) ≤ j₂ := by
    have := hmin ⟨j₂, hj₂lt⟩ 1 (by rw [← hlamN_lt j₂ hj₂lt]; exact hj₂)
    simpa using this
  set I : Finset ι := Finset.univ.filter (fun k ↦ (e k : ℕ) < j₂) with hI
  have hIcard : j₂ ≤ I.card := by
    have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin j₂))) (t := I)
      (fun p ↦ e.symm ⟨p, by omega⟩) (fun p _ ↦ by simp [hI]) (fun p _ q _ hpq ↦ by
        have := e.symm.injective hpq
        exact Fin.ext (by simpa using this))
    simpa using this
  have hIbox : ∀ k ∈ I, (fun i ↦ G i k) ∈ box L a := by
    intro k hk i
    have hk' : (e k : ℕ) < j₂ := (Finset.mem_filter.mp hk).2
    have h1 : lam (e k) ≤ 1 := by
      rw [← hlamN_fin]
      exact hj₂min _ hk'
    exact (heval i k).trans (mul_le_of_le_one_right (ha i).le h1)
  have hker : ∀ x ∈ box L a, ∀ k, j₂ ≤ (e k : ℕ) →
      ((G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ fun i ↦ (x i : ℚ)) k = 0 := fun x hx k hk ↦
    inv_mulVec_eq_zero_of_finrank_le L a G hG I hIbox (hrank.trans hIcard) x hx k
      (by simp only [hI, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
  have hj₂pos : 0 < j₂ := by
    by_contra h0
    obtain ⟨x, hxbox, hxne⟩ := hx
    apply hxne
    have h1 : (G.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ (fun i ↦ (x i : ℚ)) = 0 :=
      funext fun k ↦ hker x hxbox k (by omega)
    have hGq : (G.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      have h2 := (RingHom.map_det (Int.castRingHom ℚ) G).symm
      rw [RingHom.mapMatrix_apply] at h2
      change (G.map (Int.castRingHom ℚ)).det ≠ 0
      rw [h2]
      simpa using hG
    have h3 : (fun i ↦ (x i : ℚ)) = 0 := by
      have := congrArg (fun v ↦ (G.map (Int.cast : ℤ → ℚ)) *ᵥ v) h1
      simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit hGq)] using this
    funext i
    have h4 := congrFun h3 i
    simp only [Pi.zero_apply] at h4 ⊢
    exact_mod_cast h4
  have hlastpos := hpos last
  set ρ₀ : ℝ := (lam last ^ (Fintype.card ι)) ^ (-β) with hρ₀
  have hρ₀pos : 0 < ρ₀ := Real.rpow_pos_of_pos (pow_pos hlastpos _) _
  have hρ₀le1 : ρ₀ ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ hlast1.le) (by linarith)
  have hρ₀pow : ρ₀ ^ ((Fintype.card ι) - 1) = (lam last)⁻¹ := by
    rw [hρ₀, ← Real.rpow_natCast (lam last) (Fintype.card ι), ← Real.rpow_mul hlastpos.le,
      ← Real.rpow_natCast _ ((Fintype.card ι) - 1), ← Real.rpow_mul hlastpos.le, ← Real.rpow_neg_one]
    congr 1
    rw [hβ, Nat.cast_sub (by omega)]
    push_cast
    field_simp
  have hρ₀le : ρ₀ ≤ C * Q ^ (-(ε / ((Fintype.card ι) * (((Fintype.card ι) : ℝ) - 1)))) := by
    have h1 : ρ₀ ≤ (c₀ * A) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlastn.le (by linarith)
    have h2 : (c₀ * A) ^ (-β) = c₀ ^ (-β) * Q ^ (-(ε / ((Fintype.card ι) * (((Fintype.card ι) : ℝ) - 1)))) := by
      rw [Real.mul_rpow hc₀pos.le hApos.le, hA, ← Real.rpow_mul hQpos.le]
      congr 2
      rw [hβ]
      field_simp
    rw [h2] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hQpos _).le)
    rw [hC]
    linarith
  obtain ⟨k0, hk0s, hk0d, hk0⟩ := exists_ratio_le lamN ρ₀ hρ₀pos (j₂ - 1) ((Fintype.card ι) - 1 - j₂) (by
    have e1 : j₂ - 1 + ((Fintype.card ι) - 1 - j₂) + 1 = (Fintype.card ι) - 1 := by omega
    rw [e1, hlamN_lt ((Fintype.card ι) - 1) (by omega)]
    have h1 : lamN (j₂ - 1) ≤ 1 := hj₂min _ (by omega)
    have h2 : ρ₀ ^ ((Fintype.card ι) - 1) ≤ ρ₀ ^ ((Fintype.card ι) - 1 - j₂ + 1) :=
      pow_le_pow_of_le_one hρ₀pos.le hρ₀le1 (by omega)
    have h3 : (1 : ℝ) = ρ₀ ^ ((Fintype.card ι) - 1) * lam last := by
      rw [hρ₀pow, inv_mul_cancel₀ hlastpos.ne']
    calc lamN (j₂ - 1) ≤ 1 := h1
      _ = ρ₀ ^ ((Fintype.card ι) - 1) * lam last := h3
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hlastpos.le)
  have hk0n : k0 + 1 < (Fintype.card ι) := by omega
  set ρ := lamN k0 / lamN (k0 + 1) with hρ
  have hρpos : 0 < ρ := div_pos (hlamN_pos _) (hlamN_pos _)
  have hρle : ρ ≤ ρ₀ := by
    rw [hρ, div_le_iff₀ (hlamN_pos _)]
    exact hk0
  have hρmul : ρ * lamN (k0 + 1) = lamN k0 := div_mul_cancel₀ _ (hlamN_pos _).ne'
  set T : Finset ι := Finset.univ.filter (fun k ↦ k0 < (e k : ℕ)) with hT
  have hlam_ge : ∀ j, 1 ≤ C * lam (e j) * Q := by
    intro j
    have h1 := hP (g (e j)) (lam (e j) * Q) (hli.ne_zero (e j)) (fun i ↦ by
      refine (hbox (e j) i).trans ?_
      exact mul_le_mul_of_nonneg_left (le_size a i) (hpos _).le)
    have h2 : 0 ≤ lam (e j) * Q := mul_nonneg (hpos _).le hQpos.le
    have h3 : P ≤ C := by
      rw [hC]
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h3 h2]
  refine ⟨fun j ↦ lam (e j), G, T, ρ, ?_⟩
  exact
  { lam_pos := fun j ↦ hpos _
    det_ne := hG
    eval_le := heval
    prod_le := by
      rw [hprod']
      refine hprodle.trans ?_
      rw [hC]
      linarith
    lam_ge := hlam_ge
    card_pos := Finset.card_pos.mpr ⟨e.symm ⟨k0 + 1, hk0n⟩, by simp [hT]⟩
    card_lt := Finset.card_lt_univ_of_notMem (x := e.symm ⟨0, by omega⟩) (by simp [hT])
    rho_pos := hρpos
    rho_le_one := hρle.trans hρ₀le1
    rho_le := hρle.trans hρ₀le
    le_rho_mul := by
      intro i hi j hj
      have hi' : (e i : ℕ) ≤ k0 := by simpa [hT] using hi
      have hj' : k0 < (e j : ℕ) := by simpa [hT] using hj
      rw [← hlamN_fin, ← hlamN_fin]
      calc lamN (e i) ≤ lamN k0 := hlamN_mono hi'
        _ = ρ * lamN (k0 + 1) := hρmul.symm
        _ ≤ ρ * lamN (e j) := mul_le_mul_of_nonneg_left (hlamN_mono hj') hρpos.le
    rho_ge := ⟨e.symm ⟨k0 + 1, hk0n⟩, by simp [hT], by
      have h1 := hlam_ge (e.symm ⟨k0, by omega⟩)
      simp only [Equiv.apply_symm_apply] at h1 ⊢
      rw [← hlamN_lt (k0 + 1) hk0n, hρmul, hlamN_lt k0 (by omega)]
      exact h1⟩
    ker := fun x hx j hj ↦ hker x hx j (by
      have : k0 < (e j : ℕ) := by simpa [hT] using hj
      omega) }
lemma exists_sorted_equiv {S : Type*} [Fintype S] (w : S → ℝ) (t : S) (ht : ∀ s, w s ≤ w t) :
    ∃ f : Fin (Fintype.card S) ≃ S, Monotone (w ∘ f) ∧ ∀ p, p ≤ f.symm t := by
  classical
  let e₀ : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let w' : S → ℝ := fun s ↦ if s = t then w t + 1 else w s
  let σ := Tuple.sort (w' ∘ e₀)
  have hmono : Monotone ((w' ∘ e₀) ∘ σ) := Tuple.monotone_sort _
  let f : Fin (Fintype.card S) ≃ S := σ.trans e₀
  have hf : ∀ p, w' (f p) = ((w' ∘ e₀) ∘ σ) p := fun p ↦ rfl
  have htop : ∀ p, p ≤ f.symm t := by
    intro p
    by_contra h
    push Not at h
    have h1 := hmono h.le
    rw [← hf, ← hf, Equiv.apply_symm_apply] at h1
    have hp : f p ≠ t := fun hp ↦ by
      rw [← hp, Equiv.symm_apply_apply] at h
      exact lt_irrefl _ h
    simp only [w', hp, ↓reduceIte] at h1
    linarith [ht (f p)]
  refine ⟨f, fun p q hpq ↦ ?_, htop⟩
  change w (f p) ≤ w (f q)
  by_cases hq : f q = t
  · rw [hq]
    exact ht _
  · have hp : f p ≠ t := fun hp ↦ hq (by
      have h1 : q ≤ p := by
        rw [← Equiv.symm_apply_apply f p, hp]
        exact htop q
      rw [← le_antisymm hpq h1]
      exact hp)
    have h1 := hmono hpq
    rw [← hf, ← hf] at h1
    simpa [w', hp, hq] using h1
omit [Fintype ι] in
lemma prod_ofFinEmbEquiv_symm [LinearOrder ι] {m : ℕ} (x : ι → ℝ) (s : Set.powersetCard ι m) :
    ∏ i : Fin m, x (ofFinEmbEquiv.symm s i) = sprod x s := by
  have h : Finset.univ.map (ofFinEmbEquiv.symm s).toEmbedding = (s : Finset ι) := by
    rw [ofFinEmbEquiv_symm_apply]
    exact Finset.map_orderEmbOfFin_univ _ _
  rw [sprod, ← h, Finset.prod_map]
  rfl
omit [Fintype ι] in
lemma sprod_le_rho_mul [DecidableEq ι] {m : ℕ} (lam : ι → ℝ) (hlam : ∀ j, 0 < lam j) (ρ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (T τ : Set.powersetCard ι m)
    (hT : ∀ i ∉ (T : Finset ι), ∀ j ∈ (T : Finset ι), lam i ≤ ρ * lam j) (hτ : τ ≠ T) :
    sprod lam τ ≤ ρ * sprod lam T := by
  have hcard : ((τ : Finset ι) \ T).card = ((T : Finset ι) \ τ).card :=
    Finset.card_sdiff_comm ((Set.powersetCard.card_eq τ).trans (Set.powersetCard.card_eq T).symm)
  have h1 := Finset.prod_inter_mul_prod_sdiff (τ : Finset ι) T lam
  have h2 := Finset.prod_inter_mul_prod_sdiff (T : Finset ι) τ lam
  have hne : ((τ : Finset ι) \ T).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    exact hτ (Set.powersetCard.eq_iff_subset.mpr hsub)
  have hne' : ((T : Finset ι) \ τ).Nonempty := by
    rw [← Finset.card_pos, ← hcard, Finset.card_pos]
    exact hne
  obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image _ lam hne
  obtain ⟨j₂, hj₂, hmin⟩ := Finset.exists_min_image _ lam hne'
  have hij : lam i₁ ≤ ρ * lam j₂ :=
    hT i₁ (Finset.mem_sdiff.mp hi₁).2 j₂ (Finset.mem_sdiff.mp hj₂).1
  set d := ((τ : Finset ι) \ T).card with hd
  have hd1 : d ≠ 0 := (Finset.card_pos.mpr hne).ne'
  have h3 : ∏ i ∈ (τ : Finset ι) \ T, lam i ≤ lam i₁ ^ d := by
    have := Finset.prod_le_prod (s := (τ : Finset ι) \ T) (fun i _ ↦ (hlam i).le)
      (fun i hi ↦ hmax i hi)
    simpa using this
  have h4 : lam j₂ ^ d ≤ ∏ j ∈ (T : Finset ι) \ τ, lam j := by
    have := Finset.prod_le_prod (s := (T : Finset ι) \ τ) (fun i _ ↦ (hlam j₂).le)
      (fun i hi ↦ hmin i hi)
    simpa [← hcard] using this
  have h5 : lam i₁ ^ d ≤ ρ * lam j₂ ^ d := by
    calc lam i₁ ^ d ≤ (ρ * lam j₂) ^ d := pow_le_pow_left₀ (hlam i₁).le hij d
      _ = ρ ^ d * lam j₂ ^ d := mul_pow _ _ _
      _ ≤ ρ * lam j₂ ^ d :=
        mul_le_mul_of_nonneg_right (pow_le_of_le_one hρ.le hρ1 hd1) (pow_pos (hlam j₂) d).le
  have h6 : (τ : Finset ι) ∩ T = (T : Finset ι) ∩ τ := Finset.inter_comm _ _
  rw [sprod, sprod, ← h1, ← h2, h6]
  have hI : 0 < ∏ i ∈ (T : Finset ι) ∩ τ, lam i := Finset.prod_pos fun j _ ↦ hlam j
  have h7 : ∏ i ∈ (τ : Finset ι) \ T, lam i ≤ ρ * ∏ j ∈ (T : Finset ι) \ τ, lam j := by
    linarith [mul_le_mul_of_nonneg_left h4 hρ.le]
  calc _ ≤ (∏ i ∈ (T : Finset ι) ∩ τ, lam i) * (ρ * ∏ j ∈ (T : Finset ι) \ τ, lam j) :=
        mul_le_mul_of_nonneg_left h7 hI.le
    _ = _ := by ring
lemma exists_box_of_minima [LinearOrder ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0) (m : ℕ)
    (a lam : ι → ℝ) (G : Matrix ι ι ℤ) (T : Set.powersetCard ι m) (ρ : ℝ)
    (ha : ∀ i, 0 < a i) (hlam : ∀ j, 0 < lam j) (hG : G.det ≠ 0)
    (hLG : ∀ i j, |eval L (fun l ↦ G l j) i| ≤ a i * lam j) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hT : ∀ i ∉ (T : Finset ι), ∀ j ∈ (T : Finset ι), lam i ≤ ρ * lam j) :
    ∃ b : Set.powersetCard ι m → ℝ,
      (∀ s, ∃ t, b s = C0 ι m * sprod a s * (sprod lam t * if t = T then ρ else 1)) ∧
      ∏ s, b s = C0 ι m ^ Fintype.card (Set.powersetCard ι m) * (∏ s : Set.powersetCard ι m,
        sprod a s) * (∏ s : Set.powersetCard ι m, sprod lam s) * ρ ∧
      Fintype.card (Set.powersetCard ι m) ≤ Set.finrank ℤ (box (compound L m) b) + 1 ∧
      ∀ c : Set.powersetCard ι m → ℤ, c ≠ 0 → (∀ y ∈ box (compound L m) b, c ⬝ᵥ y = 0) →
        ∀ τ, τ ≠ T → c ⬝ᵥ (fun σ ↦ compound G m σ τ) = 0 := by
  set N := Fintype.card (Set.powersetCard ι m) with hN
  have hΛ : ∀ τ, τ ≠ T → sprod lam τ ≤ ρ * sprod lam T := fun τ hτ ↦
    sprod_le_rho_mul lam hlam ρ hρ hρ1 T τ hT hτ
  have hΛpos : ∀ τ : Set.powersetCard ι m, 0 < sprod lam τ := fun τ ↦
    Finset.prod_pos fun j _ ↦ hlam j
  have hApos : ∀ σ : Set.powersetCard ι m, 0 < sprod a σ := fun σ ↦
    Finset.prod_pos fun j _ ↦ ha j
  have hΛT : ∀ τ : Set.powersetCard ι m, sprod lam τ ≤ sprod lam T := by
    intro τ
    by_cases hτ : τ = T
    · rw [hτ]
    · exact (hΛ τ hτ).trans (mul_le_of_le_one_left (hΛpos T).le hρ1)
  obtain ⟨f, hfmono, hftop⟩ := exists_sorted_equiv (sprod lam) T hΛT
  set GR : Matrix ι ι ℝ := G.map (Int.castRingHom ℝ) with hGR
  have hGRdet : GR.det ≠ 0 := by
    have h1 := (RingHom.map_det (Int.castRingHom ℝ) G).symm
    rw [RingHom.mapMatrix_apply] at h1
    rw [hGR, h1]
    simpa using hG
  set A : Matrix (Set.powersetCard ι m) (Set.powersetCard ι m) ℝ := compound (L * GR) m with hA
  have hLGR : ∀ i j, (L * GR) i j = eval L (fun l ↦ G l j) i := fun i j ↦ by
    simp [Matrix.mul_apply, eval_apply, hGR]
  have hAbound : ∀ σ τ, |A σ τ| ≤ m.factorial * (sprod a σ * sprod lam τ) := by
    intro σ τ
    have := abs_det_le ((L * GR).submatrix (ofFinEmbEquiv.symm σ) (ofFinEmbEquiv.symm τ))
      (fun i ↦ a (ofFinEmbEquiv.symm σ i)) (fun j ↦ lam (ofFinEmbEquiv.symm τ j))
      (fun i j ↦ by rw [Matrix.submatrix_apply, hLGR]; exact hLG _ _)
    rwa [prod_ofFinEmbEquiv_symm, prod_ofFinEmbEquiv_symm, Fintype.card_fin] at this
  have hAdet : A.det ≠ 0 := by
    rw [hA, compound_mul, Matrix.det_mul]
    exact mul_ne_zero (compound_det_ne_zero L hL m) (compound_det_ne_zero GR hGRdet m)
  set M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun p q ↦ (sprod a (f p))⁻¹ * A (f p) (f q) with hM
  have hMdet : M.det ≠ 0 := by
    have h1 : M = (Matrix.of fun σ τ ↦ (sprod a σ)⁻¹ * A σ τ).submatrix f f := rfl
    rw [h1, Matrix.det_submatrix_equiv_self, Matrix.det_mul_column]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun σ _ ↦ inv_ne_zero (hApos σ).ne') hAdet
  set μ : Fin N → ℝ := fun q ↦ m.factorial * sprod lam (f q) with hμ
  have hμmono : Monotone μ := fun p q hpq ↦
    mul_le_mul_of_nonneg_left (hfmono hpq) (Nat.cast_nonneg _)
  have hMbound : ∀ p q, |M p q| ≤ μ q := by
    intro p q
    rw [hM, Matrix.of_apply, abs_mul, abs_inv, abs_of_pos (hApos _), inv_mul_le_iff₀ (hApos _)]
    calc |A (f p) (f q)| ≤ _ := hAbound _ _
      _ = _ := by ring
  obtain ⟨κ, U, hU1, hU0, hκ⟩ := exists_unipotent_mul_le M hMdet μ hμmono hMbound
  set U' : Matrix (Set.powersetCard ι m) (Set.powersetCard ι m) ℤ :=
    U.submatrix f.symm f.symm with hU'
  set V : Matrix (Set.powersetCard ι m) (Set.powersetCard ι m) ℤ := compound G m * U' with hV
  have hUdet : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := U) (fun i j hij ↦ hU0 i j hij)]
    simp [hU1]
  have hVdet : V.det ≠ 0 := by
    rw [hV, Matrix.det_mul, hU', Matrix.det_submatrix_equiv_self, hUdet, mul_one]
    intro h0
    apply compound_det_ne_zero GR hGRdet m
    rw [hGR, compound_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hkey : ∀ σ q, eval (compound L m) (fun σ' ↦ V σ' (f q)) σ =
      sprod a σ * (M * U.map (Int.cast : ℤ → ℝ)) (f.symm σ) q := by
    intro σ q
    have h1 : eval (compound L m) (fun σ' ↦ V σ' (f q)) σ =
        (compound L m * V.map (Int.castRingHom ℝ)) σ (f q) := by
      simp [eval_apply, Matrix.mul_apply]
    have h2 : V.map (Int.castRingHom ℝ) = compound GR m * U'.map (Int.castRingHom ℝ) := by
      rw [hV, Matrix.map_mul, hGR, compound_map]
    rw [h1, h2, ← Matrix.mul_assoc, ← compound_mul, ← hA, Matrix.mul_apply, Matrix.mul_apply,
      Finset.mul_sum, ← Equiv.sum_comp f]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hU', hM, Matrix.map_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.of_apply, Equiv.apply_symm_apply, Int.coe_castRingHom]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (hApos σ).ne', one_mul]
  set B : Set.powersetCard ι m → ℝ := fun τ ↦ sprod lam τ * (if τ = T then ρ else 1) with hB
  set π : Set.powersetCard ι m ≃ Set.powersetCard ι m := f.symm.trans (κ.symm.trans f) with hπ
  set b : Set.powersetCard ι m → ℝ := fun σ ↦ C0 ι m * sprod a σ * B (π σ) with hb
  have hbox : ∀ τ, τ ≠ T → (fun σ' ↦ V σ' τ) ∈ box (compound L m) b := by
    intro τ hτ σ
    obtain ⟨q, rfl⟩ := f.surjective τ
    have hq : q < f.symm T :=
      lt_of_le_of_ne (hftop q) (fun h ↦ hτ (by rw [h, Equiv.apply_symm_apply]))
    set i := κ.symm (f.symm σ) with hi
    have hκi : f.symm σ = κ i := by rw [hi, Equiv.apply_symm_apply]
    have hπσ : π σ = f i := rfl
    have hAσ := hApos σ
    rw [hkey, abs_mul, abs_of_pos hAσ, hκi, hb]
    simp only [hπσ]
    have h1 := hκ i q
    have h2 : (2 : ℝ) ^ ((i : ℕ) + q + 2) ≤ 4 ^ N := by
      have h4 : (4 : ℝ) ^ N = 2 ^ (2 * N) := by
        rw [pow_mul]
        norm_num
      rw [h4]
      exact pow_le_pow_right₀ (by norm_num) (by have := i.2; have := q.2; omega)
    have h3 : sprod lam (f (min i q)) ≤ B (f i) := by
      simp only [hB]
      by_cases hfi : f i = T
      · have hiq : min i q = q :=
          min_eq_right (by rw [← hfi, Equiv.symm_apply_apply] at hq; exact hq.le)
        simp only [hiq, hfi, ↓reduceIte]
        rw [mul_comm]
        exact hΛ _ hτ
      · simp only [hfi, ↓reduceIte, mul_one]
        exact hfmono (min_le_left _ _)
    have hY : μ (min i q) = m.factorial * sprod lam (f (min i q)) := rfl
    have hW'pos := hΛpos (f (min i q))
    rw [hY] at h1
    generalize |(M * U.map (Int.cast : ℤ → ℝ)) (κ i) q| = X at h1 ⊢
    generalize (2 : ℝ) ^ ((i : ℕ) + (q : ℕ) + 2) = Z at h1 h2
    generalize B (f i) = W at h3 ⊢
    generalize sprod lam (f (min i q)) = W' at h3 h1 hW'pos
    generalize sprod a σ = Aσ at hAσ ⊢
    have hm0 : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    calc Aσ * X ≤ Aσ * (Z * (m.factorial * W')) := mul_le_mul_of_nonneg_left h1 hAσ.le
      _ ≤ Aσ * (4 ^ N * (m.factorial * W)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h2
            (mul_le_mul_of_nonneg_left h3 hm0.le) (by positivity) (by positivity)) hAσ.le
      _ = C0 ι m * Aσ * W := by
          rw [C0]
          ring
  refine ⟨b, fun σ ↦ ⟨π σ, rfl⟩, ?_, ?_, ?_⟩
  · have h1 : ∏ τ : Set.powersetCard ι m, B τ =
        (∏ τ : Set.powersetCard ι m, sprod lam τ) * ρ := by
      simp only [hB, Finset.prod_mul_distrib]
      rw [Finset.prod_ite_eq' Finset.univ T (fun _ ↦ ρ)]
      simp
    simp only [hb]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Equiv.prod_comp π B, h1]
    ring
  · have hli : LinearIndependent ℤ V.col := Matrix.linearIndependent_cols_of_det_ne_zero hVdet
    have hli' := hli.comp (Subtype.val : {τ // τ ≠ T} → _) Subtype.val_injective
    have h1 := card_le_setFinrank _ hli' _ (fun τ ↦ hbox τ.1 τ.2)
    have h2 : Fintype.card {τ : Set.powersetCard ι m // τ ≠ T} = N - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    omega
  · intro c _ hy τ hτ
    set w : Fin N → ℤ := fun q ↦ c ⬝ᵥ (fun σ ↦ compound G m σ (f q)) with hw
    have hsum : ∀ q, c ⬝ᵥ (fun σ' ↦ V σ' (f q)) = ∑ p, w p * U p q := by
      intro q
      simp only [hw, hV, hU', dotProduct, Matrix.mul_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm, ← Equiv.sum_comp f]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      simp [mul_assoc]
    have hw0 : ∀ k : ℕ, ∀ q : Fin N, (q : ℕ) = k → q < f.symm T → w q = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro q hqk hq
        have h1 := hy _ (hbox (f q) (fun h ↦ by
          rw [← h, Equiv.symm_apply_apply] at hq
          exact lt_irrefl _ hq))
        rw [hsum, Finset.sum_eq_single q] at h1
        · rwa [hU1, mul_one] at h1
        · intro p _ hpq
          rcases lt_or_gt_of_ne hpq with h | h
          · rw [ih p (by rw [← hqk]; exact h) p rfl (h.trans hq), zero_mul]
          · rw [hU0 p q h, mul_zero]
        · simp
    obtain ⟨q, rfl⟩ := f.surjective τ
    exact hw0 q q rfl (lt_of_le_of_ne (hftop q) (fun h ↦ hτ (by rw [h, Equiv.apply_symm_apply])))
lemma prod_sprod (x : ι → ℝ) (m : ℕ) (hm : 0 < m) :
    ∏ s : Set.powersetCard ι m, sprod x s =
      (∏ i, x i) ^ (Fintype.card ι - 1).choose (m - 1) := by
  classical
  have h1 : ∏ s : Set.powersetCard ι m, sprod x s =
      ∏ s ∈ Finset.powersetCard m (Finset.univ : Finset ι), ∏ i ∈ s, x i :=
    (Finset.prod_subtype (Finset.powersetCard m (Finset.univ : Finset ι))
      (p := (· ∈ Set.powersetCard ι m)) (by simp) (fun s ↦ ∏ i ∈ s, x i)).symm
  rw [h1]
  have h2 : ∀ s ∈ Finset.powersetCard m (Finset.univ : Finset ι),
      ∏ i ∈ s, x i = ∏ i, if i ∈ s then x i else 1 := fun s _ ↦ by
    simp [Finset.prod_ite_mem]
  rw [Finset.prod_congr rfl h2, Finset.prod_comm, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  congr 1
  have := Finset.card_filter_powersetCard_subset {i} (Finset.univ : Finset ι) m (by simp)
    (by rw [Finset.card_singleton]; exact hm)
  simpa [Finset.card_univ] using this
lemma exists_det_ne_zero_of_finrank {κ : Type*} [Fintype κ] [DecidableEq κ] (S : Set (κ → ℤ))
    (h : Fintype.card κ ≤ Set.finrank ℤ S) :
    ∃ X : Matrix κ κ ℤ, X.det ≠ 0 ∧ ∀ j, (fun i ↦ X i j) ∈ S := by
  let castL : (κ → ℤ) →ₗ[ℤ] (κ → ℚ) := (Algebra.linearMap ℤ ℚ).compLeft κ
  have hcastL : ∀ x i, castL x i = (x i : ℚ) := fun x i ↦ by simp [castL]
  have hinj : Function.Injective castL := fun x y hxy ↦ by
    funext i
    have := congrFun hxy i
    rw [hcastL, hcastL] at this
    exact_mod_cast this
  obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_finrank
    (R := ℤ) (M := Submodule.span ℤ S) h
  let F : Fin (Fintype.card κ) → κ → ℚ := fun i ↦ castL (f i).1
  have hF : LinearIndependent ℚ F := by
    have h1 : LinearIndependent ℤ (fun i ↦ (f i : κ → ℤ)) :=
      hf.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have h2 : LinearIndependent ℤ F := h1.map' castL (LinearMap.ker_eq_bot.mpr hinj)
    exact (LinearIndependent.iff_fractionRing ℤ ℚ).mp h2
  have hFV : ∀ i, F i ∈ Submodule.span ℚ (castL '' S) := by
    intro i
    have h1 : Submodule.span ℤ S ≤
        ((Submodule.span ℚ (castL '' S)).restrictScalars ℤ).comap castL :=
      Submodule.span_le.mpr fun x hx ↦ Submodule.subset_span ⟨x, hx, rfl⟩
    exact h1 (f i).2
  have hVtop : Submodule.span ℚ (castL '' S) = ⊤ := by
    have h1 := hF.span_eq_top_of_card_eq_finrank' (by simp)
    refine top_le_iff.mp (h1 ▸ Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    exact hFV i
  obtain ⟨b, hbS, hbspan, hbli⟩ := exists_linearIndependent ℚ (castL '' S)
  have hbtop : ⊤ ≤ Submodule.span ℚ (Set.range ((↑) : b → κ → ℚ)) := by
    rw [Subtype.range_coe, hbspan]
    exact hVtop.ge
  let bas := Module.Basis.mk hbli hbtop
  have : Finite b := Module.Finite.finite_basis bas
  have := Fintype.ofFinite b
  have hcard : Fintype.card κ = Fintype.card b := by
    rw [← Module.finrank_eq_card_basis bas, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ b := Fintype.equivOfCardEq hcard
  have hx : ∀ k, ∃ x ∈ S, castL x = (e k : κ → ℚ) := fun k ↦ hbS (e k).2
  choose x hxS hxe using hx
  refine ⟨Matrix.of fun i j ↦ x j i, ?_, fun j ↦ hxS j⟩
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hli2 : LinearIndependent ℚ (fun k ↦ castL (x k)) := by
    have h1 := hbli.comp e e.injective
    have h2 : (fun k ↦ castL (x k)) = ((↑) : b → κ → ℚ) ∘ e := funext fun k ↦ hxe k
    rw [h2]
    exact h1
  rw [Fintype.linearIndependent_iff] at hli2
  have h0 : ∑ k, (v k : ℚ) • castL (x k) = 0 := by
    funext i
    have h1 := congrArg (Int.cast : ℤ → ℚ) (congrFun hv i)
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, Int.cast_sum,
      Int.cast_mul, Int.cast_zero] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, hcastL, smul_eq_mul, Pi.zero_apply]
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  apply hv0
  funext k
  exact_mod_cast hli2 _ h0 k
lemma finrank_box_lt {κ : Type*} [Fintype κ] [DecidableEq κ] (M : Matrix κ κ ℝ) (b : κ → ℝ)
    (h : (Fintype.card κ).factorial * ∏ i, b i < |M.det|) :
    Set.finrank ℤ (box M b) < Fintype.card κ := by
  by_contra hlt
  push Not at hlt
  obtain ⟨X, hX, hXS⟩ := exists_det_ne_zero_of_finrank (box M b) hlt
  have h1 := abs_det_le_of_eval_le M X hX b (fun _ ↦ 1)
    (fun i j ↦ by rw [mul_one]; exact hXS j i)
  simp only [Finset.prod_const_one, mul_one] at h1
  linarith
omit [Fintype ι] in
lemma sprod_le_pow {m : ℕ} (x : ι → ℝ) (B : ℝ) (hx : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ B)
    (s : Set.powersetCard ι m) : sprod x s ≤ B ^ m := by
  have h1 : sprod x s ≤ ∏ _i ∈ (s : Finset ι), B :=
    Finset.prod_le_prod (fun i _ ↦ hx i) (fun i _ ↦ h i)
  rwa [Finset.prod_const, Set.powersetCard.card_eq] at h1
omit [Fintype ι] in
lemma pow_le_sprod {m : ℕ} (x : ι → ℝ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ i, B ≤ x i)
    (s : Set.powersetCard ι m) : B ^ m ≤ sprod x s := by
  have h1 : ∏ _i ∈ (s : Finset ι), B ≤ sprod x s :=
    Finset.prod_le_prod (fun i _ ↦ hB) (fun i _ ↦ h i)
  rwa [Finset.prod_const, Set.powersetCard.card_eq] at h1
lemma exists_compound_box_of_minimaData [LinearOrder ι] [Nontrivial ι] (L : Matrix ι ι ℝ)
    (hL : L.det ≠ 0) {ε : ℝ} (hε : 0 < ε) (C : ℝ) (hC : 1 ≤ C) (Q₁ : ℝ) (m : ℕ) :
    ∃ Q₀ : ℝ, ∀ (a lam : ι → ℝ) (G : Matrix ι ι ℤ) (T : Finset ι) (ρ : ℝ),
      MinimaData L ε C a lam G T ρ → T.card = m → (∀ i, 0 < a i) → Q₀ ≤ size a →
      ∃ b : Set.powersetCard ι m → ℝ,
        (∀ s, 0 < b s) ∧ ∏ s, b s < size b ^ (-(ε / (2 * (Fintype.card ι : ℝ) ^ 3))) ∧
        Q₁ ≤ size b ∧
        Set.finrank ℤ (box (compound L m) b) + 1 = (Fintype.card ι).choose m ∧
        ∀ c : Set.powersetCard ι m → ℤ, c ≠ 0 → (∀ y ∈ box (compound L m) b, c ⬝ᵥ y = 0) →
          ∀ x ∈ box L a, Phi m c ⬝ᵥ x = 0 := by
  set n := Fintype.card ι with hn
  have hn2 : 2 ≤ n := Fintype.one_lt_card
  set N := Fintype.card (Set.powersetCard ι m) with hN
  have hNchoose : N = n.choose m := by
    rw [hN, ← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_eq_fintype_card]
  set α : ℝ := ε / (n * ((n : ℝ) - 1)) with hα
  set d : ℝ := ε / (2 * (n : ℝ) ^ 3) with hd
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have hαpos : 0 < α := by positivity
  have hdpos : 0 < d := by positivity
  have hγ : 0 < α - 2 * n * d := by
    have h1 : α - 2 * n * d = ε / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) := by
      rw [hα, hd]
      field_simp
      ring
    rw [h1]
    positivity
  set δ := |(compound L m).det| with hδdef
  have hδ : 0 < δ := abs_pos.mpr (compound_det_ne_zero L hL m)
  have hC0 : 1 ≤ C0 ι m := by
    have h1 : (1 : ℝ) ≤ 4 ^ Fintype.card (Set.powersetCard ι m) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [C0]
    nlinarith
  have hC0pos : 0 < C0 ι m := by linarith
  have hCpos : 0 < C := by linarith
  set K₁ : ℝ := C0 ι m ^ N * C ^ ((n - 1).choose (m - 1)) * C with hK₁
  set K₂ : ℝ := C0 ι m * C ^ (n + 1) with hK₂
  have hK₁pos : 0 < K₁ := by positivity
  have hK₂pos : 0 < K₂ := by positivity
  obtain ⟨R1, hR1⟩ := exists_forall_lt_rpow (N.factorial * K₁ / δ) hαpos
  obtain ⟨R2, hR2⟩ := exists_forall_lt_rpow (K₁ * (max Q₁ 1) ^ N) hαpos
  obtain ⟨R3, hR3⟩ := exists_forall_lt_rpow (K₁ * K₂ ^ d) hγ
  refine ⟨max R1 (max R2 R3), ?_⟩
  intro a lam G T ρ hD hTm ha hQ0
  have hm : 0 < m := hTm ▸ hD.card_pos
  have hmn : m < n := hTm ▸ hD.card_lt
  have : Nonempty (Set.powersetCard ι m) := ⟨⟨T, hTm⟩⟩
  set T' : Set.powersetCard ι m := ⟨T, hTm⟩ with hT'
  set Q := size a with hQdef
  have hQ1 : 1 ≤ Q := one_le_size ha
  have hQpos : 0 < Q := by linarith
  specialize hR1 Q ((le_max_left _ _).trans hQ0)
  specialize hR2 Q (((le_max_left _ _).trans (le_max_right _ _)).trans hQ0)
  specialize hR3 Q (((le_max_right _ _).trans (le_max_right _ _)).trans hQ0)
  obtain ⟨b, hbform, hbprod, hbrank, hbc⟩ := exists_box_of_minima L hL m a lam G T' ρ ha
    hD.lam_pos hD.det_ne hD.eval_le hD.rho_pos hD.rho_le_one hD.le_rho_mul
  have hρ := hD.rho_pos
  have hlam := hD.lam_pos
  set u := C * Q with hu
  have hupos : 0 < u := by positivity
  have hlam_ge : ∀ j, u⁻¹ ≤ lam j := fun j ↦ by
    rw [inv_le_iff_one_le_mul₀ hupos]
    linarith [hD.lam_ge j]
  have ha_le : ∀ i, a i ≤ Q := le_size a
  have ha_ge : ∀ i, Q⁻¹ ≤ a i := inv_size_le ha
  have hprodlam : ∏ j, lam j ≤ C * Q ^ n := by
    have h1 : (Q⁻¹) ^ n ≤ ∏ i, a i := by
      have := Finset.prod_le_prod (s := Finset.univ) (fun i _ ↦ (inv_pos.mpr hQpos).le)
        (fun i _ ↦ ha_ge i)
      simpa [Finset.prod_const, Finset.card_univ] using this
    have h2 : 0 < ∏ j, lam j := Finset.prod_pos fun j _ ↦ hlam j
    have h3 : (∏ j, lam j) * (Q⁻¹) ^ n ≤ C :=
      (mul_le_mul_of_nonneg_left h1 h2.le).trans hD.prod_le
    calc ∏ j, lam j = (∏ j, lam j) * (Q⁻¹) ^ n * Q ^ n := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hQpos.ne', one_pow, mul_one]
      _ ≤ C * Q ^ n := mul_le_mul_of_nonneg_right h3 (by positivity)
  have h_sl_le : ∀ t : Set.powersetCard ι m, sprod lam t ≤ C * Q ^ n * u ^ (n - m) := by
    intro t
    have h1 := Finset.prod_mul_prod_compl (t : Finset ι) lam
    have h2 : (u⁻¹) ^ (n - m) ≤ ∏ j ∈ (t : Finset ι)ᶜ, lam j := by
      have := Finset.prod_le_prod (s := (t : Finset ι)ᶜ) (fun i _ ↦ (inv_pos.mpr hupos).le)
        (fun i _ ↦ hlam_ge i)
      simpa [Finset.prod_const, Finset.card_compl, ← hn] using this
    have h3 : 0 < sprod lam t := Finset.prod_pos fun j _ ↦ hlam j
    have h4 : sprod lam t * (u⁻¹) ^ (n - m) ≤ C * Q ^ n :=
      ((mul_le_mul_of_nonneg_left h2 h3.le).trans_eq h1).trans hprodlam
    calc sprod lam t = sprod lam t * (u⁻¹) ^ (n - m) * u ^ (n - m) := by
          rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ hupos.ne', one_pow, mul_one]
      _ ≤ C * Q ^ n * u ^ (n - m) := mul_le_mul_of_nonneg_right h4 (by positivity)
  have h_B_ge : ∀ t : Set.powersetCard ι m,
      (u⁻¹) ^ m ≤ sprod lam t * (if t = T' then ρ else 1) := by
    intro t
    split_ifs with ht
    · subst ht
      obtain ⟨j₁, hj₁, hj₁'⟩ := hD.rho_ge
      have h1 : sprod lam T' = lam j₁ * ∏ j ∈ T.erase j₁, lam j :=
        (Finset.mul_prod_erase T lam hj₁).symm
      have h2 : u⁻¹ ≤ ρ * lam j₁ := by
        rw [inv_le_iff_one_le_mul₀ hupos]
        linarith
      have h3 : (u⁻¹) ^ (m - 1) ≤ ∏ j ∈ T.erase j₁, lam j := by
        have := Finset.prod_le_prod (s := T.erase j₁) (fun i _ ↦ (inv_pos.mpr hupos).le)
          (fun i _ ↦ hlam_ge i)
        simpa [Finset.prod_const, Finset.card_erase_of_mem hj₁, hTm] using this
      calc (u⁻¹) ^ m = u⁻¹ * (u⁻¹) ^ (m - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hm]
        _ ≤ (ρ * lam j₁) * ∏ j ∈ T.erase j₁, lam j :=
            mul_le_mul h2 h3 (by positivity) (mul_pos hρ (hlam j₁)).le
        _ = _ := by rw [h1]; ring
    · rw [mul_one]
      exact pow_le_sprod lam _ (inv_pos.mpr hupos).le hlam_ge t
  have h_B_le : ∀ t : Set.powersetCard ι m,
      sprod lam t * (if t = T' then ρ else 1) ≤ C * Q ^ n * u ^ (n - m) := by
    intro t
    have h3 : 0 < sprod lam t := Finset.prod_pos fun j _ ↦ hlam j
    refine le_trans ?_ (h_sl_le t)
    split_ifs
    · exact mul_le_of_le_one_right h3.le hD.rho_le_one
    · rw [mul_one]
  have h_A_le : ∀ s : Set.powersetCard ι m, sprod a s ≤ Q ^ m :=
    sprod_le_pow a Q (fun i ↦ (ha i).le) ha_le
  have h_A_ge : ∀ s : Set.powersetCard ι m, (Q⁻¹) ^ m ≤ sprod a s :=
    pow_le_sprod a _ (inv_pos.mpr hQpos).le ha_ge
  have h_A_pos : ∀ s : Set.powersetCard ι m, 0 < sprod a s := fun s ↦
    Finset.prod_pos fun j _ ↦ ha j
  have hbpos : ∀ s, 0 < b s := by
    intro s
    obtain ⟨t, ht⟩ := hbform s
    rw [ht]
    have := (pow_pos (inv_pos.mpr hupos) m).trans_le (h_B_ge t)
    have := h_A_pos s
    positivity
  have hb_le : ∀ s, b s ≤ K₂ * Q ^ (2 * n) := by
    intro s
    obtain ⟨t, ht⟩ := hbform s
    rw [ht]
    have hB0 := (pow_pos (inv_pos.mpr hupos) m).le.trans (h_B_ge t)
    calc C0 ι m * sprod a s * (sprod lam t * if t = T' then ρ else 1)
        ≤ C0 ι m * Q ^ m * (C * Q ^ n * u ^ (n - m)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h_A_le s) hC0pos.le) (h_B_le t) hB0
            (by positivity)
      _ = C0 ι m * C ^ (n - m + 1) * (Q ^ m * Q ^ n * Q ^ (n - m)) := by
          rw [hu, mul_pow, pow_succ]
          ring
      _ = C0 ι m * C ^ (n - m + 1) * Q ^ (2 * n) := by
          rw [← pow_add, ← pow_add]
          congr 2
          omega
      _ ≤ K₂ * Q ^ (2 * n) := by
          rw [hK₂]
          gcongr
          omega
  have hb_inv : ∀ s, (b s)⁻¹ ≤ K₂ * Q ^ (2 * n) := by
    intro s
    obtain ⟨t, ht⟩ := hbform s
    have h1 : (Q ^ m * u ^ m)⁻¹ ≤ b s := by
      rw [ht, mul_inv, ← inv_pow, ← inv_pow]
      calc (Q⁻¹) ^ m * (u⁻¹) ^ m = 1 * (Q⁻¹) ^ m * (u⁻¹) ^ m := by ring
        _ ≤ C0 ι m * sprod a s * (sprod lam t * if t = T' then ρ else 1) :=
          mul_le_mul (mul_le_mul hC0 (h_A_ge s) (by positivity) (by positivity)) (h_B_ge t)
            (by positivity) (by have := h_A_pos s; positivity)
    have h2 : (b s)⁻¹ ≤ Q ^ m * u ^ m := inv_le_of_inv_le₀ (by positivity) h1
    refine h2.trans ?_
    calc Q ^ m * u ^ m = 1 * C ^ m * Q ^ (2 * m) := by
          rw [hu, mul_pow, two_mul, pow_add]
          ring
      _ ≤ C0 ι m * C ^ (n + 1) * Q ^ (2 * n) := by
          gcongr
          omega
  have hsize_le : size b ≤ K₂ * Q ^ (2 * n) := size_le hb_le hb_inv
  have hsize1 : 1 ≤ size b := one_le_size hbpos
  have hsize_pos : 0 < size b := by linarith
  set A := Q ^ α with hA
  have hApos : 0 < A := Real.rpow_pos_of_pos hQpos α
  have hprod_pos : 0 < ∏ s, b s := Finset.prod_pos fun s _ ↦ hbpos s
  have hprod_le : ∏ s, b s ≤ K₁ * A⁻¹ := by
    rw [hbprod, prod_sprod a m hm, prod_sprod lam m hm, hK₁]
    have h1 : (∏ i, a i) ^ (n - 1).choose (m - 1) * (∏ i, lam i) ^ (n - 1).choose (m - 1) ≤
        C ^ (n - 1).choose (m - 1) := by
      rw [← mul_pow, mul_comm]
      refine pow_le_pow_left₀ ?_ hD.prod_le _
      have := Finset.prod_pos (s := Finset.univ) fun j _ ↦ hlam j
      have := Finset.prod_pos (s := Finset.univ) fun j _ ↦ ha j
      positivity
    have h2 : ρ ≤ C * A⁻¹ := by
      rw [hA, ← Real.rpow_neg hQpos.le]
      exact hD.rho_le
    calc C0 ι m ^ N * (∏ i, a i) ^ (n - 1).choose (m - 1) * (∏ i, lam i) ^ (n - 1).choose (m - 1) * ρ
        = C0 ι m ^ N * ((∏ i, a i) ^ (n - 1).choose (m - 1) *
            (∏ i, lam i) ^ (n - 1).choose (m - 1)) * ρ := by ring
      _ ≤ C0 ι m ^ N * C ^ (n - 1).choose (m - 1) * (C * A⁻¹) := by
          gcongr
      _ = _ := by ring
  have hprod_ge : 1 ≤ size b ^ N * ∏ s, b s := by
    have h1 : ∏ _s : Set.powersetCard ι m, (size b)⁻¹ ≤ ∏ s, b s :=
      Finset.prod_le_prod (fun s _ ↦ (inv_pos.mpr hsize_pos).le) (fun s _ ↦ inv_size_le hbpos s)
    rw [Finset.prod_const, Finset.card_univ, ← hN] at h1
    calc (1 : ℝ) = size b ^ N * (size b)⁻¹ ^ N := by
          rw [← mul_pow, mul_inv_cancel₀ hsize_pos.ne', one_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  refine ⟨b, hbpos, ?_, ?_, ?_, ?_⟩
  ·
    have hk : 0 < K₂ ^ d := Real.rpow_pos_of_pos hK₂pos d
    have hBq : 0 < Q ^ (-(2 * n * d)) := Real.rpow_pos_of_pos hQpos _
    have h1 : K₁ * K₂ ^ d < A * Q ^ (-(2 * n * d)) := by
      rw [hA, ← Real.rpow_add hQpos, ← sub_eq_add_neg]
      exact hR3
    have h2 : (K₂ * Q ^ (2 * n)) ^ (-d) = (K₂ ^ d)⁻¹ * Q ^ (-(2 * n * d)) := by
      rw [Real.mul_rpow hK₂pos.le (by positivity), Real.rpow_neg hK₂pos.le,
        ← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]
      congr 2
      push_cast
      ring
    have h3 : (K₂ * Q ^ (2 * n)) ^ (-d) ≤ size b ^ (-d) :=
      Real.rpow_le_rpow_of_nonpos hsize_pos hsize_le (by linarith)
    calc ∏ s, b s ≤ K₁ * A⁻¹ := hprod_le
      _ = (K₁ * K₂ ^ d) * (A⁻¹ * (K₂ ^ d)⁻¹) := by field_simp
      _ < (A * Q ^ (-(2 * n * d))) * (A⁻¹ * (K₂ ^ d)⁻¹) :=
          mul_lt_mul_of_pos_right h1 (by positivity)
      _ = (K₂ ^ d)⁻¹ * Q ^ (-(2 * n * d)) := by field_simp
      _ = (K₂ * Q ^ (2 * n)) ^ (-d) := h2.symm
      _ ≤ size b ^ (-d) := h3
  ·
    refine (le_max_left Q₁ 1).trans ?_
    by_contra h
    push Not at h
    have h1 : size b ^ N ≤ max Q₁ 1 ^ N := pow_le_pow_left₀ hsize_pos.le h.le N
    have h2 : size b ^ N * ∏ s, b s ≤ max Q₁ 1 ^ N * (K₁ * A⁻¹) :=
      mul_le_mul h1 hprod_le hprod_pos.le (by positivity)
    have h3 : max Q₁ 1 ^ N * (K₁ * A⁻¹) < 1 := by
      have : max Q₁ 1 ^ N * (K₁ * A⁻¹) = (K₁ * max Q₁ 1 ^ N) / A := by
        field_simp
      rw [this, div_lt_one hApos]
      exact hR2
    linarith
  ·
    have h1 : (N.factorial : ℝ) * ∏ s, b s < δ := by
      have h2 : (N.factorial : ℝ) * K₁ < δ * A := by
        rwa [div_lt_iff₀' hδ] at hR1
      calc (N.factorial : ℝ) * ∏ s, b s ≤ N.factorial * (K₁ * A⁻¹) := by gcongr
        _ = (N.factorial * K₁) * A⁻¹ := by ring
        _ < (δ * A) * A⁻¹ := mul_lt_mul_of_pos_right h2 (inv_pos.mpr hApos)
        _ = δ := by field_simp
    have h2 := finrank_box_lt (compound L m) b h1
    omega
  · intro c hc hy x hx
    exact Phi_dotProduct_eq_zero m hm c hc G hD.det_ne T' (hbc c hc hy) x (hD.ker x hx)
theorem exists_compound_box [LinearOrder ι] [Nontrivial ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Φ : (m : ℕ) → (Set.powersetCard ι m → ℤ) → (ι → ℤ), (∀ m c, Φ m c ≠ 0) ∧
      ∀ Q₁ : ℝ, ∃ Q₀ : ℝ, ∀ a : ι → ℝ, (∀ i, 0 < a i) → ∏ i, a i < size a ^ (-ε) → Q₀ ≤ size a →
        (∃ x ∈ box L a, x ≠ 0) →
        ∃ m : ℕ, 0 < m ∧ m < Fintype.card ι ∧ ∃ b : Set.powersetCard ι m → ℝ,
          (∀ s, 0 < b s) ∧ ∏ s, b s < size b ^ (-(ε / (2 * (Fintype.card ι : ℝ) ^ 3))) ∧
          Q₁ ≤ size b ∧
          Set.finrank ℤ (box (compound L m) b) + 1 = (Fintype.card ι).choose m ∧
          ∀ c : Set.powersetCard ι m → ℤ, c ≠ 0 → (∀ y ∈ box (compound L m) b, c ⬝ᵥ y = 0) →
            ∀ x ∈ box L a, Φ m c ⬝ᵥ x = 0 := by
  obtain ⟨C, hC, QA, hA⟩ := exists_minimaData L hL hε
  refine ⟨Phi, Phi_ne_zero, fun Q₁ ↦ ?_⟩
  choose QB hB using exists_compound_box_of_minimaData L hL hε C hC Q₁
  refine ⟨max QA (∑ m ∈ Finset.range (Fintype.card ι), |QB m|), fun a ha hprod hQ hx ↦ ?_⟩
  obtain ⟨lam, G, T, ρ, hD⟩ := hA a ha hprod ((le_max_left _ _).trans hQ) hx
  have hQB : QB T.card ≤ size a := by
    refine le_trans ((le_abs_self _).trans ?_) ((le_max_right _ _).trans hQ)
    exact Finset.single_le_sum (f := fun m ↦ |QB m|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr hD.card_lt)
  exact ⟨T.card, hD.card_pos, hD.card_lt, hB T.card a lam G T ρ hD rfl ha hQB⟩
end Schmidt
end
-- Polynomial
section
namespace Schmidt
variable {σ R : Type*} [CommSemiring R]
noncomputable def hasseDeriv (i : σ →₀ ℕ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ j ∈ P.support, MvPolynomial.monomial (j - i) ((i.prod fun v k ↦ (j v).choose k) • P.coeff j)
section API
open MvPolynomial
theorem hasseDeriv_eq_sum (i : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv i P = (AddMonoidAlgebra.coeff P).sum fun j a ↦
      monomial (j - i) ((i.prod fun v k ↦ (j v).choose k) • a) := by
  rw [sum_def, hasseDeriv]
theorem hasseDeriv_add (i : σ →₀ ℕ) (P Q : MvPolynomial σ R) :
    hasseDeriv i (P + Q) = hasseDeriv i P + hasseDeriv i Q := by
  simp only [hasseDeriv_eq_sum, AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (by simp) (by simp [smul_add])
theorem hasseDeriv_monomial (i j : σ →₀ ℕ) (a : R) :
    hasseDeriv i (monomial j a) =
      monomial (j - i) ((i.prod fun v k ↦ (j v).choose k) • a) := by
  rw [hasseDeriv_eq_sum]
  exact Finsupp.sum_single_index (by simp)
@[simp]
theorem hasseDeriv_zero_left (P : MvPolynomial σ R) : hasseDeriv 0 P = P := by
  induction P using MvPolynomial.induction_on' with
  | monomial j a => simp [hasseDeriv_monomial]
  | add p q hp hq => rw [hasseDeriv_add, hp, hq]
theorem eval_hasseDeriv_monomial [Fintype σ] (x : σ → R) (i j : σ →₀ ℕ) (a : R) :
    MvPolynomial.eval x (hasseDeriv i (monomial j a)) =
      (∏ v, ((j v).choose (i v) : R) * x v ^ (j v - i v)) * a := by
  rw [hasseDeriv_monomial, eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Finset.prod_mul_distrib]
  simp only [nsmul_eq_mul, Nat.cast_prod, Finsupp.tsub_apply]
  ring
theorem finSuccEquiv_monomial {n : ℕ} (j : Fin (n + 1) →₀ ℕ) (a : R) :
    finSuccEquiv R n (monomial j a) = Polynomial.monomial (j 0) (monomial j.tail a) := by
  rw [finSuccEquiv_apply, coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_succ, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (by simp)]
  simp only [RingHom.coe_comp, Function.comp_apply, Fin.cases_zero, Fin.cases_succ,
    Finsupp.tail_apply, map_mul, map_prod, map_pow]
  ring
theorem eval_hasseDeriv_cons {n : ℕ} (x₀ : R) (x : Fin n → R) (i₀ : ℕ) (i : Fin n →₀ ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) :
    MvPolynomial.eval (Fin.cons x₀ x : Fin (n + 1) → R) (hasseDeriv (i.cons i₀) P) =
      MvPolynomial.eval x (hasseDeriv i
        (Polynomial.eval (C x₀) (Polynomial.hasseDeriv i₀ (finSuccEquiv R n P)))) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [hasseDeriv_add, map_add, hp, hq, Polynomial.eval_add]
  | monomial j a =>
    have key : (((j 0).choose i₀ : MvPolynomial (Fin n) R) * monomial j.tail a) *
        C x₀ ^ (j 0 - i₀) = monomial j.tail (((j 0).choose i₀ : R) * x₀ ^ (j 0 - i₀) * a) := by
      rw [← C_eq_coe_nat, ← C_pow, C_mul_monomial, mul_comm, C_mul_monomial]
      congr 1
      ring
    rw [finSuccEquiv_monomial, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial, key,
      eval_hasseDeriv_monomial, eval_hasseDeriv_monomial, Fin.prod_univ_succ]
    simp only [Finsupp.cons_zero, Finsupp.cons_succ, Fin.cons_zero, Fin.cons_succ,
      Finsupp.tail_apply]
    ring
theorem hasseDeriv_rename {τ : Type*} {f : σ → τ} (hf : Function.Injective f) (i : σ →₀ ℕ)
    (P : MvPolynomial σ R) :
    hasseDeriv (i.mapDomain f) (rename f P) = rename f (hasseDeriv i P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [hasseDeriv_add, map_add, hp, hq]
  | monomial j a =>
    rw [rename_monomial, hasseDeriv_monomial, hasseDeriv_monomial, rename_monomial,
      Finsupp.mapDomain_tsub hf, Finsupp.prod_mapDomain_index_inj hf]
    simp only [Finsupp.mapDomain_apply hf]
theorem hasseDeriv_smul (i : σ →₀ ℕ) (c : R) (P : MvPolynomial σ R) :
    hasseDeriv i (c • P) = c • hasseDeriv i P := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [hasseDeriv_add, smul_add, hp, hq]
  | monomial j a => simp only [smul_monomial, hasseDeriv_monomial, smul_comm c]
noncomputable def hasseDerivₗ (i : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun := hasseDeriv i
  map_add' := hasseDeriv_add i
  map_smul' := hasseDeriv_smul i
@[simp]
theorem hasseDerivₗ_apply (i : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDerivₗ i P = hasseDeriv i P := rfl
theorem coeff_hasseDeriv (i k : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv i P).coeff k = (i.prod fun v m ↦ (k v + m).choose m) • P.coeff (k + i) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [hasseDeriv_add, MvPolynomial.coeff_add, hp, hq, smul_add]
  | monomial j a =>
    rw [hasseDeriv_monomial, coeff_monomial, coeff_monomial]
    by_cases hj : j = k + i
    · subst hj
      simp [Finsupp.prod]
    · simp only [hj, ↓reduceIte, smul_zero]
      split_ifs with h
      · have hij : ¬ i ≤ j := fun hij ↦ hj (by rw [← h, tsub_add_cancel_of_le hij])
        obtain ⟨v, hv⟩ : ∃ v, j v < i v := by
          by_contra! hc
          exact hij hc
        have : (i.prod fun v k ↦ (j v).choose k) = 0 :=
          Finset.prod_eq_zero (i := v) (Finsupp.mem_support_iff.mpr (by omega))
            (Nat.choose_eq_zero_of_lt hv)
        rw [this, zero_smul]
      · rfl
theorem exists_polynomial_hasseDeriv_eval_ne_zero {A : Type*} [CommRing A] [IsDomain A]
    [CharZero A] (f : Polynomial A) (hf : f ≠ 0) (s : ℕ) (hs : f.natDegree ≤ s) (B : ℝ)
    (hB : 0 < B) :
    ∃ (x : ℤ) (i : ℕ), |(x : ℝ)| ≤ B ∧ (i : ℝ) ≤ s / B ∧
      (Polynomial.hasseDeriv i f).eval (x : A) ≠ 0 := by
  classical
  by_contra! h
  set a := ⌊B⌋₊ with ha
  set b := ⌊(s : ℝ) / B⌋₊ + 1 with hb
  have hmult : ∀ x ∈ Finset.Icc (-(a : ℤ)) a, b ≤ f.rootMultiplicity (x : A) := by
    intro x hx
    rw [Polynomial.le_rootMultiplicity_iff hf, Polynomial.X_sub_C_pow_dvd_iff,
      ← Polynomial.taylor_apply, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.taylor_coeff]
    apply h
    · rw [Finset.mem_Icc] at hx
      have hxa : |(x : ℝ)| ≤ a := by
        rw [abs_le]
        exact_mod_cast hx
      exact hxa.trans (Nat.floor_le hB.le)
    · have hd' : d ≤ ⌊(s : ℝ) / B⌋₊ := Nat.lt_succ_iff.mp hd
      exact (Nat.le_floor_iff (by positivity)).mp hd'
  let T : Finset A := (Finset.Icc (-(a : ℤ)) a).map ⟨Int.cast, Int.cast_injective⟩
  have hle : b • T.val ≤ f.roots := by
    rw [Multiset.le_iff_count]
    intro y
    rw [Multiset.count_nsmul, Polynomial.count_roots]
    by_cases hy : y ∈ T
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      rw [Multiset.count_eq_one_of_mem T.nodup hy, mul_one]
      exact hmult x hx
    · rw [Multiset.count_eq_zero_of_notMem hy]
      simp
  have hcard := (Multiset.card_le_card hle).trans (f.card_roots'.trans hs)
  have h3 : ((a : ℤ) + 1 - (-(a : ℤ))).toNat = 2 * a + 1 := by omega
  rw [Multiset.card_nsmul, Finset.card_val, Finset.card_map, Int.card_Icc, h3] at hcard
  have h1 : B < a + 1 := Nat.lt_floor_add_one B
  have h2 : (s : ℝ) / B < b := by
    rw [hb]
    push_cast
    exact Nat.lt_floor_add_one _
  have h4 : (s : ℝ) < b * (2 * a + 1) := by
    calc (s : ℝ) = (s / B) * B := by field_simp
      _ < b * (2 * a + 1) :=
        mul_lt_mul'' h2 (by linarith [Nat.cast_nonneg (α := ℝ) a]) (by positivity) hB.le
  have h5 : (s : ℝ) < ((b * (2 * a + 1) : ℕ) : ℝ) := by
    push_cast
    exact h4
  exact absurd hcard (not_le.mpr (by exact_mod_cast h5))
theorem exists_hasseDeriv_eval_ne_zero_fin {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (n : ℕ) (P : MvPolynomial (Fin n) R) (hP : P ≠ 0) (s : Fin n → ℕ)
    (hs : ∀ v, P.degreeOf v ≤ s v) (B : Fin n → ℝ) (hB : ∀ v, 0 < B v) :
    ∃ (x : Fin n → ℤ) (i : Fin n →₀ ℕ), (∀ v, |(x v : ℝ)| ≤ B v) ∧
      (∀ v, (i v : ℝ) ≤ s v / B v) ∧
      MvPolynomial.eval (fun v ↦ (x v : R)) (hasseDeriv i P) ≠ 0 := by
  induction n with
  | zero =>
    refine ⟨fun _ ↦ 0, 0, fun v ↦ v.elim0, fun v ↦ v.elim0, ?_⟩
    rw [hasseDeriv_zero_left]
    rw [eq_C_of_isEmpty P] at hP ⊢
    rw [eval_C]
    exact C_ne_zero.mp hP
  | succ n ih =>
    set f := finSuccEquiv R n P with hf
    have hf0 : f ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv R n).injective).mpr hP
    have hdeg : f.natDegree ≤ s 0 := (natDegree_finSuccEquiv P).trans_le (hs 0)
    obtain ⟨x₀, i₀, hx₀, hi₀, hQ⟩ :=
      exists_polynomial_hasseDeriv_eval_ne_zero f hf0 (s 0) hdeg (B 0) (hB 0)
    have hcast : ((x₀ : ℤ) : MvPolynomial (Fin n) R) = C (x₀ : R) :=
      (map_intCast (C : R →+* MvPolynomial (Fin n) R) x₀).symm
    rw [hcast] at hQ
    set Q := Polynomial.eval (C (x₀ : R)) (Polynomial.hasseDeriv i₀ f) with hQdef
    have hQdeg : ∀ v, Q.degreeOf v ≤ s v.succ := by
      intro v
      rw [hQdef, Polynomial.eval_eq_sum_range]
      refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun m _ ↦ ?_)
      rw [Polynomial.hasseDeriv_coeff, ← C_eq_coe_nat, ← C_pow]
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_C, add_zero]
      refine (degreeOf_mul_le _ _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (degreeOf_coeff_finSuccEquiv P v _).trans (hs v.succ)
    obtain ⟨x, i, hx, hi, hne⟩ := ih Q hQ (fun v ↦ s v.succ) hQdeg (fun v ↦ B v.succ)
      (fun v ↦ hB v.succ)
    refine ⟨Fin.cons x₀ x, i.cons i₀, ?_, ?_, ?_⟩
    · intro v
      refine Fin.cases ?_ (fun w ↦ ?_) v
      · simpa using hx₀
      · simpa using hx w
    · intro v
      refine Fin.cases ?_ (fun w ↦ ?_) v
      · simpa using hi₀
      · simpa using hi w
    · have hfun : (fun v ↦ ((Fin.cons x₀ x : Fin (n + 1) → ℤ) v : R)) =
          Fin.cons (x₀ : R) (fun v ↦ (x v : R)) := by
        funext v
        refine Fin.cases ?_ (fun w ↦ ?_) v <;> simp
      rw [hfun, eval_hasseDeriv_cons]
      exact hne
end API
theorem exists_hasseDeriv_eval_ne_zero {σ R : Type*} [Fintype σ] [CommRing R] [IsDomain R]
    [CharZero R] (P : MvPolynomial σ R) (hP : P ≠ 0) (s : σ → ℕ)
    (hs : ∀ v, P.degreeOf v ≤ s v) (B : σ → ℝ) (hB : ∀ v, 0 < B v) :
    ∃ (x : σ → ℤ) (i : σ →₀ ℕ), (∀ v, |(x v : ℝ)| ≤ B v) ∧ (∀ v, (i v : ℝ) ≤ s v / B v) ∧
      MvPolynomial.eval (fun v ↦ (x v : R)) (hasseDeriv i P) ≠ 0 := by
  classical
  let e := Fintype.equivFin σ
  have hP' : MvPolynomial.rename e P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.rename_injective e e.injective)).mpr hP
  have hs' : ∀ w, (MvPolynomial.rename e P).degreeOf w ≤ s (e.symm w) := by
    intro w
    have := MvPolynomial.degreeOf_rename_of_injective (p := P) e.injective (e.symm w)
    rw [e.apply_symm_apply] at this
    rw [this]
    exact hs _
  obtain ⟨x, i, hx, hi, hne⟩ := exists_hasseDeriv_eval_ne_zero_fin _ _ hP'
    (fun w ↦ s (e.symm w)) hs' (fun w ↦ B (e.symm w)) (fun w ↦ hB _)
  refine ⟨fun v ↦ x (e v), i.mapDomain e.symm, fun v ↦ ?_, fun v ↦ ?_, ?_⟩
  · simpa using hx (e v)
  · simpa [Finsupp.mapDomain_equiv_apply] using hi (e v)
  · have hi' : i = (i.mapDomain e.symm).mapDomain e := by
      rw [← Finsupp.mapDomain_comp]
      simp
    rw [hi', hasseDeriv_rename e.injective, MvPolynomial.eval_rename] at hne
    exact hne
end Schmidt
end
-- Index
section
open Matrix
namespace Schmidt
variable {m : ℕ} {ι : Type*} [Fintype ι]
def IsBlockHomogeneous {R : Type*} [CommSemiring R] (P : MvPolynomial (Fin m × ι) R)
    (d : Fin m → ℕ) : Prop :=
  ∀ h, MvPolynomial.IsWeightedHomogeneous (fun p : Fin m × ι ↦ if p.1 = h then 1 else 0) P (d h)
noncomputable def blockWeight (d : Fin m → ℕ) (i : Fin m × ι →₀ ℕ) : ℝ :=
  ∑ h, (∑ k, (i (h, k) : ℝ)) / d h
def height {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ :=
  P.support.sup fun j ↦ (P.coeff j).natAbs
noncomputable def linExpand [DecidableEq ι] (L : Matrix ι ι ℝ)
    (P : MvPolynomial (Fin m × ι) ℤ) : MvPolynomial (Fin m × ι) ℝ :=
  MvPolynomial.aeval
    (fun p : Fin m × ι ↦ ∑ k, MvPolynomial.C (L⁻¹ p.2 k) * MvPolynomial.X (p.1, k)) P
end Schmidt
end
-- LinearForms
section
namespace Schmidt
variable {ι : Type*} [Fintype ι]
lemma exists_le_norm_algHom_linearForm {K : Type*} [Field K] [Algebra ℚ K]
    [FiniteDimensional ℚ K] (a : ι → K) (τ₀ : K →ₐ[ℚ] ℂ) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ x : ι → ℤ, ∑ i, a i * x i ≠ 0 →
      c * ‖x‖ ^ (-(D : ℝ)) ≤ ‖τ₀ (∑ i, a i * x i)‖ := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have : Algebra.IsAlgebraic ℤ K := Algebra.IsAlgebraic.trans ℤ ℚ K
  obtain ⟨q, hq0, hq⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image a)
  replace hq : ∀ i, IsIntegral ℤ (q • a i) := fun i ↦
    hq _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hqpos : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq0)
  set B : ℝ := ∑ σ : K →ₐ[ℚ] ℂ, ∑ i, ‖σ (a i)‖ with hB
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun σ _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  set M : ℝ := |(q : ℝ)| * (B + 1) with hM
  have hMpos : 0 < M := by positivity
  set D : ℕ := (Finset.univ.erase τ₀).card with hD
  refine ⟨(|(q : ℝ)| * M ^ D)⁻¹, by positivity, D, fun x hx ↦ ?_⟩
  set β : K := ∑ i, a i * x i with hβ
  have hqβ (σ : K →ₐ[ℚ] ℂ) : ‖σ (q • β)‖ = |(q : ℝ)| * ‖σ β‖ := by
    rw [zsmul_eq_mul, map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  have hσ (σ : K →ₐ[ℚ] ℂ) : ‖σ (q • β)‖ ≤ M * ‖x‖ := by
    have h1 : ‖σ β‖ ≤ (B + 1) * ‖x‖ := by
      calc ‖σ β‖ = ‖∑ i, σ (a i) * (x i : ℂ)‖ := by simp [hβ, map_sum]
        _ ≤ ∑ i, ‖σ (a i) * (x i : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ i, ‖σ (a i)‖ * ‖x‖ := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_mul]
            gcongr
            rw [Complex.norm_intCast, ← Int.norm_eq_abs]
            exact norm_le_pi_norm x i
        _ = (∑ i, ‖σ (a i)‖) * ‖x‖ := by rw [Finset.sum_mul]
        _ ≤ (B + 1) * ‖x‖ := by
            gcongr
            have := Finset.single_le_sum (f := fun σ : K →ₐ[ℚ] ℂ ↦ ∑ i, ‖σ (a i)‖)
              (fun σ _ ↦ Finset.sum_nonneg fun i _ ↦ norm_nonneg _) (Finset.mem_univ σ)
            linarith
    calc ‖σ (q • β)‖ = |(q : ℝ)| * ‖σ β‖ := hqβ σ
      _ ≤ |(q : ℝ)| * ((B + 1) * ‖x‖) := by gcongr
      _ = M * ‖x‖ := by rw [hM, mul_assoc]
  have hint : IsIntegral ℤ (q • β) := by
    rw [hβ, Finset.smul_sum]
    refine IsIntegral.sum _ fun i _ ↦ ?_
    have : q • (a i * (x i : K)) = x i • (q • a i) := by
      simp only [zsmul_eq_mul]; ring
    rw [this]
    exact (hq i).smul _
  have hne : q • β ≠ 0 := by
    rw [zsmul_eq_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hq0) hx
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hint)
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact hne (Algebra.norm_eq_zero_iff.mp hn.symm)
  have h1 : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ (q • β))‖ := by
    rw [← hn]
    simp only [eq_intCast, map_intCast, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hn0
  rw [Algebra.norm_eq_prod_embeddings, norm_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ₀)] at h1
  have h2 : ∏ σ ∈ Finset.univ.erase τ₀, ‖σ (q • β)‖ ≤ (M * ‖x‖) ^ D := by
    rw [hD, ← Finset.prod_const]
    exact Finset.prod_le_prod (fun σ _ ↦ norm_nonneg _) fun σ _ ↦ hσ σ
  have h4 : 1 ≤ ‖τ₀ β‖ * (|(q : ℝ)| * M ^ D * ‖x‖ ^ D) := by
    calc 1 ≤ ‖τ₀ (q • β)‖ * ∏ σ ∈ Finset.univ.erase τ₀, ‖σ (q • β)‖ := h1
      _ ≤ |(q : ℝ)| * ‖τ₀ β‖ * (M * ‖x‖) ^ D := by rw [hqβ]; gcongr
      _ = ‖τ₀ β‖ * (|(q : ℝ)| * M ^ D * ‖x‖ ^ D) := by rw [mul_pow]; ring
  have hP : 0 < |(q : ℝ)| * M ^ D * ‖x‖ ^ D := by
    by_contra h
    have : ‖τ₀ β‖ * (|(q : ℝ)| * M ^ D * ‖x‖ ^ D) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) (not_lt.mp h)
    linarith
  rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← mul_inv, inv_le_iff_one_le_mul₀ hP]
  exact h4
theorem exists_le_abs_linearForm (α : ι → ℝ) (hα : ∀ i, IsAlgebraic ℚ (α i)) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ x : ι → ℤ, ∑ i, α i * x i ≠ 0 →
      c * ‖x‖ ^ (-(D : ℝ)) ≤ |∑ i, α i * x i| := by
  let K := IntermediateField.adjoin ℚ (Set.range α)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩
    exact (hα i).isIntegral)
  let a : ι → K := fun i ↦ ⟨α i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let τ₀ : K →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp K.val
  obtain ⟨c, hc, D, h⟩ := exists_le_norm_algHom_linearForm a τ₀
  refine ⟨c, hc, D, fun x hx ↦ ?_⟩
  have key : τ₀ (∑ i, a i * x i) = ((∑ i, α i * x i : ℝ) : ℂ) := by
    simp only [map_sum, map_mul, map_intCast, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast]
    exact Finset.sum_congr rfl fun i _ => rfl
  have hne : ∑ i, a i * x i ≠ 0 := by
    intro h0
    rw [h0, map_zero] at key
    exact hx (by exact_mod_cast key.symm)
  have := h x hne
  rwa [key, Complex.norm_real, Real.norm_eq_abs] at this
end Schmidt
end
-- HasseTaylor
section
namespace Schmidt
open MvPolynomial Matrix
section Taylor
variable {σ R : Type*} [CommSemiring R]
theorem coeff_prod_C_add_X_pow [Fintype σ] (y : σ → R) (j κ : σ →₀ ℕ) :
    (∏ p, (C (y p) + X p : MvPolynomial σ R) ^ j p).coeff κ =
      ∏ p, ((j p).choose (κ p) : R) * y p ^ (j p - κ p) := by
  classical
  have h1 : ∀ p, (C (y p) + X p : MvPolynomial σ R) ^ j p =
      ∑ t ∈ Finset.range (j p + 1),
        monomial (Finsupp.single p t) (((j p).choose t : R) * y p ^ (j p - t)) := by
    intro p
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [X_pow_eq_monomial, ← C_pow, ← C_eq_coe_nat, mul_assoc, ← C_mul, mul_comm,
      C_mul_monomial, mul_one, mul_comm]
  simp_rw [h1]
  rw [Finset.prod_univ_sum]
  simp_rw [← monomial_sum_prod]
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  by_cases hκ : ∀ p, κ p ≤ j p
  · rw [Finset.sum_eq_single (⇑κ)]
    · rw [if_pos (Finsupp.univ_sum_single κ)]
    · intro t _ ht
      rw [if_neg]
      intro h
      apply ht
      rw [← h]
      funext p
      simp [Finsupp.single_apply]
    · intro h
      exact absurd (Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (hκ p))) h
  · push Not at hκ
    obtain ⟨p, hp⟩ := hκ
    rw [Finset.prod_eq_zero (Finset.mem_univ p) (by rw [Nat.choose_eq_zero_of_lt hp]; simp)]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [if_neg]
    intro h
    have h2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp ht p)
    have h3 : κ p = t p := by
      rw [← h]
      simp [Finsupp.single_apply]
    omega
theorem coeff_aeval_C_add_X [Fintype σ] (y : σ → R) (κ : σ →₀ ℕ) (F : MvPolynomial σ R) :
    (aeval (fun p ↦ C (y p) + X p) F : MvPolynomial σ R).coeff κ =
      MvPolynomial.eval y (hasseDeriv κ F) := by
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, hasseDeriv_add, MvPolynomial.coeff_add, hp, hq]
  | monomial j a =>
    rw [aeval_monomial, eval_hasseDeriv_monomial, Finsupp.prod_fintype _ _ (by simp),
      algebraMap_eq, coeff_C_mul, coeff_prod_C_add_X_pow, mul_comm]
theorem aeval_algebraMap_add [Fintype σ] {B : Type*} [CommSemiring B] [Algebra R B] (x : σ → R)
    (w : σ → B) (F : MvPolynomial σ R) :
    aeval (fun p ↦ algebraMap R B (x p) + w p) F =
      ∑ j ∈ (aeval (fun p ↦ C (x p) + X p) F : MvPolynomial σ R).support,
        algebraMap R B (MvPolynomial.eval x (hasseDeriv j F)) * j.prod fun p k ↦ w p ^ k := by
  set G : MvPolynomial σ R := aeval (fun p ↦ C (x p) + X p) F with hG
  have h1 : aeval w G = aeval (fun p ↦ algebraMap R B (x p) + w p) F := by
    rw [hG, comp_aeval_apply]
    simp
  rw [← h1]
  conv_lhs => rw [as_sum G]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [aeval_monomial, hG, coeff_aeval_C_add_X]
theorem hasseDeriv_hasseDeriv [Fintype σ] (i j : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv j (hasseDeriv i P) =
      C ((∏ v, (i v + j v).choose (i v) : ℕ) : R) * hasseDeriv (i + j) P := by
  ext k
  rw [coeff_hasseDeriv, coeff_hasseDeriv, coeff_C_mul, coeff_hasseDeriv,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp)]
  have hk : k + j + i = k + (i + j) := by rw [add_assoc, add_comm j i]
  rw [hk, smul_smul, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp only [Finsupp.add_apply]
  have h := Nat.choose_mul (n := k v + (i v + j v)) (k := i v + j v) (s := i v)
    (Nat.le_add_right _ _)
  have h1 : k v + (i v + j v) - i v = k v + j v := by omega
  have h2 : i v + j v - i v = j v := by omega
  rw [h1, h2] at h
  rw [mul_comm ((i v + j v).choose (i v)), h, mul_comm]
  congr 2
  omega
end Taylor
section Block
variable {m : ℕ} {ι : Type*} [Fintype ι]
noncomputable def blockLin {A : Type*} [CommSemiring A] (M : Fin m → Matrix ι ι A)
    (p : Fin m × ι) : MvPolynomial (Fin m × ι) A :=
  ∑ k, C (M p.1 p.2 k) * X (p.1, k)
lemma linExpand_eq_aeval [DecidableEq ι] (L : Matrix ι ι ℝ) (P : MvPolynomial (Fin m × ι) ℤ) :
    linExpand L P = aeval (blockLin fun _ ↦ L⁻¹) P := rfl
lemma weight_block (h : Fin m) (j : Fin m × ι →₀ ℕ) :
    Finsupp.weight (fun p : Fin m × ι ↦ if p.1 = h then 1 else 0) j = ∑ k, j (h, k) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single h (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp
lemma IsBlockHomogeneous.sum_eq {A : Type*} [CommSemiring A] {F : MvPolynomial (Fin m × ι) A}
    {d : Fin m → ℕ} (hF : IsBlockHomogeneous F d) {j : Fin m × ι →₀ ℕ} (hj : F.coeff j ≠ 0)
    (h : Fin m) : ∑ k, j (h, k) = d h := by
  rw [← weight_block]
  exact hF h hj
lemma IsBlockHomogeneous.degreeOf_le {A : Type*} [CommSemiring A]
    {F : MvPolynomial (Fin m × ι) A} {d : Fin m → ℕ} (hF : IsBlockHomogeneous F d) (h : Fin m)
    (k : ι) : F.degreeOf (h, k) ≤ d h := by
  refine degreeOf_le_iff.mpr fun j hj ↦ ?_
  rw [← hF.sum_eq (mem_support_iff.mp hj) h]
  exact Finset.single_le_sum (f := fun k ↦ j (h, k)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
lemma IsBlockHomogeneous.hasseDeriv {A : Type*} [CommSemiring A]
    {P : MvPolynomial (Fin m × ι) A} {d : Fin m → ℕ} (hP : IsBlockHomogeneous P d)
    (i : Fin m × ι →₀ ℕ) :
    IsBlockHomogeneous (hasseDeriv i P) fun h ↦ d h - ∑ k, i (h, k) := by
  intro h k hk
  rw [coeff_hasseDeriv] at hk
  have h0 : P.coeff (k + i) ≠ 0 := fun h0 ↦ hk (by rw [h0, smul_zero])
  have h1 := hP.sum_eq h0 h
  rw [weight_block]
  simp only [Finsupp.add_apply, Finset.sum_add_distrib] at h1
  show _ = d h - ∑ k, i (h, k)
  omega
lemma isWeightedHomogeneous_blockLin {A : Type*} [CommSemiring A] (M : Fin m → Matrix ι ι A)
    (h : Fin m) (p : Fin m × ι) :
    IsWeightedHomogeneous (fun p : Fin m × ι ↦ if p.1 = h then 1 else 0) (blockLin M p)
      (if p.1 = h then 1 else 0) :=
  IsWeightedHomogeneous.sum _ _ _ fun k _ ↦ (isWeightedHomogeneous_X _ _ (p.1, k)).C_mul _
lemma isWeightedHomogeneous_prod_blockLin {A : Type*} [CommSemiring A]
    (M : Fin m → Matrix ι ι A) (h : Fin m) (j : Fin m × ι →₀ ℕ) :
    IsWeightedHomogeneous (fun p : Fin m × ι ↦ if p.1 = h then 1 else 0)
      (j.prod fun p k ↦ blockLin M p ^ k) (∑ k, j (h, k)) := by
  rw [Finsupp.prod_fintype _ _ (by simp), ← weight_block h j, Finsupp.weight_apply,
    Finsupp.sum_fintype _ _ (by simp)]
  exact IsWeightedHomogeneous.prod _ _ _ fun p _ ↦ (isWeightedHomogeneous_blockLin M h p).pow _
lemma IsBlockHomogeneous.aeval_blockLin {A' A : Type*} [CommSemiring A'] [CommSemiring A]
    [Algebra A' A] {R : MvPolynomial (Fin m × ι) A'} {d : Fin m → ℕ}
    (hR : IsBlockHomogeneous R d) (M : Fin m → Matrix ι ι A) :
    IsBlockHomogeneous (aeval (blockLin M) R) d := by
  intro h
  have h1 : aeval (blockLin M) R =
      ∑ j ∈ R.support, aeval (blockLin M) (monomial j (R.coeff j)) := by
    conv_lhs => rw [as_sum R]
    rw [map_sum]
  rw [h1]
  refine IsWeightedHomogeneous.sum _ _ _ fun j hj ↦ ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply, ← hR.sum_eq (mem_support_iff.mp hj) h]
  exact (isWeightedHomogeneous_prod_blockLin M h j).C_mul _
theorem exists_int_point (P : MvPolynomial (Fin m × ι) ℤ) (d : Fin m → ℕ)
    (hd : ∀ h, 0 < d h) (hP : IsBlockHomogeneous P d) (G : Fin m → Matrix ι ι ℤ)
    (i : Fin m × ι →₀ ℕ) (y : Fin m × ι → ℚ)
    (hne : MvPolynomial.eval (fun p ↦ ∑ k, (G p.1 p.2 k : ℚ) * y (p.1, k))
      (map (Int.castRingHom ℚ) (hasseDeriv i P)) ≠ 0) {B : ℝ} (hB : 0 < B) :
    ∃ (z : Fin m × ι → ℤ) (i' : Fin m × ι →₀ ℕ), (∀ p, |(z p : ℝ)| ≤ B) ∧
      blockWeight d i' ≤ blockWeight d i + m * (Fintype.card ι / B) ∧
      MvPolynomial.eval (fun p ↦ ∑ k, G p.1 p.2 k * z (p.1, k)) (hasseDeriv i' P) ≠ 0 := by
  classical
  set R := hasseDeriv i P with hR
  set f : MvPolynomial (Fin m × ι) ℤ := aeval (blockLin G) R with hf
  have hfhom := (hP.hasseDeriv i).aeval_blockLin G
  have hf0 : f ≠ 0 := by
    intro h0
    apply hne
    have h1 : aeval y f = aeval (fun p ↦ ∑ k, (G p.1 p.2 k : ℚ) * y (p.1, k)) R := by
      have h2 : (fun p ↦ aeval y (blockLin G p)) =
          fun p ↦ ∑ k, (G p.1 p.2 k : ℚ) * y (p.1, k) := by
        funext p
        simp [blockLin]
      rw [hf, comp_aeval_apply, h2]
    rw [eval_map, ← algebraMap_int_eq, ← aeval_def, ← h1, h0, map_zero]
  have hdeg : ∀ v : Fin m × ι, f.degreeOf v ≤ d v.1 := fun v ↦
    (hfhom.degreeOf_le v.1 v.2).trans (Nat.sub_le _ _)
  obtain ⟨z, κ, hz, hκ, hzne⟩ := exists_hasseDeriv_eval_ne_zero f hf0 (fun v ↦ d v.1) hdeg
    (fun _ ↦ B) (fun _ ↦ hB)
  set x' : Fin m × ι → ℤ := fun p ↦ ∑ k, G p.1 p.2 k * z (p.1, k) with hx'
  have hT : (aeval (fun p ↦ C (z p) + X p) f : MvPolynomial (Fin m × ι) ℤ) =
      ∑ j ∈ (aeval (fun p ↦ C (x' p) + X p) R : MvPolynomial (Fin m × ι) ℤ).support,
        C (MvPolynomial.eval x' (hasseDeriv j R)) * j.prod fun p k ↦ blockLin G p ^ k := by
    rw [hf, comp_aeval_apply]
    have h2 : (fun p ↦ aeval (fun p ↦ C (z p) + X p) (blockLin G p)) =
        fun p ↦ algebraMap ℤ (MvPolynomial (Fin m × ι) ℤ) (x' p) + blockLin G p := by
      funext p
      simp [blockLin, hx', mul_add, Finset.sum_add_distrib]
    rw [h2, aeval_algebraMap_add]
    rfl
  have hc : (aeval (fun p ↦ C (z p) + X p) f : MvPolynomial (Fin m × ι) ℤ).coeff κ ≠ 0 := by
    rw [coeff_aeval_C_add_X]
    simpa using hzne
  rw [hT, coeff_sum] at hc
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  rw [coeff_C_mul] at hj
  have hj1 : MvPolynomial.eval x' (hasseDeriv j R) ≠ 0 := left_ne_zero_of_mul hj
  have hj2 := right_ne_zero_of_mul hj
  have hblock : ∀ h, ∑ k, κ (h, k) = ∑ k, j (h, k) := fun h ↦ by
    rw [← weight_block h κ]
    exact isWeightedHomogeneous_prod_blockLin G h j hj2
  refine ⟨z, i + j, hz, ?_, ?_⟩
  · have hjle : ∀ h, (∑ k, (j (h, k) : ℝ)) / d h ≤ Fintype.card ι / B := fun h ↦ by
      have hdh : (0 : ℝ) < d h := by exact_mod_cast hd h
      have h3 : (∑ k, (j (h, k) : ℝ)) = ∑ k, (κ (h, k) : ℝ) := by exact_mod_cast (hblock h).symm
      rw [h3, div_le_iff₀ hdh]
      calc ∑ k, (κ (h, k) : ℝ) ≤ ∑ _k : ι, (d h : ℝ) / B :=
            Finset.sum_le_sum fun k _ ↦ hκ (h, k)
        _ = Fintype.card ι / B * d h := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    calc blockWeight d (i + j) = blockWeight d i + ∑ h, (∑ k, (j (h, k) : ℝ)) / d h := by
          simp only [blockWeight, Finsupp.add_apply, Nat.cast_add, Finset.sum_add_distrib,
            add_div]
      _ ≤ blockWeight d i + ∑ _h : Fin m, (Fintype.card ι : ℝ) / B := by
          have := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) ↦ hjle h
          linarith
      _ = blockWeight d i + m * (Fintype.card ι / B) := by simp
  · rw [hR, hasseDeriv_hasseDeriv, map_mul] at hj1
    exact right_ne_zero_of_mul hj1
theorem eval_linExpand [DecidableEq ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    (R : MvPolynomial (Fin m × ι) ℤ) (x : Fin m → ι → ℤ) :
    MvPolynomial.eval (fun p ↦ Schmidt.eval L (x p.1) p.2) (linExpand L R) =
      ((MvPolynomial.eval (fun p ↦ x p.1 p.2) R : ℤ) : ℝ) := by
  have h1 : (fun p : Fin m × ι ↦ ∑ k, L⁻¹ p.2 k * Schmidt.eval L (x p.1) k) =
      algebraMap ℤ ℝ ∘ fun p ↦ x p.1 p.2 := by
    funext p
    have h2 : L⁻¹ *ᵥ (L *ᵥ fun j ↦ (x p.1 j : ℝ)) = fun j ↦ (x p.1 j : ℝ) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hL),
        Matrix.one_mulVec]
    simpa [Schmidt.eval, Matrix.mulVec, dotProduct] using congrFun h2 p.2
  have h3 : (MvPolynomial.eval fun p : Fin m × ι ↦ Schmidt.eval L (x p.1) p.2).comp
      (algebraMap ℤ (MvPolynomial (Fin m × ι) ℝ)) = algebraMap ℤ ℝ := RingHom.ext_int _ _
  rw [linExpand, map_aeval, h3, ← aeval_eq_eval₂Hom]
  have h4 : (fun p : Fin m × ι ↦ MvPolynomial.eval (fun p : Fin m × ι ↦ Schmidt.eval L (x p.1) p.2)
      (∑ k, C (L⁻¹ p.2 k) * X (p.1, k))) =
      fun p ↦ ∑ k, L⁻¹ p.2 k * Schmidt.eval L (x p.1) k := by
    funext p
    simp
  rw [h4, h1, aeval_algebraMap_apply]
  simp [aeval_eq_eval]
theorem abs_eval_le_of_block (F : MvPolynomial (Fin m × ι) ℝ) (d : Fin m → ℕ)
    (hF : ∀ j ∈ F.support, ∀ h, ∑ k, j (h, k) ≤ d h) (U : Fin m × ι → ℝ) {M : ℝ}
    (hM0 : 0 ≤ M)
    (hM : ∀ j ∈ F.support, |F.coeff j * ∏ p, U p ^ j p| ≤ M) :
    |MvPolynomial.eval U F| ≤ 2 ^ (Fintype.card ι * ∑ h, d h) * M := by
  classical
  have hcard : (F.support.card : ℝ) ≤ 2 ^ (Fintype.card ι * ∑ h, d h) := by
    have h1 : F.support.card ≤
        (Fintype.piFinset fun p : Fin m × ι ↦ Finset.range (d p.1 + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun j ↦ ⇑j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
      refine Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
      exact (Finset.single_le_sum (f := fun k ↦ j (p.1, k)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ p.2)).trans (hF j hj p.1)
    have h2 : (Fintype.piFinset fun p : Fin m × ι ↦ Finset.range (d p.1 + 1)).card ≤
        2 ^ (Fintype.card ι * ∑ h, d h) := by
      rw [Fintype.card_piFinset, Fintype.prod_prod_type, Finset.mul_sum,
        ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod' fun h _ ↦ ?_
      simp only [Finset.card_range, Finset.prod_const, Finset.card_univ]
      rw [pow_mul']
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
    exact_mod_cast h1.trans h2
  rw [eval_eq']
  calc |∑ j ∈ F.support, F.coeff j * ∏ p, U p ^ j p|
      ≤ ∑ j ∈ F.support, |F.coeff j * ∏ p, U p ^ j p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ F.support, M := Finset.sum_le_sum hM
    _ = F.support.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (Fintype.card ι * ∑ h, d h) * M := by gcongr
end Block
end Schmidt
end
-- PolynomialTheorem
section
namespace Schmidt
universe u v
open MvPolynomial Matrix Finset NumberField
section L1
variable {σ R : Type*} [CommRing R]
structure IsSubmulAbs (f : R → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ f a
  map_zero : f 0 = 0
  map_one_le : f 1 ≤ 1
  add_le : ∀ a b, f (a + b) ≤ f a + f b
  mul_le : ∀ a b, f (a * b) ≤ f a * f b
noncomputable def l1 (f : R → ℝ) (F : MvPolynomial σ R) : ℝ := ∑ j ∈ F.support, f (F.coeff j)
variable {f : R → ℝ}
lemma IsSubmulAbs.l1_eq_sum_of_subset (hf : IsSubmulAbs f) {F : MvPolynomial σ R}
    {s : Finset (σ →₀ ℕ)} (hs : F.support ⊆ s) : l1 f F = ∑ j ∈ s, f (F.coeff j) :=
  Finset.sum_subset hs fun j _ hj ↦ by rw [notMem_support_iff.mp hj, hf.map_zero]
lemma IsSubmulAbs.l1_nonneg (hf : IsSubmulAbs f) (F : MvPolynomial σ R) : 0 ≤ l1 f F :=
  sum_nonneg fun _ _ ↦ hf.nonneg _
lemma IsSubmulAbs.le_l1 (hf : IsSubmulAbs f) (F : MvPolynomial σ R) (j : σ →₀ ℕ) :
    f (F.coeff j) ≤ l1 f F := by
  by_cases hj : j ∈ F.support
  · exact single_le_sum (f := fun j ↦ f (F.coeff j)) (fun _ _ ↦ hf.nonneg _) hj
  · rw [notMem_support_iff.mp hj, hf.map_zero]
    exact hf.l1_nonneg F
lemma IsSubmulAbs.l1_add_le (hf : IsSubmulAbs f) (F G : MvPolynomial σ R) :
    l1 f (F + G) ≤ l1 f F + l1 f G := by
  classical
  rw [hf.l1_eq_sum_of_subset (support_add (p := F) (q := G)),
    hf.l1_eq_sum_of_subset (subset_union_left (s₂ := G.support)),
    hf.l1_eq_sum_of_subset (subset_union_right (s₁ := F.support)), ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  simp only [MvPolynomial.coeff_add]
  exact hf.add_le _ _
lemma IsSubmulAbs.l1_sum_le (hf : IsSubmulAbs f) {α : Type*} (s : Finset α)
    (F : α → MvPolynomial σ R) : l1 f (∑ a ∈ s, F a) ≤ ∑ a ∈ s, l1 f (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [l1]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (hf.l1_add_le _ _).trans (by linarith)
lemma IsSubmulAbs.l1_monomial (hf : IsSubmulAbs f) (x : σ →₀ ℕ) (a : R) :
    l1 f (monomial x a) = f a := by
  classical
  rw [hf.l1_eq_sum_of_subset support_monomial_subset, sum_singleton, coeff_monomial, if_pos rfl]
lemma IsSubmulAbs.l1_mul_le (hf : IsSubmulAbs f) (F G : MvPolynomial σ R) :
    l1 f (F * G) ≤ l1 f F * l1 f G := by
  classical
  conv_lhs => rw [as_sum F, as_sum G, sum_mul_sum]
  refine (hf.l1_sum_le _ _).trans ?_
  rw [l1, l1, sum_mul_sum]
  refine sum_le_sum fun a _ ↦ (hf.l1_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
  rw [monomial_mul, hf.l1_monomial]
  exact hf.mul_le _ _
lemma IsSubmulAbs.l1_one_le (hf : IsSubmulAbs f) : l1 f (1 : MvPolynomial σ R) ≤ 1 := by
  rw [one_def, hf.l1_monomial]
  exact hf.map_one_le
lemma IsSubmulAbs.l1_prod_le (hf : IsSubmulAbs f) {α : Type*} (s : Finset α)
    (F : α → MvPolynomial σ R) : l1 f (∏ a ∈ s, F a) ≤ ∏ a ∈ s, l1 f (F a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf.l1_one_le
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (hf.l1_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (hf.l1_nonneg _))
lemma IsSubmulAbs.l1_pow_le (hf : IsSubmulAbs f) (F : MvPolynomial σ R) (k : ℕ) :
    l1 f (F ^ k) ≤ l1 f F ^ k := by
  have := hf.l1_prod_le (Finset.range k) fun _ ↦ F
  simpa using this
lemma IsSubmulAbs.l1_blockLin_le {m : ℕ} {ι : Type*} [Fintype ι] (hf : IsSubmulAbs f)
    (M : Matrix ι ι R) (p : Fin m × ι) :
    l1 f (blockLin (fun _ ↦ M) p) ≤ ∑ k, f (M p.2 k) := by
  refine (hf.l1_sum_le _ _).trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_))
  rw [C_mul_X_eq_monomial, hf.l1_monomial]
lemma IsSubmulAbs.l1_aeval_blockLin_le {m : ℕ} {ι : Type*} [Fintype ι] (hf : IsSubmulAbs f)
    (M : Matrix ι ι R) (F : MvPolynomial (Fin m × ι) ℤ) :
    l1 f (aeval (blockLin fun _ ↦ M) F) ≤
      ∑ y ∈ F.support, f (algebraMap ℤ R (F.coeff y)) * ∏ p, (∑ k, f (M p.2 k)) ^ y p := by
  conv_lhs => rw [as_sum F, map_sum]
  refine (hf.l1_sum_le _ _).trans (sum_le_sum fun y _ ↦ ?_)
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), MvPolynomial.algebraMap_apply]
  refine (hf.l1_mul_le _ _).trans ?_
  rw [← monomial_zero', hf.l1_monomial]
  refine mul_le_mul_of_nonneg_left ((hf.l1_prod_le _ _).trans ?_) (hf.nonneg _)
  refine prod_le_prod (fun _ _ ↦ hf.l1_nonneg _) fun p _ ↦ ?_
  exact (hf.l1_pow_le _ _).trans (pow_le_pow_left₀ (hf.l1_nonneg _) (hf.l1_blockLin_le M p) _)
lemma IsSubmulAbs.le_coeff_aeval_monomial {m : ℕ} {ι : Type*} [Fintype ι] (hf : IsSubmulAbs f)
    (M : Matrix ι ι R) (e j : Fin m × ι →₀ ℕ) {B : ℝ} (hB : ∀ k l, f (M k l) ≤ B) :
    f ((aeval (blockLin fun _ ↦ M) (monomial e (1 : ℤ))).coeff j) ≤
      (Fintype.card ι * B) ^ (∑ p, e p) := by
  classical
  refine (hf.le_l1 _ j).trans ((hf.l1_aeval_blockLin_le M _).trans ?_)
  rw [support_monomial, if_neg one_ne_zero, sum_singleton, coeff_monomial, if_pos rfl, map_one,
    ← prod_pow_eq_pow_sum]
  refine (mul_le_of_le_one_left (prod_nonneg fun _ _ ↦ pow_nonneg
    (sum_nonneg fun _ _ ↦ hf.nonneg _) _) hf.map_one_le).trans ?_
  refine prod_le_prod (fun _ _ ↦ pow_nonneg (sum_nonneg fun _ _ ↦ hf.nonneg _) _) fun p _ ↦ ?_
  refine pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ hf.nonneg _) ?_ _
  calc ∑ k, f (M p.2 k) ≤ ∑ _k : ι, B := sum_le_sum fun k _ ↦ hB _ _
    _ = Fintype.card ι * B := by rw [sum_const, card_univ, nsmul_eq_mul]
end L1
section Monomials
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def blockSimplex (d : Fin m → ℕ) : Finset (Fin m → ι → ℕ) :=
  Fintype.piFinset fun h ↦ piAntidiag univ (d h)
noncomputable def toExp (x : Fin m → ι → ℕ) : Fin m × ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun p ↦ x p.1 p.2
omit [DecidableEq ι] in
lemma toExp_apply (x : Fin m → ι → ℕ) (p : Fin m × ι) : toExp x p = x p.1 p.2 := rfl
omit [DecidableEq ι] in
lemma toExp_injective : Function.Injective (toExp (m := m) (ι := ι)) := by
  intro x y h
  funext a b
  exact DFunLike.congr_fun h (a, b)
lemma card_blockSimplex_le (d : Fin m → ℕ) :
    #(blockSimplex (ι := ι) d) ≤ 2 ^ (Fintype.card ι * ∑ h, d h) := by
  rw [blockSimplex, Fintype.card_piFinset, mul_sum, ← prod_pow_eq_pow_sum]
  refine prod_le_prod' fun h _ ↦ ?_
  calc #(piAntidiag univ (d h)) ≤ #(Fintype.piFinset fun _ : ι ↦ range (d h + 1)) := by
        refine card_le_card fun x hx ↦ ?_
        rw [mem_piAntidiag] at hx
        refine Fintype.mem_piFinset.mpr fun k ↦ mem_range.mpr (Nat.lt_succ_of_le ?_)
        rw [← hx.1]
        exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ k)
    _ = (d h + 1) ^ Fintype.card ι := by simp
    _ ≤ 2 ^ (Fintype.card ι * d h) := by
        rw [pow_mul']
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
lemma blockSimplex_nonempty [Nonempty ι] (d : Fin m → ℕ) : (blockSimplex (ι := ι) d).Nonempty := by
  obtain ⟨k₀⟩ := ‹Nonempty ι›
  exact ⟨fun h ↦ Pi.single k₀ (d h), Fintype.mem_piFinset.mpr fun h ↦ mem_piAntidiag.mpr
    ⟨by simp, by simp⟩⟩
lemma IsBlockHomogeneous.exists_toExp {A : Type*} [CommSemiring A]
    {F : MvPolynomial (Fin m × ι) A} {d : Fin m → ℕ} (hF : IsBlockHomogeneous F d)
    {j : Fin m × ι →₀ ℕ} (hj : F.coeff j ≠ 0) :
    ∃ x ∈ blockSimplex (ι := ι) d, toExp x = j := by
  refine ⟨fun h k ↦ j (h, k), Fintype.mem_piFinset.mpr fun h ↦ mem_piAntidiag.mpr
    ⟨hF.sum_eq hj h, by simp⟩, Finsupp.ext fun p ↦ rfl⟩
end Monomials
section ChainRule
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Fintype ι] [DecidableEq ι] in
lemma hasseDeriv_single_one {σ R : Type*} [CommSemiring R] (p : σ) (F : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single p 1) F = pderiv p F := by
  induction F using MvPolynomial.induction_on' with
  | add F G hF hG => rw [hasseDeriv_add, map_add, hF, hG]
  | monomial j a =>
    rw [hasseDeriv_monomial, pderiv_monomial, Finsupp.prod_single_index (by simp),
      Nat.choose_one_right, nsmul_eq_mul, mul_comm]
lemma pderiv_blockLin (M : Matrix ι ι ℝ) (h : Fin m) (k : ι) (q : Fin m × ι) :
    pderiv (h, k) (blockLin (fun _ ↦ M) q) = if q.1 = h then C (M q.2 k) else 0 := by
  simp only [blockLin, map_sum, pderiv_C_mul, pderiv_X]
  by_cases hq : q.1 = h
  · subst hq
    rw [if_pos rfl, sum_eq_single k]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  · rw [if_neg hq]
    refine sum_eq_zero fun b _ ↦ ?_
    simp [hq]
lemma aeval_pderiv {M L : Matrix ι ι ℝ} (hML : M * L = 1) (h : Fin m) (l : ι)
    (F : MvPolynomial (Fin m × ι) ℤ) :
    aeval (blockLin fun _ ↦ M) (pderiv (h, l) F) =
      ∑ k, C (L k l) * pderiv (h, k) (aeval (blockLin fun _ ↦ M) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add F G hF hG => simp only [map_add, hF, hG, mul_add, sum_add_distrib]
  | mul_X F q hF =>
    have hX : aeval (blockLin fun _ ↦ M) (pderiv (h, l) (X q : MvPolynomial (Fin m × ι) ℤ)) =
        ∑ k, C (L k l) * pderiv (h, k) (blockLin (fun _ ↦ M) q) := by
      simp only [pderiv_blockLin]
      rcases q with ⟨q1, q2⟩
      by_cases hq : q1 = h
      · subst hq
        simp only [ite_true]
        have h1 : ∑ k, C (L k l) * C (M q2 k) =
            (C ((M * L) q2 l) : MvPolynomial (Fin m × ι) ℝ) := by
          simp only [Matrix.mul_apply, map_sum, ← C_mul, mul_comm]
        rw [h1, hML]
        by_cases hl : q2 = l
        · subst hl
          simp
        · rw [Matrix.one_apply_ne hl, pderiv_X_of_ne (by simp [hl])]
          simp
      · simp only [hq, ite_false, mul_zero, sum_const_zero]
        rw [pderiv_X_of_ne (by simp [hq])]
        simp
    simp only [pderiv_mul, map_add, map_mul, aeval_X]
    rw [hF, hX, sum_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by ring
omit [DecidableEq ι] in
lemma sum_single_block (h h' : Fin m) (k : ι) :
    ∑ k', (Finsupp.single (h, k) 1 : Fin m × ι →₀ ℕ) (h', k') = if h = h' then 1 else 0 := by
  by_cases hh : h = h'
  · subst hh
    rw [if_pos rfl, sum_eq_single k (fun b _ hb ↦ by simp [hb.symm])
      (by simp)]
    simp
  · rw [if_neg hh]
    exact sum_eq_zero fun b _ ↦ by simp [hh]
theorem exists_coeff_ne_zero_of_hasseDeriv {M L : Matrix ι ι ℝ} (hML : M * L = 1)
    (P : MvPolynomial (Fin m × ι) ℤ) (i j : Fin m × ι →₀ ℕ)
    (hj : (aeval (blockLin fun _ ↦ M) (hasseDeriv i P)).coeff j ≠ 0) :
    ∃ j', (aeval (blockLin fun _ ↦ M) P).coeff j' ≠ 0 ∧ j ≤ j' ∧
      ∀ h, ∑ k, j' (h, k) = ∑ k, j (h, k) + ∑ k, i (h, k) := by
  classical
  suffices H : ∀ N, ∀ i : Fin m × ι →₀ ℕ, ∑ p, i p = N → ∀ j,
      (aeval (blockLin fun _ ↦ M) (hasseDeriv i P)).coeff j ≠ 0 →
      ∃ j', (aeval (blockLin fun _ ↦ M) P).coeff j' ≠ 0 ∧ j ≤ j' ∧
        ∀ h, ∑ k, j' (h, k) = ∑ k, j (h, k) + ∑ k, i (h, k) from H _ i rfl j hj
  intro N
  induction N with
  | zero =>
    intro i hi j hj
    have hi0 : i = 0 := by
      ext p
      exact (sum_eq_zero_iff.mp hi) p (mem_univ p)
    subst hi0
    rw [hasseDeriv_zero_left] at hj
    exact ⟨j, hj, le_rfl, fun h ↦ by simp⟩
  | succ N ih =>
    intro i hi j hj
    obtain ⟨p, hp⟩ : ∃ p, i p ≠ 0 := by
      by_contra! h
      simp [h] at hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + Finsupp.single p 1 :=
      ⟨i - Finsupp.single p 1, (tsub_add_cancel_of_le
        (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hp))).symm⟩
    have hs1 : ∑ q, (Finsupp.single p 1 : Fin m × ι →₀ ℕ) q = 1 := by
      simp [Finsupp.single_apply]
    have hsum' : ∑ q, i' q = N := by
      simp only [Finsupp.add_apply, sum_add_distrib, hs1] at hi
      omega
    have hc := hasseDeriv_hasseDeriv i' (Finsupp.single p 1) P
    have hc0 : ((∏ v, (i' v + (Finsupp.single p 1 : Fin m × ι →₀ ℕ) v).choose (i' v) : ℕ) : ℝ)
        ≠ 0 := Nat.cast_ne_zero.mpr
      (prod_ne_zero_iff.mpr fun v _ ↦ (Nat.choose_pos (Nat.le_add_right _ _)).ne')
    rcases p with ⟨h, l⟩
    have h1 : (aeval (blockLin fun _ ↦ M) (pderiv (h, l) (hasseDeriv i' P))).coeff j ≠ 0 := by
      rw [← hasseDeriv_single_one, hc, map_mul, aeval_C, MvPolynomial.algebraMap_apply,
        coeff_C_mul]
      refine mul_ne_zero ?_ hj
      simpa using hc0
    rw [aeval_pderiv hML, coeff_sum] at h1
    obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero h1
    rw [coeff_C_mul, coeff_pderiv] at hk
    obtain ⟨j', hj'0, hjj', hj'sum⟩ := ih i' hsum' _ (left_ne_zero_of_mul (right_ne_zero_of_mul hk))
    refine ⟨j', hj'0, le_self_add.trans hjj', fun h' ↦ ?_⟩
    rw [hj'sum h']
    simp only [Finsupp.add_apply, sum_add_distrib, sum_single_block]
    ring
end ChainRule
section Counting
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem card_filter_far_mul_sq_le [Nonempty ι] (d : Fin m → ℕ) (hd : ∀ h, 0 < d h) (k : ι)
    (t : ℝ) (ht : 0 ≤ t) :
    (#((blockSimplex d).filter fun x ↦
        t < |∑ h, (x h k : ℝ) / d h - m / Fintype.card ι|) : ℝ) * t ^ 2 ≤
      m * #(blockSimplex (ι := ι) d) := by
  classical
  set n := Fintype.card ι with hn
  set T := blockSimplex (ι := ι) d with hT
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  set f : Fin m → (ι → ℕ) → ℝ := fun h y ↦ (y k : ℝ) / d h - 1 / n with hf
  have hw : ∀ x : Fin m → ι → ℕ, ∑ h, (x h k : ℝ) / d h - m / n = ∑ h, f h (x h) := by
    intro x
    show _ = ∑ h, ((x h k : ℝ) / d h - 1 / n)
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsymm : ∀ (D : ℕ) (k' : ι), ∑ y ∈ piAntidiag (univ : Finset ι) D, (y k : ℝ) =
      ∑ y ∈ piAntidiag (univ : Finset ι) D, (y k' : ℝ) := by
    intro D k'
    refine sum_nbij' (fun y ↦ y ∘ Equiv.swap k k') (fun y ↦ y ∘ Equiv.swap k k') ?_ ?_ ?_ ?_ ?_
    · intro y hy
      simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hy ⊢
      rw [← hy]
      exact Equiv.sum_comp _ _
    · intro y hy
      simp only [mem_piAntidiag, mem_univ, implies_true, and_true] at hy ⊢
      rw [← hy]
      exact Equiv.sum_comp _ _
    · intro y _
      funext l
      simp
    · intro y _
      funext l
      simp
    · intro y _
      simp
  have hsum : ∀ D : ℕ, (n : ℝ) * ∑ y ∈ piAntidiag (univ : Finset ι) D, (y k : ℝ) =
      #(piAntidiag (univ : Finset ι) D) * D := by
    intro D
    calc (n : ℝ) * ∑ y ∈ piAntidiag (univ : Finset ι) D, (y k : ℝ)
        = ∑ k' : ι, ∑ y ∈ piAntidiag (univ : Finset ι) D, (y k' : ℝ) := by
          rw [← sum_congr rfl fun k' _ ↦ hsymm D k', sum_const, card_univ, nsmul_eq_mul]
      _ = ∑ y ∈ piAntidiag (univ : Finset ι) D, ∑ k' : ι, (y k' : ℝ) := sum_comm
      _ = ∑ _y ∈ piAntidiag (univ : Finset ι) D, (D : ℝ) := by
          refine sum_congr rfl fun y hy ↦ ?_
          rw [← (mem_piAntidiag.mp hy).1]
          push_cast
          rfl
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hmean : ∀ h, ∑ y ∈ piAntidiag (univ : Finset ι) (d h), f h y = 0 := by
    intro h
    have h1 := hsum (d h)
    have hd0 : (0 : ℝ) < d h := by exact_mod_cast hd h
    simp only [hf]
    rw [sum_sub_distrib, ← sum_div, sum_const, nsmul_eq_mul]
    field_simp
    linarith
  have hle1 : ∀ h, ∀ y ∈ piAntidiag (univ : Finset ι) (d h), f h y * f h y ≤ 1 := by
    intro h y hy
    have hd0 : (0 : ℝ) < d h := by exact_mod_cast hd h
    have hyk : (y k : ℝ) ≤ d h := by
      rw [← (mem_piAntidiag.mp hy).1]
      exact_mod_cast single_le_sum (f := y) (fun _ _ ↦ Nat.zero_le _) (mem_univ k)
    have a0 : 0 ≤ (y k : ℝ) / d h := by positivity
    have a1 : (y k : ℝ) / d h ≤ 1 := (div_le_one hd0).mpr hyk
    have b0 : 0 ≤ 1 / (n : ℝ) := by positivity
    have b1 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn0]
      exact_mod_cast Fintype.card_pos
    have hu : f h y ≤ 1 := by simp only [hf]; linarith
    have hl : -1 ≤ f h y := by simp only [hf]; linarith
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (by linarith : (0 : ℝ) ≤ f h y + 1)]
  have hcross : ∀ h h', h ≠ h' → ∑ x ∈ T, f h (x h) * f h' (x h') = 0 := by
    intro h h' hne
    have h1 : ∑ x ∈ T, ∏ i, (if i = h then f h (x i) else if i = h' then f h' (x i) else 1) =
        ∏ i, ∑ y ∈ piAntidiag (univ : Finset ι) (d i),
          (if i = h then f h y else if i = h' then f h' y else 1) :=
      (prod_univ_sum (fun i ↦ piAntidiag (univ : Finset ι) (d i))
        fun i y ↦ if i = h then f h y else if i = h' then f h' y else 1).symm
    rw [prod_eq_zero (mem_univ h) (by simp [hmean h])] at h1
    rw [← h1]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [Fintype.prod_eq_mul h h' hne (fun i hi ↦ by simp [hi.1, hi.2])]
    simp [hne.symm]
  have hdiag : ∀ h, ∑ x ∈ T, f h (x h) * f h (x h) ≤ #T := by
    intro h
    have h1 : ∑ x ∈ T, ∏ i, (if i = h then f h (x i) * f h (x i) else 1) =
        ∏ i, ∑ y ∈ piAntidiag (univ : Finset ι) (d i), (if i = h then f h y * f h y else 1) :=
      (prod_univ_sum (fun i ↦ piAntidiag (univ : Finset ι) (d i))
        fun i y ↦ if i = h then f h y * f h y else 1).symm
    have e1 : ∑ x ∈ T, f h (x h) * f h (x h) =
        ∑ x ∈ T, ∏ i, (if i = h then f h (x i) * f h (x i) else 1) :=
      sum_congr rfl fun x _ ↦ by simp
    rw [e1, h1, hT, blockSimplex, Fintype.card_piFinset, Nat.cast_prod]
    refine prod_le_prod (fun i _ ↦ ?_) fun i _ ↦ ?_
    · by_cases hi : i = h
      · subst hi
        simp only [ite_true]
        exact sum_nonneg fun _ _ ↦ mul_self_nonneg _
      · simp only [hi, ite_false]
        exact sum_nonneg fun _ _ ↦ zero_le_one
    · by_cases hi : i = h
      · subst hi
        simp only [ite_true]
        calc ∑ y ∈ piAntidiag (univ : Finset ι) (d i), f i y * f i y
            ≤ ∑ _y ∈ piAntidiag (univ : Finset ι) (d i), (1 : ℝ) :=
              sum_le_sum fun y hy ↦ hle1 i y hy
          _ = _ := by simp
      · simp [hi]
  have hvar : ∑ x ∈ T, (∑ h, f h (x h)) ^ 2 ≤ m * #T := by
    calc ∑ x ∈ T, (∑ h, f h (x h)) ^ 2 = ∑ h, ∑ h', ∑ x ∈ T, f h (x h) * f h' (x h') := by
          simp_rw [sq, sum_mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun h _ ↦ sum_comm
      _ = ∑ h, ∑ x ∈ T, f h (x h) * f h (x h) :=
          sum_congr rfl fun h _ ↦ sum_eq_single h (fun h' _ hne ↦ hcross h h' hne.symm) (by simp)
      _ ≤ ∑ _h : Fin m, (#T : ℝ) := sum_le_sum fun h _ ↦ hdiag h
      _ = m * #T := by simp
  calc (#(T.filter fun x ↦ t < |∑ h, (x h k : ℝ) / d h - m / n|) : ℝ) * t ^ 2
      = ∑ _x ∈ T.filter (fun x ↦ t < |∑ h, (x h k : ℝ) / d h - m / n|), t ^ 2 := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ T.filter (fun x ↦ t < |∑ h, (x h k : ℝ) / d h - m / n|), (∑ h, f h (x h)) ^ 2 := by
        refine sum_le_sum fun x hx ↦ ?_
        have h1 := (mem_filter.mp hx).2
        rw [hw] at h1
        calc t ^ 2 ≤ |∑ h, f h (x h)| ^ 2 := pow_le_pow_left₀ ht h1.le 2
          _ = _ := sq_abs _
    _ ≤ ∑ x ∈ T, (∑ h, f h (x h)) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ sq_nonneg _
    _ ≤ m * #T := hvar
end Counting
section Siegel
theorem exists_int_solution_of_house_le (K : Type*) [Field K] [NumberField K] :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (a : α → β → 𝓞 K)
      (A : ℝ), (∀ r s, house (a r s : K) ≤ A) →
      2 * (Fintype.card α * Module.finrank ℚ K) ≤ Fintype.card β → 0 < Fintype.card β →
      ∃ t : β → ℤ, t ≠ 0 ∧ (∀ r, ∑ s, t s • a r s = 0) ∧
        ∀ s, |(t s : ℝ)| ≤ Fintype.card β * max 1 (c * A) := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (x : 𝓞 K) (i : K →+* ℂ),
      |(((RingOfIntegers.basis K).repr x (NumberField.equivReindex K i) : ℤ) : ℝ)| ≤
        c * house (x : K) := by
    obtain ⟨c, key⟩ : ∃ c : ℝ, ∀ (x : 𝓞 K) (i : K →+* ℂ),
        ‖(((integralBasis K).reindex (equivReindex K).symm).repr x i : ℂ)‖ ≤
          c * house (algebraMap (𝓞 K) K x) := ⟨_, house.basis_repr_norm_le_const_mul_house K⟩
    refine ⟨c, fun x i ↦ ?_⟩
    have remark := key x i
    simp only [Module.Basis.repr_reindex, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm,
      integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
      Complex.norm_intCast] at remark
    exact_mod_cast remark
  refine ⟨max c 0, le_max_right _ _, fun α β _ _ a A hA hcard hβ ↦ ?_⟩
  have hNpos : (1 : ℝ) ≤ Fintype.card β := by exact_mod_cast hβ
  by_cases hα : Fintype.card α = 0
  · have := Fintype.card_eq_zero_iff.mp hα
    obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp hβ
    refine ⟨fun _ ↦ 1, fun h ↦ by simpa using congrFun h s₀, fun r ↦ isEmptyElim r, fun s ↦ ?_⟩
    simp only [Int.cast_one, abs_one]
    exact one_le_mul_of_one_le_of_one_le hNpos (le_max_left _ _)
  obtain ⟨r₀⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hα)
  obtain ⟨s₀⟩ := Fintype.card_pos_iff.mp hβ
  have hA0 : 0 ≤ A := (house_nonneg _).trans (hA r₀ s₀)
  let A' : Matrix (α × (K →+* ℂ)) β ℤ := fun rs s ↦
    (RingOfIntegers.basis K).repr (a rs.1 s) (NumberField.equivReindex K rs.2)
  have hcardα : Fintype.card (α × (K →+* ℂ)) = Fintype.card α * Module.finrank ℚ K := by
    rw [Fintype.card_prod, Embeddings.card]
  have hr : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hpos : 0 < Fintype.card (α × (K →+* ℂ)) := by
    rw [hcardα]
    exact Nat.mul_pos (Nat.pos_of_ne_zero hα) hr
  have hlt : Fintype.card (α × (K →+* ℂ)) < Fintype.card β := by
    rw [hcardα]
    omega
  let : SeminormedAddCommGroup (Matrix (α × (K →+* ℂ)) β ℤ) := Matrix.seminormedAddCommGroup
  obtain ⟨t, ht0, htA, htb⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A' hlt hpos
  refine ⟨t, ht0, fun r ↦ ?_, fun s ↦ ?_⟩
  · refine (RingOfIntegers.basis K).ext_elem fun i ↦ ?_
    obtain ⟨σ, rfl⟩ := (NumberField.equivReindex K).surjective i
    have h1 := congrFun htA (r, σ)
    simp only [mulVec, dotProduct, Pi.zero_apply, A'] at h1
    simp only [map_sum, map_zsmul, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [Finset.sum_apply', ← h1]
    exact sum_congr rfl fun s _ ↦ by rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
  · have hA' : ‖A'‖ ≤ max c 0 * A := by
      refine (Matrix.norm_le_iff (by positivity)).mpr fun rs s ↦ ?_
      rw [Int.norm_eq_abs]
      calc _ ≤ c * house (a rs.1 s : K) := hc _ _
        _ ≤ max c 0 * house (a rs.1 s : K) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _)
        _ ≤ max c 0 * A := mul_le_mul_of_nonneg_left (hA _ _) (le_max_right _ _)
    set N := Fintype.card β with hN
    set Mr := Fintype.card (α × (K →+* ℂ)) with hMr
    have hX : 1 ≤ (N : ℝ) * max 1 ‖A'‖ := one_le_mul_of_one_le_of_one_le hNpos (le_max_left _ _)
    have he : (Mr : ℝ) / (N - Mr) ≤ 1 := by
      have h2 : (2 : ℝ) * Mr ≤ N := by
        have h4 : 2 * Mr ≤ N := by
          rw [hcardα]
          exact hcard
        exact_mod_cast h4
      have h3 : (0 : ℝ) < N - Mr := by
        have : (Mr : ℝ) < N := by exact_mod_cast hlt
        linarith
      rw [div_le_one h3]
      linarith
    have h1 : |(t s : ℝ)| ≤ ‖t‖ := by
      rw [← Int.norm_eq_abs]
      exact norm_le_pi_norm t s
    calc |(t s : ℝ)| ≤ ‖t‖ := h1
      _ ≤ ((N : ℝ) * max 1 ‖A'‖) ^ ((Mr : ℝ) / (N - Mr)) := htb
      _ ≤ ((N : ℝ) * max 1 ‖A'‖) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX he
      _ = (N : ℝ) * max 1 ‖A'‖ := Real.rpow_one _
      _ ≤ N * max 1 (max c 0 * A) := by gcongr
theorem exists_numberField {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (hM : ∀ k l, IsAlgebraic ℚ (M k l)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (ψ : 𝓞 K →+* ℝ) (q : ℕ)
      (β : Matrix ι ι (𝓞 K)), 0 < q ∧ ∀ k l, ψ (β k l) = q * M k l := by
  classical
  set E := IntermediateField.adjoin ℚ (Set.range fun p : ι × ι ↦ M p.1 p.2) with hE
  have hfd : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨p, rfl⟩; exact (hM p.1 p.2).isIntegral)
  have hNF : NumberField E := ⟨⟩
  let γ : ι → ι → E := fun k l ↦
    ⟨M k l, IntermediateField.subset_adjoin _ _ ⟨(k, l), rfl⟩⟩
  have halgZ : Algebra.IsAlgebraic ℤ E :=
    ⟨fun x ↦ (IsFractionRing.isAlgebraic_iff ℤ ℚ E).mpr
      ((NumberField.isAlgebraic (K := E)).isAlgebraic x)⟩
  obtain ⟨y, hy0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    (univ.image fun p : ι × ι ↦ γ p.1 p.2)
  set q := y.natAbs with hq
  have hint : ∀ k l, IsIntegral ℤ ((q : ℤ) • γ k l) := by
    intro k l
    have h1 := hy (γ k l) (mem_image.mpr ⟨(k, l), mem_univ _, rfl⟩)
    rcases Int.natAbs_eq y with h | h
    · rw [← hq] at h
      rw [h] at h1
      exact h1
    · rw [← hq] at h
      rw [h, neg_smul] at h1
      simpa using h1.neg
  let β : Matrix ι ι (𝓞 E) := fun k l ↦ ⟨(q : ℤ) • γ k l, hint k l⟩
  let ψ : 𝓞 E →+* ℝ := (E.val : E →+* ℝ).comp (algebraMap (𝓞 E) E)
  refine ⟨E, inferInstance, hNF, ψ, q, β, Int.natAbs_pos.mpr hy0, fun k l ↦ ?_⟩
  simp [ψ, β, γ, zsmul_eq_mul]; rfl
theorem isAlgebraic_inv_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) (k l : ι) : IsAlgebraic ℚ (L⁻¹ k l) := by
  set S := algebraicClosure ℚ ℝ with hS
  have hdet : ∀ A : Matrix ι ι ℝ, (∀ i j, A i j ∈ S) → A.det ∈ S := fun A hA ↦ by
    rw [Matrix.det_apply']
    exact sum_mem fun σ _ ↦ mul_mem (intCast_mem _ _) (prod_mem fun i _ ↦ hA _ _)
  have hL : ∀ i j, L i j ∈ S := fun i j ↦ mem_algebraicClosure_iff.mpr (halg i j)
  rw [← mem_algebraicClosure_iff, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul]
  refine mul_mem ?_ ?_
  · rw [Ring.inverse_eq_inv']
    exact inv_mem (hdet L hL)
  · rw [Matrix.adjugate_apply]
    refine hdet _ fun i j ↦ ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact one_mem _
      · exact zero_mem _
    · exact hL _ _
end Siegel
section Bounds
variable {m : ℕ} {ι : Type*} [Fintype ι]
theorem abs_coeff_aeval_hasseDeriv_le [Nonempty ι] (M : Matrix ι ι ℝ)
    {P : MvPolynomial (Fin m × ι) ℤ}
    {d : Fin m → ℕ} (hP : IsBlockHomogeneous P d) (i j : Fin m × ι →₀ ℕ) :
    |(aeval (blockLin fun _ ↦ M) (hasseDeriv i P)).coeff j| ≤
      (2 ^ (Fintype.card ι + 1) * (Fintype.card ι * (1 + ∑ k, ∑ l, |M k l|))) ^ (∑ h, d h) *
        height P := by
  classical
  set n := Fintype.card ι with hn
  set D := ∑ h, d h with hD
  set μ : ℝ := 1 + ∑ k, ∑ l, |M k l| with hμ
  set F := hasseDeriv i P with hF
  have hFhom := hP.hasseDeriv i
  have habs : IsSubmulAbs (fun x : ℝ ↦ |x|) :=
    ⟨abs_nonneg, abs_zero, abs_one.le, abs_add_le, fun a b ↦ (abs_mul a b).le⟩
  have hμ1 : 1 ≤ μ :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hnμ : 1 ≤ (n : ℝ) * μ := one_le_mul_of_one_le_of_one_le hn1 hμ1
  have hM : ∀ k l, |M k l| ≤ μ := fun k l ↦ by
    have h1 : |M k l| ≤ ∑ l', |M k l'| :=
      single_le_sum (f := fun l' ↦ |M k l'|) (fun _ _ ↦ abs_nonneg _) (mem_univ l)
    have h2 : ∑ l', |M k l'| ≤ ∑ k', ∑ l', |M k' l'| :=
      single_le_sum (f := fun k' ↦ ∑ l', |M k' l'|)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ k)
    linarith
  have hsupp : ∀ y ∈ F.support, ∀ h, ∑ k, y (h, k) ≤ d h := fun y hy h ↦ by
    rw [hFhom.sum_eq (mem_support_iff.mp hy) h]
    exact Nat.sub_le _ _
  have hcard : (#F.support : ℝ) ≤ 2 ^ (n * D) := by
    have h1 : #F.support ≤ #(Fintype.piFinset fun p : Fin m × ι ↦ range (d p.1 + 1)) := by
      refine card_le_card_of_injOn (fun j ↦ ⇑j) (fun j hj ↦ ?_)
        (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
      refine Fintype.mem_piFinset.mpr fun p ↦ mem_range.mpr (Nat.lt_succ_of_le ?_)
      exact (single_le_sum (f := fun k ↦ j (p.1, k)) (fun _ _ ↦ Nat.zero_le _)
        (mem_univ p.2)).trans (hsupp j hj p.1)
    have h2 : #(Fintype.piFinset fun p : Fin m × ι ↦ range (d p.1 + 1)) ≤ 2 ^ (n * D) := by
      rw [Fintype.card_piFinset, Fintype.prod_prod_type, hD, mul_sum, ← prod_pow_eq_pow_sum]
      refine prod_le_prod' fun h _ ↦ ?_
      simp only [card_range, prod_const, card_univ]
      rw [pow_mul']
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
    exact_mod_cast h1.trans h2
  have hterm : ∀ y ∈ F.support, |((F.coeff y : ℤ) : ℝ)| * ∏ p, (∑ k, |M p.2 k|) ^ y p ≤
      2 ^ D * height P * (n * μ) ^ D := by
    intro y hy
    have hdegy : ∑ p, y p ≤ D := by
      rw [Fintype.sum_prod_type]
      exact sum_le_sum fun h _ ↦ hsupp y hy h
    have hprod : ∏ p, (∑ k, |M p.2 k|) ^ y p ≤ ((n : ℝ) * μ) ^ D := by
      calc ∏ p, (∑ k, |M p.2 k|) ^ y p ≤ ∏ p, ((n : ℝ) * μ) ^ y p := by
            refine prod_le_prod (fun _ _ ↦ by positivity) fun p _ ↦
              pow_le_pow_left₀ (by positivity) ?_ _
            calc ∑ k, |M p.2 k| ≤ ∑ _k : ι, μ := sum_le_sum fun k _ ↦ hM _ _
              _ = n * μ := by rw [sum_const, card_univ, nsmul_eq_mul]
        _ = ((n : ℝ) * μ) ^ (∑ p, y p) := prod_pow_eq_pow_sum _ _ _
        _ ≤ ((n : ℝ) * μ) ^ D := pow_le_pow_right₀ hnμ hdegy
    have hFy : F.coeff y ≠ 0 := mem_support_iff.mp hy
    have hcoeff := coeff_hasseDeriv i y P
    rw [← hF] at hcoeff
    have hPc : P.coeff (y + i) ≠ 0 := fun h0 ↦ hFy (by rw [hcoeff, h0, smul_zero])
    have hdeg : ∑ p, (y + i) p = D := by
      rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun h _ ↦ hP.sum_eq hPc h
    have hch : (i.prod fun v m ↦ (y v + m).choose m) ≤ 2 ^ D := by
      rw [Finsupp.prod_fintype _ _ (by simp), ← hdeg, ← prod_pow_eq_pow_sum]
      exact prod_le_prod' fun v _ ↦ (Nat.choose_le_two_pow _ _).trans (by simp)
    have hht : (P.coeff (y + i)).natAbs ≤ height P :=
      Finset.le_sup (f := fun j ↦ (P.coeff j).natAbs) (mem_support_iff.mpr hPc)
    have hPabs : |((P.coeff (y + i) : ℤ) : ℝ)| ≤ height P := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hht
    have hFabs : |((F.coeff y : ℤ) : ℝ)| ≤ 2 ^ D * height P := by
      rw [hcoeff, nsmul_eq_mul, Int.cast_mul, abs_mul, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul (by exact_mod_cast hch) hPabs (abs_nonneg _) (by positivity)
    exact mul_le_mul hFabs hprod (prod_nonneg fun _ _ ↦ by positivity) (by positivity)
  calc |(aeval (blockLin fun _ ↦ M) F).coeff j|
      ≤ l1 (fun x : ℝ ↦ |x|) (aeval (blockLin fun _ ↦ M) F) := habs.le_l1 _ _
    _ ≤ ∑ y ∈ F.support, |algebraMap ℤ ℝ (F.coeff y)| * ∏ p, (∑ k, |M p.2 k|) ^ y p :=
        habs.l1_aeval_blockLin_le M F
    _ ≤ ∑ _y ∈ F.support, 2 ^ D * height P * ((n : ℝ) * μ) ^ D :=
        sum_le_sum fun y hy ↦ by simpa only [algebraMap_int_eq, eq_intCast] using hterm y hy
    _ = #F.support * (2 ^ D * height P * ((n : ℝ) * μ) ^ D) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ (n * D) * (2 ^ D * height P * ((n : ℝ) * μ) ^ D) := by gcongr
    _ = (2 ^ (n + 1) * (n * μ)) ^ D * height P := by
        simp only [mul_pow, ← pow_mul]
        ring
end Bounds
section Construction
variable {m : ℕ} {ι : Type u} [Fintype ι] [DecidableEq ι]
lemma sum_toExp {d : Fin m → ℕ} {x : Fin m → ι → ℕ} (hx : x ∈ blockSimplex d) :
    ∑ p, toExp x p = ∑ h, d h := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun h _ ↦ ?_
  exact (mem_piAntidiag.mp (Fintype.mem_piFinset.mp hx h)).1
omit [DecidableEq ι] in
lemma coeff_aeval_monomial_map {R : Type*} [CommRing R] (ψ : R →+* ℝ) {q : ℕ}
    {β : Matrix ι ι R} {M : Matrix ι ι ℝ} (hβ : ∀ k l, ψ (β k l) = q * M k l)
    (e j : Fin m × ι →₀ ℕ) :
    ψ ((aeval (blockLin fun _ ↦ β) (monomial e (1 : ℤ))).coeff j) =
      (q : ℝ) ^ (∑ p, e p) * (aeval (blockLin fun _ ↦ M) (monomial e (1 : ℤ))).coeff j := by
  have hmap : ∀ p, MvPolynomial.map ψ (blockLin (fun _ : Fin m ↦ β) p) =
      C (q : ℝ) * blockLin (fun _ ↦ M) p := by
    intro p
    simp only [blockLin, map_sum, map_mul, map_C, map_X, mul_sum, hβ, ← mul_assoc]
  have hR : aeval (blockLin fun _ : Fin m ↦ M) (monomial e (1 : ℤ)) =
      ∏ p, blockLin (fun _ ↦ M) p ^ e p := by
    rw [aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp)]
  rw [← coeff_map, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (by simp), map_prod,
    hR]
  simp_rw [map_pow, hmap, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, ← C_pow, coeff_C_mul]
omit [Fintype ι] [DecidableEq ι] in
lemma aeval_monomial_int {R : Type*} [CommRing R] (g : Fin m × ι → MvPolynomial (Fin m × ι) R)
    (e : Fin m × ι →₀ ℕ) (c : ℤ) :
    (aeval g (monomial e c)).coeff = fun j ↦ (c : R) * (aeval g (monomial e (1 : ℤ))).coeff j := by
  funext j
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, MvPolynomial.algebraMap_apply,
    coeff_C_mul, algebraMap_int_eq, eq_intCast]
lemma coeff_sum_monomial_toExp {R : Type*} [CommSemiring R] (T : Finset (Fin m → ι → ℕ))
    (t : T → R) (x : T) : (∑ y : T, monomial (toExp y.1) (t y)).coeff (toExp x.1) = t x := by
  classical
  rw [coeff_sum]
  simp_rw [coeff_monomial]
  rw [sum_eq_single x (fun y _ hy ↦ if_neg fun h ↦ hy (Subtype.ext (toExp_injective h)))
    (by simp), if_pos rfl]
lemma height_sum_monomial_toExp_le (T : Finset (Fin m → ι → ℕ)) (t : T → ℤ) {b : ℝ}
    (hb0 : 0 ≤ b) (hb : ∀ x, |(t x : ℝ)| ≤ b) :
    (height (∑ y : T, monomial (toExp y.1) (t y)) : ℝ) ≤ b := by
  classical
  set P := ∑ y : T, monomial (toExp y.1) (t y) with hP
  have hcoeff : ∀ j, P.coeff j ≠ 0 → ∃ x : T, P.coeff j = t x := by
    intro j hj
    rw [hP, coeff_sum] at hj
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero hj
    rw [coeff_monomial] at hx
    split_ifs at hx with h
    · exact ⟨x, h ▸ coeff_sum_monomial_toExp T t x⟩
    · exact absurd rfl hx
  have h1 : height P ≤ ⌊b⌋₊ := Finset.sup_le fun j hj ↦ by
    obtain ⟨x, hx⟩ := hcoeff j (mem_support_iff.mp hj)
    rw [hx]
    refine Nat.le_floor ?_
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    exact hb x
  exact (Nat.cast_le.mpr h1).trans (Nat.floor_le hb0)
lemma isBlockHomogeneous_sum_monomial_toExp {R : Type*} [CommSemiring R] (d : Fin m → ℕ)
    (T : Finset (Fin m → ι → ℕ)) (hT : T ⊆ blockSimplex d) (t : T → R) :
    IsBlockHomogeneous (∑ y : T, monomial (toExp y.1) (t y)) d := by
  intro h
  refine IsWeightedHomogeneous.sum _ _ _ fun y _ ↦ isWeightedHomogeneous_monomial _ _ _ ?_
  rw [weight_block]
  exact (mem_piAntidiag.mp (Fintype.mem_piFinset.mp (hT y.2) h)).1
lemma isSubmulAbs_house (K : Type*) [Field K] [NumberField K] :
    IsSubmulAbs (fun a : 𝓞 K ↦ house (a : K)) where
  nonneg _ := house_nonneg _
  map_zero := by simp [house]
  map_one_le := by
    simpa using (house_intCast (K := K) 1).le
  add_le a b := by
    push_cast
    exact house_add_le _ _
  mul_le a b := by
    push_cast
    exact house_mul_le _ _
lemma two_mul_card_bad_le [Nonempty ι] (d : Fin m → ℕ) (hd : ∀ h, 0 < d h) {σ : ℝ}
    (hσ : 0 < σ) (r : ℕ) (hm : 2 * r * Fintype.card ι / σ ^ 2 < m) :
    2 * (#((blockSimplex (ι := ι) d).filter fun x ↦
        ∃ k, m * σ < |∑ h, (x h k : ℝ) / d h - m / Fintype.card ι|) * r) ≤
      #(blockSimplex (ι := ι) d) := by
  classical
  set T := blockSimplex (ι := ι) d with hT
  set n := Fintype.card ι with hn
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hm' : 2 * r * n < m * σ ^ 2 := by rwa [div_lt_iff₀ hσ2] at hm
  have hm0 : (0 : ℝ) < m := lt_of_le_of_lt (by positivity) hm
  set F : ι → Finset (Fin m → ι → ℕ) := fun k ↦
    T.filter fun x ↦ (m : ℝ) * σ < |∑ h, (x h k : ℝ) / d h - m / n| with hF
  set B := T.filter fun x ↦ ∃ k, (m : ℝ) * σ < |∑ h, (x h k : ℝ) / d h - m / n| with hB
  have hsub : B ⊆ univ.biUnion F := by
    intro x hx
    simp only [hB, mem_filter] at hx
    obtain ⟨hxT, k, hk⟩ := hx
    exact mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨hxT, hk⟩⟩
  have h1 : #B ≤ ∑ k, #(F k) := (card_le_card hsub).trans card_biUnion_le
  have h2 : (#B : ℝ) * (m * σ) ^ 2 ≤ n * (m * #T) := by
    calc (#B : ℝ) * (m * σ) ^ 2 ≤ (∑ k, (#(F k) : ℝ)) * (m * σ) ^ 2 := by
          gcongr
          exact_mod_cast h1
      _ = ∑ k, (#(F k) : ℝ) * (m * σ) ^ 2 := sum_mul _ _ _
      _ ≤ ∑ _k : ι, (m * #T : ℝ) :=
          sum_le_sum fun k _ ↦ card_filter_far_mul_sq_le d hd k _ (by positivity)
      _ = n * (m * #T) := by simp [hn]
  have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  have h4 : (#B : ℝ) * (m * σ ^ 2) ≤ n * #T := by
    have h3 : (#B : ℝ) * (m * σ ^ 2) * m ≤ n * #T * m := by
      calc (#B : ℝ) * ((m : ℝ) * σ ^ 2) * (m : ℝ) = (#B : ℝ) * ((m : ℝ) * σ) ^ 2 := by ring
        _ ≤ (n : ℝ) * ((m : ℝ) * (#T : ℝ)) := h2
        _ = (n : ℝ) * (#T : ℝ) * (m : ℝ) := by ring
    exact le_of_mul_le_mul_right h3 hm0
  have h5 : (#B : ℝ) * (2 * r * n) ≤ #B * (m * σ ^ 2) := mul_le_mul_of_nonneg_left hm'.le hB0
  have h6 : (2 * (#B * r) : ℝ) * n ≤ #T * n := by nlinarith
  exact_mod_cast le_of_mul_le_mul_right h6 hn0
theorem exists_aux_poly [Nonempty ι] (M : Matrix ι ι ℝ) (hM : ∀ k l, IsAlgebraic ℚ (M k l))
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₄ : ℝ, ∀ m : ℕ, C₄ < m → ∃ C : ℝ, 1 ≤ C ∧ ∀ d : Fin m → ℕ, (∀ h, 0 < d h) →
      ∃ P : MvPolynomial (Fin m × ι) ℤ, P ≠ 0 ∧ IsBlockHomogeneous P d ∧
        (height P : ℝ) ≤ C ^ (∑ h, d h) ∧
        ∀ j, (aeval (blockLin fun _ ↦ M) P).coeff j ≠ 0 →
          ∀ k, |∑ h, (j (h, k) : ℝ) / d h - m / Fintype.card ι| ≤ m * σ := by
  obtain ⟨K, _, _, ψ, q, β, hq, hβ⟩ := exists_numberField M hM
  obtain ⟨c, hc0, hc⟩ := exists_int_solution_of_house_le.{u, u} K
  set n := Fintype.card ι with hn
  set r := Module.finrank ℚ K with hr
  refine ⟨2 * r * n / σ ^ 2, fun m hm ↦ ?_⟩
  set H : ℝ := 1 + ∑ k, ∑ l, house (β k l : K) with hH
  have hH0 : 0 ≤ ∑ k, ∑ l, house (β k l : K) :=
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ house_nonneg _
  have hH1 : 1 ≤ H := le_add_of_nonneg_right hH0
  have hβH : ∀ k l, house (β k l : K) ≤ H := fun k l ↦ by
    have h1 : house (β k l : K) ≤ ∑ l', house (β k l' : K) :=
      single_le_sum (f := fun l' ↦ house (β k l' : K)) (fun _ _ ↦ house_nonneg _) (mem_univ l)
    have h2 : ∑ l', house (β k l' : K) ≤ ∑ k', ∑ l', house (β k' l' : K) :=
      single_le_sum (f := fun k' ↦ ∑ l', house (β k' l' : K))
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ house_nonneg _) (mem_univ k)
    linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hm0 : 0 < m := by
    have h1 : (0 : ℝ) ≤ 2 * r * n / σ ^ 2 := by positivity
    exact_mod_cast h1.trans_lt hm
  set C : ℝ := 2 ^ n * max 1 c * (n * H) with hC
  have hnH : 1 ≤ (n : ℝ) * H := one_le_mul_of_one_le_of_one_le hn1 hH1
  have hC1 : 1 ≤ C := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) (le_max_left _ _)) hnH
  refine ⟨C, hC1, fun d hd ↦ ?_⟩
  set T := blockSimplex (ι := ι) d with hT
  set B := T.filter fun x ↦ ∃ k, (m : ℝ) * σ < |∑ h, (x h k : ℝ) / d h - m / n| with hB
  set D := ∑ h, d h with hD
  have hD1 : 1 ≤ D := (hd ⟨0, hm0⟩).trans_le
    (single_le_sum (f := d) (fun _ _ ↦ Nat.zero_le _) (mem_univ _))
  let a : B → T → 𝓞 K := fun y x ↦
    (aeval (blockLin fun _ ↦ β) (monomial (toExp x.1) (1 : ℤ))).coeff (toExp y.1)
  have ha : ∀ y x, house (a y x : K) ≤ (n * H) ^ D := by
    intro y x
    have := (isSubmulAbs_house K).le_coeff_aeval_monomial β (toExp x.1) (toExp y.1) hβH
    rwa [sum_toExp x.2] at this
  have hcard : 2 * (Fintype.card B * r) ≤ Fintype.card T := by
    simpa only [Fintype.card_coe] using two_mul_card_bad_le d hd hσ r hm
  have hT0 : 0 < Fintype.card T := by
    simpa only [Fintype.card_coe] using (blockSimplex_nonempty d).card_pos
  obtain ⟨t, ht0, hta, htb⟩ := hc B T a _ ha hcard hT0
  set P : MvPolynomial (Fin m × ι) ℤ := ∑ x : T, monomial (toExp x.1) (t x) with hP
  have hPhom : IsBlockHomogeneous P d :=
    isBlockHomogeneous_sum_monomial_toExp d T subset_rfl t
  refine ⟨P, ?_, hPhom, ?_, ?_⟩
  · intro h0
    apply ht0
    funext x
    have := coeff_sum_monomial_toExp T t x
    rw [← hP, h0, MvPolynomial.coeff_zero] at this
    exact this.symm
  · refine height_sum_monomial_toExp_le T t (pow_nonneg (by linarith) _) fun x ↦ (htb x).trans ?_
    have h1 : (Fintype.card T : ℝ) ≤ 2 ^ (n * D) := by
      rw [Fintype.card_coe]
      exact_mod_cast card_blockSimplex_le d
    have h2 : max 1 (c * (n * H) ^ D) ≤ max 1 c * (n * H) ^ D := by
      have h3 : 1 ≤ (n * H) ^ D := one_le_pow₀ hnH
      refine max_le ?_ ?_
      · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) h3
      · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h4 : max 1 c ≤ max 1 c ^ D := le_self_pow₀ (le_max_left _ _) (by omega)
    calc (Fintype.card T : ℝ) * max 1 (c * (n * H) ^ D)
        ≤ 2 ^ (n * D) * (max 1 c ^ D * (n * H) ^ D) := by
          gcongr
          exact h2.trans (mul_le_mul_of_nonneg_right h4 (by positivity))
      _ = C ^ D := by rw [hC]; simp only [mul_pow, pow_mul]; ring
  · intro j hj k
    have hQ := hPhom.aeval_blockLin (fun _ : Fin m ↦ M)
    obtain ⟨y, hyT, rfl⟩ := hQ.exists_toExp hj
    have hyB : y ∉ B := by
      intro hyB
      apply hj
      have h2 := congrArg ψ (hta ⟨y, hyB⟩)
      rw [map_zero, map_sum] at h2
      have h3 : (aeval (blockLin fun _ ↦ M) P).coeff (toExp y) = ∑ x : T, (t x : ℝ) *
          (aeval (blockLin fun _ ↦ M) (monomial (toExp x.1) (1 : ℤ))).coeff (toExp y) := by
        rw [hP, map_sum, coeff_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        exact congrFun (aeval_monomial_int (blockLin fun _ ↦ M) (toExp x.1) (t x)) (toExp y)
      have h4 : ∀ x : T, ψ (t x • a ⟨y, hyB⟩ x) = (q : ℝ) ^ D * ((t x : ℝ) *
          (aeval (blockLin fun _ ↦ M) (monomial (toExp x.1) (1 : ℤ))).coeff (toExp y)) := by
        intro x
        rw [zsmul_eq_mul, map_mul, map_intCast, coeff_aeval_monomial_map ψ hβ, sum_toExp x.2]
        ring
      simp_rw [h4, ← mul_sum, ← h3] at h2
      exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ (by exact_mod_cast hq.ne'))
    have h5 : ¬ ∃ k, (m : ℝ) * σ < |∑ h, (y h k : ℝ) / d h - m / n| :=
      fun h ↦ hyB (mem_filter.mpr ⟨hyT, h⟩)
    push Not at h5
    simpa only [toExp_apply] using h5 k
end Construction
variable {m : ℕ} {ι : Type*} [Fintype ι]
theorem polynomial_theorem [DecidableEq ι] [Nonempty ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C₄ : ℝ, ∀ m : ℕ, C₄ < m → ∃ C₅ : ℝ, 1 ≤ C₅ ∧ ∀ d : Fin m → ℕ, (∀ h, 0 < d h) →
      ∃ P : MvPolynomial (Fin m × ι) ℤ, P ≠ 0 ∧ IsBlockHomogeneous P d ∧
        (height P : ℝ) ≤ C₅ ^ (∑ h, d h) ∧
        ∀ i : Fin m × ι →₀ ℕ,
          (∀ j, |(linExpand L (hasseDeriv i P)).coeff j| ≤ C₅ ^ (∑ h, d h)) ∧
          (blockWeight d i < 2 * m * σ → ∀ j, (linExpand L (hasseDeriv i P)).coeff j ≠ 0 →
            ∀ k, |∑ h, (j (h, k) : ℝ) / d h - m / Fintype.card ι| ≤
              3 * Fintype.card ι * m * σ) := by
  obtain ⟨C₄, hC₄⟩ := exists_aux_poly L⁻¹ (isAlgebraic_inv_apply L halg) hσ
  refine ⟨C₄, fun m hm ↦ ?_⟩
  obtain ⟨C, hC1, hC⟩ := hC₄ m hm
  set n := Fintype.card ι with hn
  set μ : ℝ := 2 ^ (n + 1) * (n * (1 + ∑ k, ∑ l, |L⁻¹ k l|)) with hμ
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Fintype.card_pos
  have hμ1 : 1 ≤ μ := by
    have h1 : (1 : ℝ) ≤ 1 + ∑ k, ∑ l, |L⁻¹ k l| :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h2 : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le h2 (one_le_mul_of_one_le_of_one_le hn1 h1)
  refine ⟨μ * C, one_le_mul_of_one_le_of_one_le hμ1 hC1, fun d hd ↦ ?_⟩
  obtain ⟨P, hP0, hPhom, hPh, hPsupp⟩ := hC d hd
  have hσm : 0 ≤ (m : ℝ) * σ := by positivity
  refine ⟨P, hP0, hPhom, ?_, fun i ↦ ⟨fun j ↦ ?_, fun hi j hj k ↦ ?_⟩⟩
  · calc (height P : ℝ) ≤ C ^ (∑ h, d h) := hPh
      _ ≤ (μ * C) ^ (∑ h, d h) := by
          gcongr
          exact le_mul_of_one_le_left (by linarith) hμ1
  · rw [linExpand_eq_aeval]
    calc |(aeval (blockLin fun _ ↦ L⁻¹) (hasseDeriv i P)).coeff j|
        ≤ μ ^ (∑ h, d h) * height P := abs_coeff_aeval_hasseDeriv_le L⁻¹ hPhom i j
      _ ≤ μ ^ (∑ h, d h) * C ^ (∑ h, d h) := by gcongr
      _ = (μ * C) ^ (∑ h, d h) := (mul_pow _ _ _).symm
  · rw [linExpand_eq_aeval] at hj
    have hML : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hL)
    obtain ⟨j', hj'0, hjj', hsum⟩ := exists_coeff_ne_zero_of_hasseDeriv hML P i j hj
    have h1 := hPsupp j' hj'0 k
    have hdiff : ∑ h, (j' (h, k) : ℝ) / d h - ∑ h, (j (h, k) : ℝ) / d h ∈
        Set.Icc 0 (blockWeight d i) := by
      rw [← Finset.sum_sub_distrib, blockWeight]
      constructor
      · refine Finset.sum_nonneg fun h _ ↦ ?_
        rw [← sub_div]
        have : (j (h, k) : ℝ) ≤ j' (h, k) := by exact_mod_cast hjj' (h, k)
        exact div_nonneg (by linarith) (Nat.cast_nonneg _)
      · refine Finset.sum_le_sum fun h _ ↦ ?_
        rw [← sub_div]
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have h2 : ∀ k', (j (h, k') : ℝ) ≤ j' (h, k') := fun k' ↦ by exact_mod_cast hjj' (h, k')
        have h3 : (∑ k', (j' (h, k') : ℝ)) = ∑ k', (j (h, k') : ℝ) + ∑ k', (i (h, k') : ℝ) := by
          exact_mod_cast hsum h
        have h4 : (j' (h, k) : ℝ) - j (h, k) ≤ ∑ k', ((j' (h, k') : ℝ) - j (h, k')) :=
          Finset.single_le_sum (f := fun k' ↦ (j' (h, k') : ℝ) - j (h, k'))
            (fun k' _ ↦ by linarith [h2 k']) (Finset.mem_univ k)
        rw [Finset.sum_sub_distrib, h3] at h4
        linarith
    obtain ⟨hd1, hd2⟩ := hdiff
    have hn' : (m : ℝ) * σ ≤ n * m * σ := by
      rw [mul_assoc]
      exact le_mul_of_one_le_left hσm hn1
    rw [abs_le] at h1 ⊢
    constructor <;> nlinarith
end Schmidt
end
-- GeneralizedWronskian
section
namespace Schmidt
open MvPolynomial
section GeneralizedWronskian
variable {τ : Type*}
lemma exists_kronecker_weights [Fintype τ] (N : ℕ) :
    ∃ w : τ → ℕ, ∀ α β : τ →₀ ℕ, (∀ t, α t < N) → (∀ t, β t < N) →
      ∑ t, w t * α t = ∑ t, w t * β t → α = β := by
  classical
  let e := Fintype.equivFin τ
  refine ⟨fun t ↦ N ^ (e t : ℕ), fun α β hα hβ h ↦ ?_⟩
  have key : ∀ (γ : τ →₀ ℕ) (hγ : ∀ t, γ t < N), ∑ t, N ^ (e t : ℕ) * γ t =
      (finFunctionFinEquiv (fun m ↦ (⟨γ (e.symm m), hγ _⟩ : Fin N)) : ℕ) := by
    intro γ hγ
    rw [finFunctionFinEquiv_apply]
    exact Fintype.sum_equiv e _ _ fun t ↦ by simp [mul_comm]
  have h1 := finFunctionFinEquiv.injective (Fin.ext ((key α hα).symm.trans (h.trans (key β hβ))))
  ext t
  have h2 := congrArg Fin.val (congrFun h1 (e t))
  simpa using h2
noncomputable def eulerOp [Fintype τ] (w : τ → ℕ) :
    Derivation ℚ (MvPolynomial τ ℚ) (MvPolynomial τ ℚ) :=
  ∑ t, (C (w t : ℚ) * X t) • pderiv t
lemma eulerOp_apply [Fintype τ] (w : τ → ℕ) (p : MvPolynomial τ ℚ) :
    eulerOp w p = ∑ t, C (w t : ℚ) * X t * pderiv t p := by
  let E : Derivation ℚ (MvPolynomial τ ℚ) (MvPolynomial τ ℚ) →+ MvPolynomial τ ℚ :=
    { toFun := fun D => D p, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change E (∑ t, (C (w t : ℚ) * X t) • pderiv t) = _
  rw [map_sum]
  rfl
lemma eulerOp_monomial [Fintype τ] (w : τ → ℕ) (α : τ →₀ ℕ) (c : ℚ) :
    eulerOp w (monomial α c) = ((∑ t, w t * α t : ℕ) : ℚ) • monomial α c := by
  rw [eulerOp_apply, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_assoc, X_mul_pderiv_monomial, smul_eq_C_mul, nsmul_eq_mul, ← C_eq_coe_nat,
    ← mul_assoc, ← C_mul, Nat.cast_mul]
noncomputable def kron (w : τ → ℕ) : MvPolynomial τ ℚ →ₐ[ℚ] Polynomial ℚ :=
  aeval fun t ↦ Polynomial.X ^ w t
noncomputable def polyEuler : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ :=
  (LinearMap.mulLeft ℚ Polynomial.X).comp Polynomial.derivative
lemma polyEuler_monomial (n : ℕ) (c : ℚ) :
    polyEuler (Polynomial.monomial n c) = (n : ℚ) • Polynomial.monomial n c := by
  rw [polyEuler, LinearMap.comp_apply, Polynomial.derivative_monomial, LinearMap.mulLeft_apply,
    Polynomial.X_mul_monomial, Polynomial.smul_monomial, smul_eq_mul, mul_comm]
  rcases n with _ | n
  · simp
  · rfl
lemma kron_monomial [Fintype τ] (w : τ → ℕ) (α : τ →₀ ℕ) (c : ℚ) :
    kron w (monomial α c) = Polynomial.monomial (∑ t, w t * α t) c := by
  rw [kron, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Polynomial.C_mul_X_pow_eq_monomial]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum]
  rfl
lemma kron_eulerOp [Fintype τ] (w : τ → ℕ) (p : MvPolynomial τ ℚ) :
    kron w (eulerOp w p) = polyEuler (kron w p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [eulerOp_monomial, map_smul, kron_monomial, polyEuler_monomial]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
lemma eq_zero_of_kron_eq_zero [Fintype τ] {w : τ → ℕ} {N : ℕ}
    (hw : ∀ α β : τ →₀ ℕ, (∀ t, α t < N) → (∀ t, β t < N) →
      ∑ t, w t * α t = ∑ t, w t * β t → α = β)
    (p : MvPolynomial τ ℚ) (hp : ∀ α ∈ p.support, ∀ t, α t < N) (h0 : kron w p = 0) :
    p = 0 := by
  classical
  by_contra hne
  obtain ⟨α₀, hα₀⟩ := ne_zero_iff.mp hne
  have hmem : α₀ ∈ p.support := mem_support_iff.mpr hα₀
  have := congrArg (fun q : Polynomial ℚ ↦ q.coeff (∑ t, w t * α₀ t)) h0
  simp only [Polynomial.coeff_zero] at this
  rw [p.as_sum, map_sum (kron w), Polynomial.finsetSum_coeff, Finset.sum_eq_single α₀] at this
  · rw [kron_monomial, Polynomial.coeff_monomial_same] at this
    exact hα₀ this
  · intro β hβ hne'
    rw [kron_monomial, Polynomial.coeff_monomial, if_neg]
    refine fun heq ↦ hne' (hw β α₀ (hp β hβ) (hp α₀ hmem) ?_)
    exact heq
  · intro h
    exact absurd hmem h
lemma coeff_polyEuler (q : Polynomial ℚ) (m : ℕ) : (polyEuler q).coeff m = m * q.coeff m := by
  rcases m with _ | m
  · simp [polyEuler]
  · rw [polyEuler, LinearMap.comp_apply, LinearMap.mulLeft_apply, Polynomial.coeff_X_mul,
      Polynomial.coeff_derivative]
    push_cast
    ring
lemma coeff_polyEuler_iterate (q : Polynomial ℚ) (i m : ℕ) :
    ((⇑polyEuler)^[i] q).coeff m = (m : ℚ) ^ i * q.coeff m := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', coeff_polyEuler, ih]
    ring
lemma natDegree_polyEuler_iterate_le (q : Polynomial ℚ) (i : ℕ) :
    ((⇑polyEuler)^[i] q).natDegree ≤ q.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_polyEuler_iterate, Polynomial.coeff_eq_zero_of_natDegree_lt hm, mul_zero]
lemma coeff_prod_of_natDegree_le' {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (d : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]
    exact (Polynomial.natDegree_prod_le _ _).trans
      (Finset.sum_le_sum fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
lemma det_polyEuler_ne_zero_of_injective {k : ℕ} (p : Fin k → Polynomial ℚ) (hp : ∀ j, p j ≠ 0)
    (hd : Function.Injective fun j ↦ (p j).natDegree) :
    (Matrix.of fun i j : Fin k ↦ (⇑polyEuler)^[i] (p j)).det ≠ 0 := by
  classical
  have hcoeff : (Matrix.of fun i j : Fin k ↦ (⇑polyEuler)^[i] (p j)).det.coeff
      (∑ j, (p j).natDegree) = (∏ j, (p j).leadingCoeff) *
        (Matrix.vandermonde fun j ↦ ((p j).natDegree : ℚ)).transpose.det := by
    rw [Matrix.det_apply, Matrix.det_apply, Polynomial.finsetSum_coeff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, Units.smul_def, Polynomial.coeff_smul, mul_smul_comm]
    congr 1
    simp only [Matrix.of_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
    rw [coeff_prod_of_natDegree_le' _ _ _ (fun i _ ↦ natDegree_polyEuler_iterate_le _ _),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [coeff_polyEuler_iterate, Polynomial.leadingCoeff, mul_comm]
  intro h
  rw [h, Polynomial.coeff_zero] at hcoeff
  have h1 : (∏ j, (p j).leadingCoeff) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Polynomial.leadingCoeff_ne_zero.mpr (hp j)
  have h2 : (Matrix.vandermonde fun j ↦ ((p j).natDegree : ℚ)).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact Nat.cast_injective.comp hd
  exact mul_ne_zero h1 h2 hcoeff.symm
lemma exists_distinct_natDegree {k : ℕ} (ψ : Fin k → Polynomial ℚ) (hψ : LinearIndependent ℚ ψ) :
    ∃ p : Fin k → Polynomial ℚ, (∀ j, p j ≠ 0) ∧ Function.Injective (fun j ↦ (p j).natDegree) ∧
      ∀ j, p j ∈ Submodule.span ℚ (Set.range ψ) := by
  classical
  set W := Submodule.span ℚ (Set.range ψ) with hW
  have hdeg : ∀ p ∈ W, p.natDegree ≤ ∑ j, (ψ j).natDegree := by
    intro p hp
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hp
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    exact (Polynomial.natDegree_smul_le _ _).trans
      (Finset.single_le_sum (f := fun j ↦ (ψ j).natDegree) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j))
  set T := (Finset.range (∑ j, (ψ j).natDegree + 1)).filter
    (fun d ↦ ∃ p ∈ W, p ≠ 0 ∧ p.natDegree = d) with hT
  let f : W →ₗ[ℚ] (T → ℚ) := LinearMap.pi fun d ↦ (Polynomial.lcoeff ℚ (d : ℕ)).comp W.subtype
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    by_contra hp0
    have hp0' : (p : Polynomial ℚ) ≠ 0 := fun h ↦ hp0 (Subtype.ext h)
    have hmem : (p : Polynomial ℚ).natDegree ∈ T := by
      rw [hT, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le (hdeg p p.2), p, p.2, hp0', rfl⟩
    have := congrFun (LinearMap.mem_ker.mp hp) ⟨_, hmem⟩
    simp only [f, LinearMap.pi_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      Polynomial.lcoeff_apply, Pi.zero_apply] at this
    exact hp0' (Polynomial.leadingCoeff_eq_zero.mp this)
  have hcard : k ≤ Fintype.card T := by
    have := LinearMap.finrank_le_finrank_of_injective hf
    rwa [finrank_span_eq_card hψ, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at this
  have hT' : ∀ j : Fin k, ∃ p ∈ W, p ≠ 0 ∧
      p.natDegree = ((Fintype.equivFin T).symm (Fin.castLE hcard j) : ℕ) := by
    intro j
    have := ((Fintype.equivFin T).symm (Fin.castLE hcard j)).2
    exact (Finset.mem_filter.mp this).2
  choose p hpW hp0 hpd using hT'
  refine ⟨p, hp0, fun i j hij ↦ ?_, hpW⟩
  simp only [hpd] at hij
  exact Fin.castLE_injective hcard ((Fintype.equivFin T).symm.injective (Subtype.ext hij))
lemma det_polyEuler_ne_zero {k : ℕ} (ψ : Fin k → Polynomial ℚ) (hψ : LinearIndependent ℚ ψ) :
    (Matrix.of fun i j : Fin k ↦ (⇑polyEuler)^[i] (ψ j)).det ≠ 0 := by
  obtain ⟨p, hp0, hpd, hpspan⟩ := exists_distinct_natDegree ψ hψ
  choose A hA using fun j ↦ (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hpspan j)
  have hM : (Matrix.of fun i j : Fin k ↦ (⇑polyEuler)^[i] (p j)) =
      (Matrix.of fun i j : Fin k ↦ (⇑polyEuler)^[i] (ψ j)) *
        Matrix.of fun l j ↦ Polynomial.C (A j l) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.of_apply, Matrix.mul_apply]
    rw [← hA j, ← Module.End.pow_apply polyEuler, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, Module.End.pow_apply, Polynomial.smul_eq_C_mul, mul_comm]
  intro h
  apply det_polyEuler_ne_zero_of_injective p hp0 hpd
  rw [hM, Matrix.det_mul, h, zero_mul]
lemma det_eq_zero_of_mem_span {A : Type*} [CommRing A] {k : ℕ} (s : Fin k → Set (Fin k → A))
    (h : ∀ v : Fin k → Fin k → A, (∀ i, v i ∈ s i) → (Matrix.of v).det = 0)
    (M : Matrix (Fin k) (Fin k) A) (hM : ∀ i, M i ∈ Submodule.span A (s i)) : M.det = 0 := by
  classical
  suffices H : ∀ T : Finset (Fin k), ∀ v : Fin k → Fin k → A,
      (∀ i ∈ T, v i ∈ Submodule.span A (s i)) → (∀ i ∉ T, v i ∈ s i) →
      Matrix.detRowAlternating v = 0 from
    H Finset.univ M (fun i _ ↦ hM i) (fun i hi ↦ absurd (Finset.mem_univ i) hi)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun v _ hv ↦ h v fun i ↦ hv i (Finset.notMem_empty i)
  | insert a T ha ih =>
    intro v hT hv
    have key : ∀ x ∈ Submodule.span A (s a),
        Matrix.detRowAlternating (Function.update v a x) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        refine ih _ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
        · rw [Function.update_of_ne (by rintro rfl; exact ha hi)]
          exact hT i (Finset.mem_insert_of_mem hi)
        · by_cases hia : i = a
          · subst hia
            rwa [Function.update_self]
          · rw [Function.update_of_ne hia]
            exact hv i (by simp [hia, hi])
      | zero => exact AlternatingMap.map_update_zero _ _ _
      | add x y _ _ hx hy => rw [AlternatingMap.map_update_add, hx, hy, add_zero]
      | smul c x _ hx => rw [AlternatingMap.map_update_smul, hx, smul_zero]
    have := key (v a) (hT a (Finset.mem_insert_self a T))
    rwa [Function.update_eq_self] at this
lemma pderiv_hasseDeriv [Fintype τ] (t : τ) (β : τ →₀ ℕ) (P : MvPolynomial τ ℚ) :
    pderiv t (hasseDeriv β P) =
      ((β t + 1 : ℕ) : MvPolynomial τ ℚ) * hasseDeriv (β + Finsupp.single t 1) P := by
  classical
  have h1 : ∀ F : MvPolynomial τ ℚ, pderiv t F = hasseDeriv (Finsupp.single t 1) F := by
    intro F
    induction F using MvPolynomial.induction_on' with
    | add F G hF hG => rw [hasseDeriv_add, map_add, hF, hG]
    | monomial j a =>
      rw [hasseDeriv_monomial, pderiv_monomial, Finsupp.prod_single_index (by simp),
        Nat.choose_one_right, nsmul_eq_mul, mul_comm]
  rw [h1, hasseDeriv_hasseDeriv, map_natCast]
  congr 3
  rw [Finset.prod_eq_single t (fun v _ hv ↦ by simp [Finsupp.single_eq_of_ne hv])
    (by simp)]
  simp
lemma eulerOp_iterate_mem_span [Fintype τ] (w : τ → ℕ) {k : ℕ} (φ : Fin k → MvPolynomial τ ℚ)
    (i : ℕ) : (fun j ↦ (⇑(eulerOp w))^[i] (φ j)) ∈ Submodule.span (MvPolynomial τ ℚ)
      {r | ∃ β : τ →₀ ℕ, β.degree ≤ i ∧ r = fun j ↦ hasseDeriv β (φ j)} := by
  classical
  set V : ℕ → Submodule (MvPolynomial τ ℚ) (Fin k → MvPolynomial τ ℚ) := fun i ↦
    Submodule.span (MvPolynomial τ ℚ)
      {r | ∃ β : τ →₀ ℕ, β.degree ≤ i ∧ r = fun j ↦ hasseDeriv β (φ j)} with hV
  have hmono : ∀ i, V i ≤ V (i + 1) := fun i ↦ Submodule.span_mono fun r ⟨β, hβ, hr⟩ ↦
    ⟨β, by omega, hr⟩
  have hstep : ∀ i, ∀ v ∈ V i, (fun j ↦ eulerOp w (v j)) ∈ V (i + 1) := by
    intro i v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨β, hβ, rfl⟩ := hv
      have : (fun j ↦ eulerOp w (hasseDeriv β (φ j))) = ∑ t, (C (w t : ℚ) * X t *
          ((β t + 1 : ℕ) : MvPolynomial τ ℚ)) • fun j ↦ hasseDeriv (β + Finsupp.single t 1) (φ j) := by
        funext j
        rw [eulerOp_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pderiv_hasseDeriv, Pi.smul_apply, smul_eq_mul]
        ring
      rw [this]
      refine Submodule.sum_mem _ fun t _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨β + Finsupp.single t 1, ?_, rfl⟩
      rw [map_add, Finsupp.degree_single]
      omega
    | zero =>
      convert (V (i + 1)).zero_mem using 1
      funext j
      simp
    | add x y _ _ hx hy =>
      convert add_mem hx hy using 1
      funext j
      simp
    | smul a x hx hx' =>
      have : (fun j ↦ eulerOp w ((a • x) j)) = eulerOp w a • x + a • fun j ↦ eulerOp w (x j) := by
        funext j
        simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Pi.add_apply]
        ring
      rw [this]
      exact add_mem (Submodule.smul_mem _ _ (hmono i hx)) (Submodule.smul_mem _ _ hx')
  induction i with
  | zero =>
    refine Submodule.subset_span ⟨0, by simp, ?_⟩
    funext j
    simp
  | succ i ih =>
    have := hstep i _ ih
    simp only [Function.iterate_succ_apply']
    exact this
end GeneralizedWronskian
theorem exists_wronskian_ne_zero {τ : Type*} [Fintype τ] {k : ℕ}
    (φ : Fin k → MvPolynomial τ ℚ) (hφ : LinearIndependent ℚ φ) :
    ∃ D : Fin k → τ →₀ ℕ, (∀ i, (D i).degree ≤ i) ∧
      (Matrix.of fun i j ↦ hasseDeriv (D i) (φ j)).det ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  set N := (∑ j, (φ j).totalDegree) + 1 with hN
  obtain ⟨w, hw⟩ := exists_kronecker_weights (τ := τ) N
  have hbound : ∀ p ∈ Submodule.span ℚ (Set.range φ), ∀ α ∈ p.support, ∀ t, α t < N := by
    intro p hp α hα t
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hp
    obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp (support_sum hα)
    have h1 : α t ≤ α.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)
    have h2 : α.degree ≤ (φ j).totalDegree := le_totalDegree (support_smul hj)
    have h3 : (φ j).totalDegree ≤ ∑ j, (φ j).totalDegree :=
      Finset.single_le_sum (f := fun j ↦ (φ j).totalDegree) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ j)
    omega
  have hψ : LinearIndependent ℚ (fun j ↦ kron w (φ j)) := by
    refine hφ.map (f := (kron w).toLinearMap) ?_
    rw [Submodule.disjoint_def]
    intro p hp hker
    exact eq_zero_of_kron_eq_zero hw p (hbound p hp) hker
  have h3 := det_polyEuler_ne_zero _ hψ
  have h4 : (Matrix.of fun i j : Fin k ↦ (⇑(eulerOp w))^[i] (φ j)).det = 0 := by
    refine det_eq_zero_of_mem_span (fun i : Fin k ↦ {r | ∃ β : τ →₀ ℕ, β.degree ≤ i ∧
      r = fun j ↦ hasseDeriv β (φ j)}) (fun v hv ↦ ?_) _ (fun i ↦ eulerOp_iterate_mem_span w φ i)
    choose β hβ hv using hv
    have hv' : v = fun i j ↦ hasseDeriv (β i) (φ j) := funext hv
    rw [hv']
    exact hcon β hβ
  apply h3
  have hit : ∀ (i : ℕ) (p : MvPolynomial τ ℚ),
      kron w ((⇑(eulerOp w))^[i] p) = (⇑polyEuler)^[i] (kron w p) := by
    intro i
    induction i with
    | zero => intro p; rfl
    | succ i ih =>
      intro p
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', kron_eulerOp, ih]
  have h5 : kron w (Matrix.of fun i j : Fin k ↦ (⇑(eulerOp w))^[i] (φ j)).det =
      (Matrix.of fun i j : Fin k ↦ (⇑polyEuler)^[i] (kron w (φ j))).det := by
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp [hit]
  rw [← h5, h4, map_zero]
end Schmidt
end
-- Wronskian
section
namespace Schmidt
open MvPolynomial
section Hasse
variable {σ R : Type*} [CommSemiring R]
lemma map_hasseDeriv {R' : Type*} [CommSemiring R'] (f : R →+* R') (i : σ →₀ ℕ)
    (P : MvPolynomial σ R) : map f (hasseDeriv i P) = hasseDeriv i (map f P) := by
  ext k
  rw [coeff_map, coeff_hasseDeriv, coeff_hasseDeriv, coeff_map, map_nsmul]
lemma hasseDeriv_hasseDeriv_of_disjoint [Fintype σ] {i j : σ →₀ ℕ}
    (h : ∀ v, i v = 0 ∨ j v = 0) (P : MvPolynomial σ R) :
    hasseDeriv j (hasseDeriv i P) = hasseDeriv (i + j) P := by
  rw [hasseDeriv_hasseDeriv, Finset.prod_eq_one (fun v _ ↦ by
    rcases h v with h | h <;> simp [h]), Nat.cast_one, map_one, one_mul]
lemma hasseDeriv_zero_right {σ R : Type*} [CommSemiring R] (i : σ →₀ ℕ) :
    hasseDeriv i (0 : MvPolynomial σ R) = 0 := by
  simp [hasseDeriv]
end Hasse
section HeightLemmas
variable {σ : Type*}
lemma natAbs_coeff_le_height (P : MvPolynomial σ ℤ) (e : σ →₀ ℕ) :
    (P.coeff e).natAbs ≤ height P := by
  classical
  by_cases he : e ∈ P.support
  · exact Finset.le_sup (f := fun j ↦ (P.coeff j).natAbs) he
  · rw [notMem_support_iff.mp he]
    simp
lemma height_le_iff (P : MvPolynomial σ ℤ) (B : ℕ) :
    height P ≤ B ↔ ∀ e, (P.coeff e).natAbs ≤ B :=
  ⟨fun h e ↦ (natAbs_coeff_le_height P e).trans h, fun h ↦ Finset.sup_le fun e _ ↦ h e⟩
lemma height_add_le (A B : MvPolynomial σ ℤ) : height (A + B) ≤ height A + height B := by
  rw [height_le_iff]
  intro e
  have : (A + B).coeff e = A.coeff e + B.coeff e := by simp
  rw [this]
  exact (Int.natAbs_add_le _ _).trans
    (add_le_add (natAbs_coeff_le_height A e) (natAbs_coeff_le_height B e))
lemma height_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    height (∑ i ∈ s, f i) ≤ ∑ i ∈ s, height (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (height_add_le _ _).trans (Nat.add_le_add_left ih _)
lemma height_units_smul (u : ℤˣ) (A : MvPolynomial σ ℤ) : height (u • A) = height A := by
  classical
  unfold height
  rw [Units.smul_def, support_smul_eq (Units.ne_zero u)]
  refine Finset.sup_congr rfl fun e _ ↦ ?_
  rw [coeff_smul, smul_eq_mul, Int.natAbs_mul, Int.isUnit_iff_natAbs_eq.mp u.isUnit, one_mul]
lemma height_mul_le (A B : MvPolynomial σ ℤ) :
    height (A * B) ≤ A.support.card * height A * height B := by
  classical
  rw [height_le_iff]
  intro e
  have h1 : (A * B).coeff e =
      ∑ a ∈ A.support, (if a ≤ e then A.coeff a * B.coeff (e - a) else 0) := by
    conv_lhs => rw [A.as_sum, Finset.sum_mul, coeff_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [coeff_monomial_mul']
  rw [h1]
  calc (∑ a ∈ A.support, (if a ≤ e then A.coeff a * B.coeff (e - a) else 0)).natAbs
      ≤ ∑ a ∈ A.support, (if a ≤ e then A.coeff a * B.coeff (e - a) else 0).natAbs :=
        Int.natAbs_sum_le _ _
    _ ≤ ∑ _a ∈ A.support, height A * height B := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        split_ifs
        · rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (natAbs_coeff_le_height A a) (natAbs_coeff_le_height B _)
        · simp
    _ = A.support.card * height A * height B := by
        rw [Finset.sum_const, smul_eq_mul, mul_assoc]
lemma height_one : height (1 : MvPolynomial σ ℤ) = 1 := by
  classical
  unfold height
  rw [support_one]
  simp
lemma height_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    height (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ((f i).support.card * height (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [height_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (height_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)
variable [Fintype σ]
lemma card_support_le (P : MvPolynomial σ ℤ) (r : σ → ℕ) (hP : ∀ h, P.degreeOf h ≤ r h) :
    P.support.card ≤ 2 ^ (∑ h, r h) := by
  classical
  have h1 : P.support.card ≤ (Fintype.piFinset fun h ↦ Finset.range (r h + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun j ↦ ⇑j) (fun j hj ↦ ?_)
      (fun _ _ _ _ h ↦ DFunLike.coe_injective h)
    refine Fintype.mem_piFinset.mpr fun h ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (monomial_le_degreeOf h hj).trans (hP h)
  refine h1.trans ?_
  rw [Fintype.card_piFinset, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod' fun h _ ↦ by
    rw [Finset.card_range]
    exact Nat.lt_two_pow_self
omit [Fintype σ] in
lemma degreeOf_hasseDeriv_le (P : MvPolynomial σ ℤ) (j : σ →₀ ℕ) (h : σ) :
    (hasseDeriv j P).degreeOf h ≤ P.degreeOf h := by
  rw [degreeOf_le_iff]
  intro k hk
  rw [mem_support_iff, coeff_hasseDeriv] at hk
  have h1 : P.coeff (k + j) ≠ 0 := fun h0 ↦ hk (by rw [h0, smul_zero])
  have := monomial_le_degreeOf h (mem_support_iff.mpr h1)
  simp only [Finsupp.add_apply] at this
  omega
end HeightLemmas
lemma height_hasseDeriv_le {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℤ) (r : σ → ℕ)
    (hP : ∀ h, P.degreeOf h ≤ r h) (j : σ →₀ ℕ) :
    height (hasseDeriv j P) ≤ 2 ^ (∑ h, r h) * height P := by
  classical
  rw [height_le_iff]
  intro k
  rw [coeff_hasseDeriv, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
  by_cases h0 : P.coeff (k + j) = 0
  · rw [h0]
    simp
  refine Nat.mul_le_mul ?_ (natAbs_coeff_le_height _ _)
  rw [Finsupp.prod_fintype _ _ (by simp), ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod' fun h _ ↦ ?_
  have h1 := monomial_le_degreeOf h (mem_support_iff.mpr h0)
  simp only [Finsupp.add_apply] at h1
  calc (k h + j h).choose (j h) ≤ 2 ^ (k h + j h) := Nat.choose_le_two_pow _ _
    _ ≤ 2 ^ r h := Nat.pow_le_pow_right (by norm_num) (h1.trans (hP h))
lemma exists_shorter_decomposition {A M₁ M₂ : Type*} [CommRing A] [Algebra ℚ A]
    [AddCommGroup M₁] [Module ℚ M₁] [AddCommGroup M₂] [Module ℚ M₂] (f : M₁ →ₗ[ℚ] A)
    (g : M₂ →ₗ[ℚ] A) {n : ℕ} (φ : Fin (n + 1) → M₁) (ψ : Fin (n + 1) → M₂) (c : Fin (n + 1) → ℚ)
    (hc : ∑ i, c i • φ i = 0) (j : Fin (n + 1)) (hj : c j ≠ 0) :
    ∑ i, f (φ i) * g (ψ i) =
      ∑ i : Fin n, f (φ (j.succAbove i)) *
        g (ψ (j.succAbove i) - (c (j.succAbove i) / c j) • ψ j) := by
  have h1 : ∑ i : Fin n, c (j.succAbove i) • φ (j.succAbove i) = -(c j • φ j) := by
    have := hc
    rw [Fin.sum_univ_succAbove _ j] at this
    exact eq_neg_of_add_eq_zero_right this
  simp only [map_sub, map_smul, mul_sub, Finset.sum_sub_distrib]
  have h2 : ∑ i : Fin n, f (φ (j.succAbove i)) * ((c (j.succAbove i) / c j) • g (ψ j)) =
      -(f (φ j) * g (ψ j)) := by
    have : ∑ i : Fin n, f (φ (j.succAbove i)) * ((c (j.succAbove i) / c j) • g (ψ j)) =
        f ((c j)⁻¹ • ∑ i : Fin n, c (j.succAbove i) • φ (j.succAbove i)) * g (ψ j) := by
      rw [map_smul, map_sum, Finset.smul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_smul, smul_mul_assoc, mul_smul_comm, div_eq_inv_mul]
    rw [this, h1, smul_neg, smul_smul, inv_mul_cancel₀ hj, one_smul, map_neg, neg_mul]
  rw [h2, sub_neg_eq_add, Fin.sum_univ_succAbove _ j, add_comm]
set_option maxHeartbeats 1200000 in
theorem exists_tensor_decomposition (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℚ) (hP : P ≠ 0)
    (r : ℕ) (hr : P.degreeOf (Fin.last m) ≤ r) :
    ∃ (k : ℕ) (φ : Fin k → MvPolynomial (Fin m) ℚ) (ψ : Fin k → MvPolynomial (Fin 1) ℚ),
      0 < k ∧ k ≤ r + 1 ∧ LinearIndependent ℚ φ ∧ LinearIndependent ℚ ψ ∧
      P = ∑ i, rename Fin.castSucc (φ i) * rename (fun _ ↦ Fin.last m) (ψ i) := by
  classical
  set L : Fin 1 → Fin (m + 1) := fun _ ↦ Fin.last m with hL
  let Dec : ℕ → Prop := fun k ↦ ∃ (φ : Fin k → MvPolynomial (Fin m) ℚ)
    (ψ : Fin k → MvPolynomial (Fin 1) ℚ), P = ∑ i, rename Fin.castSucc (φ i) * rename L (ψ i)
  have hex : Dec (r + 1) := by
    set e := (renameEquiv ℚ (finRotate (m + 1))).trans (finSuccEquiv ℚ m) with he
    have hrot : ∀ i : Fin m, finRotate (m + 1) (Fin.castSucc i) = Fin.succ i := fun i ↦
      Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)]; simp)
    have he1 : ∀ φ : MvPolynomial (Fin m) ℚ, e (rename Fin.castSucc φ) = Polynomial.C φ := by
      intro φ
      induction φ using MvPolynomial.induction_on with
      | C a =>
        rw [rename_C]
        exact e.commutes a
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | mul_X p i hp =>
        rw [map_mul, map_mul, hp, rename_X, map_mul]
        congr 1
        simp only [he, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, hrot,
          finSuccEquiv_X_succ]
    have he2 : e (X (Fin.last m)) = Polynomial.X := by
      simp only [he, AlgEquiv.trans_apply, renameEquiv_apply, rename_X, finRotate_last,
        finSuccEquiv_X_zero]
    have hdeg : (e P).natDegree < r + 1 := by
      simp only [he, AlgEquiv.trans_apply, renameEquiv_apply]
      rw [natDegree_finSuccEquiv, ← finRotate_last,
        degreeOf_rename_of_injective (finRotate (m + 1)).injective]
      omega
    refine ⟨fun t ↦ (e P).coeff t, fun t ↦ X 0 ^ (t : ℕ), ?_⟩
    apply e.injective
    conv_lhs => rw [Polynomial.as_sum_range' _ _ hdeg]
    rw [map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have he2' : e (X (L 0)) = Polynomial.X := he2
    rw [map_mul, he1, map_pow, rename_X, map_pow, he2', Polynomial.C_mul_X_pow_eq_monomial]
  have hD : ∃ k, Dec k := ⟨r + 1, hex⟩
  have hle : Nat.find hD ≤ r + 1 := Nat.find_min' hD hex
  have hmin : ∀ k < Nat.find hD, ¬ Dec k := fun k hk ↦ Nat.find_min hD hk
  obtain ⟨φ, ψ, hdec⟩ := Nat.find_spec hD
  generalize Nat.find hD = k₀ at hle hmin φ ψ hdec
  cases k₀ with
  | zero =>
    exact absurd (by simpa using hdec) hP
  | succ n =>
    refine ⟨n + 1, φ, ψ, Nat.succ_pos n, hle, ?_, ?_, hdec⟩
    · by_contra h
      rw [Fintype.not_linearIndependent_iff] at h
      obtain ⟨c, hc, j, hj⟩ := h
      apply hmin n (Nat.lt_succ_self n)
      refine ⟨fun i ↦ φ (j.succAbove i),
        fun i ↦ ψ (j.succAbove i) - (c (j.succAbove i) / c j) • ψ j, ?_⟩
      rw [hdec]
      exact exists_shorter_decomposition (rename Fin.castSucc).toLinearMap
        (rename L).toLinearMap φ ψ c hc j hj
    · by_contra h
      rw [Fintype.not_linearIndependent_iff] at h
      obtain ⟨c, hc, j, hj⟩ := h
      apply hmin n (Nat.lt_succ_self n)
      refine ⟨fun i ↦ φ (j.succAbove i) - (c (j.succAbove i) / c j) • φ j,
        fun i ↦ ψ (j.succAbove i), ?_⟩
      have := exists_shorter_decomposition (rename L).toLinearMap
        (rename Fin.castSucc).toLinearMap ψ φ c hc j hj
      rw [hdec]
      simp only [AlgHom.toLinearMap_apply] at this
      simp_rw [mul_comm (rename Fin.castSucc _)]
      exact this
lemma hasseDeriv_mul_of_disjoint {σ R : Type*} [CommRing R] (A : σ →₀ ℕ)
    (F G : MvPolynomial σ R) (hG : ∀ g ∈ G.support, ∀ v ∈ A.support, g v = 0) :
    hasseDeriv A (F * G) = hasseDeriv A F * G := by
  classical
  rw [F.as_sum, G.as_sum]
  simp only [← hasseDerivₗ_apply, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun f _ ↦ Finset.sum_congr rfl fun g hg ↦ ?_
  rw [hasseDerivₗ_apply, hasseDerivₗ_apply, monomial_mul, hasseDeriv_monomial,
    hasseDeriv_monomial, monomial_mul]
  have hgA : ∀ v ∈ A.support, g v = 0 := hG g hg
  have he : f + g - A = f - A + g := by
    refine Finsupp.ext fun v ↦ ?_
    rw [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hv : v ∈ A.support
    · rw [hgA v hv]; simp
    · rw [Finsupp.notMem_support_iff.mp hv]; simp
  rw [he]
  congr 1
  rw [smul_mul_assoc]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  simp only [Finsupp.add_apply, hgA v hv, add_zero]
theorem hasseDeriv_rename_mul_rename {R : Type*} [CommRing R] (m : ℕ) (a : Fin m →₀ ℕ)
    (b : Fin 1 →₀ ℕ) (φ : MvPolynomial (Fin m) R) (ψ : MvPolynomial (Fin 1) R) :
    hasseDeriv (a.mapDomain Fin.castSucc + b.mapDomain fun _ ↦ Fin.last m)
        (rename Fin.castSucc φ * rename (fun _ ↦ Fin.last m) ψ) =
      rename Fin.castSucc (hasseDeriv a φ) * rename (fun _ ↦ Fin.last m) (hasseDeriv b ψ) := by
  classical
  have hinj1 : Function.Injective (fun _ : Fin 1 ↦ Fin.last m) := fun x y _ ↦
    Subsingleton.elim x y
  set A := a.mapDomain Fin.castSucc with hAdef
  set B := b.mapDomain fun _ : Fin 1 ↦ Fin.last m with hBdef
  have hA : ∀ v ∈ A.support, v ≠ Fin.last m := fun v hv h ↦ by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
    exact Fin.castSucc_ne_last u h
  have hB : ∀ v ∈ B.support, v = Fin.last m := fun v hv ↦ by
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
    rfl
  have hsuppψ : ∀ g ∈ (rename (fun _ : Fin 1 ↦ Fin.last m) ψ).support, ∀ v ∈ A.support,
      g v = 0 := by
    intro g hg v hv
    rw [support_rename_of_injective hinj1] at hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hg
    exact Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨u, rfl⟩; exact hA _ hv rfl)
  have hsuppφ : ∀ g ∈ (rename Fin.castSucc (hasseDeriv a φ)).support, ∀ v ∈ B.support,
      g v = 0 := by
    intro g hg v hv
    rw [support_rename_of_injective (Fin.castSucc_injective m)] at hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hg
    rw [hB v hv]
    exact Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨u, hu⟩
      exact Fin.castSucc_ne_last u hu)
  have hdisj : ∀ v, A v = 0 ∨ B v = 0 := fun v ↦ by
    by_cases hv : v = Fin.last m
    · left
      by_contra h
      exact hA v (Finsupp.mem_support_iff.mpr h) hv
    · right
      by_contra h
      exact hv (hB v (Finsupp.mem_support_iff.mpr h))
  rw [← hasseDeriv_hasseDeriv_of_disjoint hdisj, hasseDeriv_mul_of_disjoint A _ _ hsuppψ,
    hAdef, hasseDeriv_rename (Fin.castSucc_injective m), mul_comm,
    hasseDeriv_mul_of_disjoint B _ _ hsuppφ, hBdef, hasseDeriv_rename hinj1, mul_comm]
theorem exists_wronskian (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ) (hP : P ≠ 0) (r : ℕ)
    (hr : P.degreeOf (Fin.last m) ≤ r) :
    ∃ (k : ℕ) (D : Fin k → Fin (m + 1) →₀ ℕ) (E : Fin k → ℕ), 0 < k ∧ k ≤ r + 1 ∧
      (∀ i, D i (Fin.last m) = 0) ∧ (∀ i, (D i).degree ≤ i) ∧ (∀ j, E j ≤ j) ∧
      ∃ (V : MvPolynomial (Fin m) ℚ) (U : MvPolynomial (Fin 1) ℚ), V ≠ 0 ∧ U ≠ 0 ∧
        map (Int.castRingHom ℚ)
          (Matrix.of fun i j ↦ hasseDeriv (D i + Finsupp.single (Fin.last m) (E j)) P).det =
          rename Fin.castSucc V * rename (fun _ ↦ Fin.last m) U := by
  classical
  set F := map (Int.castRingHom ℚ) P with hF
  have hF0 : F ≠ 0 := fun h0 ↦ hP (map_injective _ Int.cast_injective (by rw [← hF, h0, map_zero]))
  have hFr : F.degreeOf (Fin.last m) ≤ r := by
    rw [degreeOf_le_iff]
    intro j hj
    exact (degreeOf_le_iff.mp hr) j (support_map_subset _ _ hj)
  obtain ⟨k, φ, ψ, hk0, hkr, hφ, hψ, hdec⟩ := exists_tensor_decomposition m F hF0 r hFr
  obtain ⟨D, hD, hV⟩ := exists_wronskian_ne_zero φ hφ
  obtain ⟨E, hE, hU⟩ := exists_wronskian_ne_zero ψ hψ
  have hE1 : ∀ j, E j = Finsupp.single 0 (E j 0) := fun j ↦ by
    refine Finsupp.ext fun i ↦ ?_
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
  refine ⟨k, fun i ↦ (D i).mapDomain Fin.castSucc, fun j ↦ E j 0, hk0, hkr, fun i ↦ ?_,
    fun i ↦ ?_, fun j ↦ ?_, (Matrix.of fun i l ↦ hasseDeriv (D i) (φ l)).det,
    (Matrix.of fun j l ↦ hasseDeriv (E j) (ψ l)).det, hV, hU, ?_⟩
  · exact Finsupp.mapDomain_of_notMem_range _ _ (by simp)
  · rw [Finsupp.degree_mapDomain]
    exact hD i
  · have := hE j
    rwa [Finsupp.degree_eq_sum, Fin.sum_univ_one] at this
  · rw [RingHom.map_det]
    have hM : (map (Int.castRingHom ℚ)).mapMatrix (Matrix.of fun i j ↦
        hasseDeriv ((D i).mapDomain Fin.castSucc + Finsupp.single (Fin.last m) (E j 0)) P) =
        (Matrix.of fun i l ↦ rename Fin.castSucc (hasseDeriv (D i) (φ l))) *
        (Matrix.of fun j l ↦
          rename (fun _ : Fin 1 ↦ Fin.last m) (hasseDeriv (E j) (ψ l))).transpose := by
      refine Matrix.ext fun i j ↦ ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_hasseDeriv, ← hF, hdec,
        Matrix.mul_apply]
      rw [← hasseDerivₗ_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Matrix.of_apply, Matrix.transpose_apply, hasseDerivₗ_apply]
      rw [← hasseDeriv_rename_mul_rename, hE1 j, Finsupp.mapDomain_single, ← hE1 j]
    rw [hM, Matrix.det_mul, Matrix.det_transpose]
    have h1 : (Matrix.of fun i l ↦ rename Fin.castSucc (hasseDeriv (D i) (φ l))).det =
        rename Fin.castSucc (Matrix.of fun i l ↦ hasseDeriv (D i) (φ l)).det := by
      rw [AlgHom.map_det]
      rfl
    have h2 : (Matrix.of fun j l ↦
        rename (fun _ : Fin 1 ↦ Fin.last m) (hasseDeriv (E j) (ψ l))).det =
        rename (fun _ : Fin 1 ↦ Fin.last m) (Matrix.of fun j l ↦ hasseDeriv (E j) (ψ l)).det := by
      rw [AlgHom.map_det]
      rfl
    rw [h1, h2]
lemma coeff_rename_mul_rename {R : Type*} [CommRing R] (m : ℕ) (V : MvPolynomial (Fin m) R)
    (U : MvPolynomial (Fin 1) R) (a : Fin m →₀ ℕ) (b : Fin 1 →₀ ℕ) :
    (rename Fin.castSucc V * rename (fun _ ↦ Fin.last m) U).coeff
      (a.mapDomain Fin.castSucc + b.mapDomain fun _ ↦ Fin.last m) = V.coeff a * U.coeff b := by
  classical
  have hinj1 : Function.Injective (fun _ : Fin 1 ↦ Fin.last m) := fun x y _ ↦
    Subsingleton.elim x y
  conv_lhs => rw [U.as_sum, map_sum, Finset.mul_sum, coeff_sum]
  simp only [rename_monomial, coeff_mul_monomial']
  rw [Finset.sum_eq_single b]
  · rw [if_pos (le_add_self), add_tsub_cancel_right,
      coeff_rename_mapDomain _ (Fin.castSucc_injective m)]
  · intro b' _ hb'
    split_ifs with hle
    · rw [coeff_rename_eq_zero _ _ _ fun u hu ↦ ?_, zero_mul]
      exfalso
      apply hb'
      have hlast : ∀ c : Fin 1 →₀ ℕ, (c.mapDomain fun _ ↦ Fin.last m) (Fin.last m) = c 0 :=
        fun c ↦ Finsupp.mapDomain_apply hinj1 c 0
      have hA : (a.mapDomain Fin.castSucc) (Fin.last m) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      have hU : (u.mapDomain Fin.castSucc) (Fin.last m) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      have h1 := congrArg (fun f ↦ f (Fin.last m)) hu
      have h2 := hle (Fin.last m)
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, hA, hU, hlast, zero_add] at h1 h2
      refine Finsupp.ext fun i ↦ ?_
      rw [Subsingleton.elim i 0]
      omega
    · rfl
  · intro hb
    rw [notMem_support_iff.mp hb]
    simp
lemma exists_int_of_mul_int {ι : Type*} (s : Finset ι) (u : ι → ℤ) (hu : s.gcd u = 1) (x : ℚ)
    (hx : ∀ b ∈ s, ∃ n : ℤ, x * u b = n) : ∃ n : ℤ, x = n := by
  refine ⟨x.num, ?_⟩
  have hd : ∀ b ∈ s, (x.den : ℤ) ∣ u b := by
    intro b hb
    obtain ⟨n, hn⟩ := hx b hb
    have h1 : (x.num : ℚ) * u b = n * x.den := by
      rw [← Rat.mul_den_eq_num, mul_right_comm, hn]
    have h2 : x.num * u b = n * x.den := by exact_mod_cast h1
    have h3 : (x.den : ℤ) ∣ x.num * u b := ⟨n, by rw [h2, mul_comm]⟩
    exact (Int.isCoprime_iff_gcd_eq_one.mpr (by
      rw [Int.gcd_comm]
      exact x.reduced)).dvd_of_dvd_mul_left h3
  have h4 : (x.den : ℤ) ∣ s.gcd u := Finset.dvd_gcd hd
  rw [hu] at h4
  have h5 : x.den = 1 := by
    have := Int.eq_one_of_dvd_one (by positivity) h4
    exact_mod_cast this
  rw [← Rat.num_div_den x, h5]
  simp
theorem exists_int_factorization (m : ℕ) (W : MvPolynomial (Fin (m + 1)) ℤ)
    (V : MvPolynomial (Fin m) ℚ) (U : MvPolynomial (Fin 1) ℚ) (hV : V ≠ 0) (hU : U ≠ 0)
    (hW : map (Int.castRingHom ℚ) W = rename Fin.castSucc V * rename (fun _ ↦ Fin.last m) U) :
    ∃ (V' : MvPolynomial (Fin m) ℤ) (U' : MvPolynomial (Fin 1) ℤ), V' ≠ 0 ∧ U' ≠ 0 ∧
      W = rename Fin.castSucc V' * rename (fun _ ↦ Fin.last m) U' ∧
      height V' ≤ height W ∧ height U' ≤ height W ∧
      (∀ h, V'.degreeOf h ≤ W.degreeOf (Fin.castSucc h)) ∧
      U'.degreeOf 0 ≤ W.degreeOf (Fin.last m) := by
  classical
  set L : Fin 1 → Fin (m + 1) := fun _ ↦ Fin.last m with hL
  have hinj1 : Function.Injective L := fun x y _ ↦ Subsingleton.elim x y
  set E : (Fin m →₀ ℕ) → (Fin 1 →₀ ℕ) → (Fin (m + 1) →₀ ℕ) :=
    fun a b ↦ a.mapDomain Fin.castSucc + b.mapDomain L with hE
  have hcoef : ∀ a b, ((W.coeff (E a b) : ℤ) : ℚ) = V.coeff a * U.coeff b := by
    intro a b
    have := congrArg (fun F ↦ F.coeff (E a b)) hW
    simp only [coeff_map, eq_intCast] at this
    rw [this, hE, coeff_rename_mul_rename]
  have hEc : ∀ a b (h : Fin m), E a b (Fin.castSucc h) = a h := fun a b h ↦ by
    simp only [hE, Finsupp.add_apply, Finsupp.mapDomain_apply
      (Fin.castSucc_injective m)]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by
      rintro ⟨u, hu⟩
      exact Fin.castSucc_ne_last h hu.symm), add_zero]
  have hEl : ∀ a b, E a b (Fin.last m) = b 0 := fun a b ↦ by
    simp only [hE, Finsupp.add_apply]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]
    exact Finsupp.mapDomain_apply hinj1 b 0
  obtain ⟨a₀, ha₀⟩ := ne_zero_iff.mp hV
  obtain ⟨b₀, hb₀⟩ := ne_zero_iff.mp hU
  set w : (Fin 1 →₀ ℕ) → ℤ := fun b ↦ W.coeff (E a₀ b) with hw
  obtain ⟨u', hu', hgcd⟩ := Finset.extract_gcd w (s := U.support) ⟨b₀, mem_support_iff.mpr hb₀⟩
  set g := U.support.gcd w with hg
  have hwb₀ : w b₀ ≠ 0 := by
    intro h0
    have := hcoef a₀ b₀
    rw [show W.coeff (E a₀ b₀) = w b₀ from rfl, h0, Int.cast_zero] at this
    exact mul_ne_zero ha₀ hb₀ this.symm
  have hg0 : g ≠ 0 := by
    intro h0
    apply hwb₀
    rw [hu' b₀ (mem_support_iff.mpr hb₀), h0, zero_mul]
  have hu'b₀ : u' b₀ ≠ 0 := by
    intro h0
    apply hwb₀
    rw [hu' b₀ (mem_support_iff.mpr hb₀), h0, mul_zero]
  set c : ℚ := (g : ℚ) / V.coeff a₀ with hc
  have hc0 : c ≠ 0 := div_ne_zero (by exact_mod_cast hg0) ha₀
  have hUb : ∀ b ∈ U.support, U.coeff b = c * u' b := by
    intro b hb
    have h1 := hcoef a₀ b
    rw [show W.coeff (E a₀ b) = w b from rfl, hu' b hb] at h1
    rw [hc]
    push_cast at h1
    field_simp
    linear_combination -h1
  have hint : ∀ a, ∃ n : ℤ, c * V.coeff a = n := fun a ↦
    exists_int_of_mul_int U.support u' hgcd (c * V.coeff a) fun b hb ↦
      ⟨W.coeff (E a b), by rw [hcoef, hUb b hb]; ring⟩
  choose nV hnV using hint
  have hWnV : ∀ a, ∀ b ∈ U.support, nV a * u' b = W.coeff (E a b) := fun a b hb ↦ by
    have : ((nV a * u' b : ℤ) : ℚ) = W.coeff (E a b) := by
      rw [hcoef, hUb b hb]
      push_cast
      rw [← hnV a]
      ring
    exact_mod_cast this
  set U' : MvPolynomial (Fin 1) ℤ := ∑ b ∈ U.support, monomial b (u' b) with hU'
  set V' : MvPolynomial (Fin m) ℤ := ∑ a ∈ V.support, monomial a (nV a) with hV'
  have hU'c : ∀ b, U'.coeff b = if b ∈ U.support then u' b else 0 := fun b ↦ by
    simp only [hU', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hV'c : ∀ a, V'.coeff a = if a ∈ V.support then nV a else 0 := fun a ↦ by
    simp only [hV', coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
  have hmapU : map (Int.castRingHom ℚ) U' = c⁻¹ • U := by
    ext b
    rw [coeff_map, hU'c, coeff_smul, smul_eq_mul]
    split_ifs with hb
    · rw [hUb b hb, ← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
      simp
    · rw [notMem_support_iff.mp hb]
      simp
  have hmapV : map (Int.castRingHom ℚ) V' = c • V := by
    ext a
    rw [coeff_map, hV'c, coeff_smul, smul_eq_mul]
    split_ifs with ha
    · rw [hnV a]
      simp
    · rw [notMem_support_iff.mp ha]
      simp
  refine ⟨V', U', fun h0 ↦ ?_, fun h0 ↦ ?_, ?_, ?_, ?_, fun h ↦ ?_, ?_⟩
  · have := hV'c a₀
    rw [h0, if_pos (mem_support_iff.mpr ha₀)] at this
    replace this : nV a₀ = 0 := by simpa using this.symm
    have h1 := hnV a₀
    rw [this, Int.cast_zero] at h1
    exact mul_ne_zero hc0 ha₀ h1
  · have := hU'c b₀
    rw [h0, if_pos (mem_support_iff.mpr hb₀)] at this
    exact hu'b₀ (by simpa using this.symm)
  · apply map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [hW, map_mul, map_rename, map_rename, hmapV, hmapU, map_smul, map_smul,
      smul_mul_smul_comm, mul_inv_cancel₀ hc0, one_smul]
  · rw [height_le_iff]
    intro a
    rw [hV'c]
    split_ifs with ha
    · calc (nV a).natAbs ≤ (nV a).natAbs * (u' b₀).natAbs :=
            Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hu'b₀)
        _ = (W.coeff (E a b₀)).natAbs := by
            rw [← Int.natAbs_mul, hWnV a b₀ (mem_support_iff.mpr hb₀)]
        _ ≤ height W := natAbs_coeff_le_height _ _
    · simp
  · rw [height_le_iff]
    intro b
    rw [hU'c]
    split_ifs with hb
    · calc (u' b).natAbs ≤ g.natAbs * (u' b).natAbs :=
            Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hg0)
        _ = (W.coeff (E a₀ b)).natAbs := by
            rw [← Int.natAbs_mul, ← hu' b hb]
        _ ≤ height W := natAbs_coeff_le_height _ _
    · simp
  · rw [degreeOf_le_iff]
    intro a ha
    have ha' : a ∈ V.support := by
      by_contra h
      rw [mem_support_iff, hV'c, if_neg h] at ha
      exact ha rfl
    have hne : W.coeff (E a b₀) ≠ 0 := by
      rw [← hWnV a b₀ (mem_support_iff.mpr hb₀)]
      refine mul_ne_zero (fun h0 ↦ ?_) hu'b₀
      have := hnV a
      rw [h0, Int.cast_zero] at this
      exact mul_ne_zero hc0 (mem_support_iff.mp ha') this
    have := monomial_le_degreeOf (Fin.castSucc h) (mem_support_iff.mpr hne)
    rwa [hEc] at this
  · rw [degreeOf_le_iff]
    intro b hb
    have hb' : b ∈ U.support := by
      by_contra h
      rw [mem_support_iff, hU'c, if_neg h] at hb
      exact hb rfl
    have hne : W.coeff (E a₀ b) ≠ 0 := by
      rw [show W.coeff (E a₀ b) = w b from rfl, hu' b hb']
      exact mul_ne_zero hg0 (fun h0 ↦ by
        rw [mem_support_iff, hU'c, if_pos hb', h0] at hb
        exact hb rfl)
    have := monomial_le_degreeOf (Fin.last m) (mem_support_iff.mpr hne)
    rwa [hEl] at this
theorem height_det_hasseDeriv_le (m : ℕ) (P : MvPolynomial (Fin (m + 1)) ℤ)
    (r : Fin (m + 1) → ℕ) (hdeg : ∀ h, P.degreeOf h ≤ r h) (hr0 : ∀ h, r h ≤ r 0) (k : ℕ)
    (hk : k ≤ r (Fin.last m) + 1) (D : Fin k → Fin k → Fin (m + 1) →₀ ℕ) :
    height (Matrix.of fun i j ↦ hasseDeriv (D i j) P).det ≤
        (2 ^ (3 * (m + 1) * r 0) * height P) ^ k ∧
      ∀ h, (Matrix.of fun i j ↦ hasseDeriv (D i j) P).det.degreeOf h ≤ k * r h := by
  classical
  set M := Matrix.of fun i j ↦ hasseDeriv (D i j) P with hM
  set S := ∑ h, r h with hS
  have hdeg' : ∀ i j h, (M i j).degreeOf h ≤ r h := fun i j h ↦
    (degreeOf_hasseDeriv_le P (D i j) h).trans (hdeg h)
  have hentry : ∀ i j, (M i j).support.card * height (M i j) ≤ 2 ^ S * (2 ^ S * height P) :=
    fun i j ↦ Nat.mul_le_mul (card_support_le _ r (hdeg' i j)) (height_hasseDeriv_le P r hdeg _)
  have hSle : S ≤ (m + 1) * r 0 := by
    have := Finset.sum_le_card_nsmul Finset.univ r (r 0) (fun h _ ↦ hr0 h)
    simpa using this
  have hkfac : k.factorial ≤ (2 ^ r (Fin.last m)) ^ k := by
    refine (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left ?_ k)
    exact hk.trans (Nat.lt_two_pow_self)
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Matrix.det_apply]
    calc height (∑ τ : Equiv.Perm (Fin k), Equiv.Perm.sign τ • ∏ i, M (τ i) i)
        ≤ ∑ τ : Equiv.Perm (Fin k), height (Equiv.Perm.sign τ • ∏ i, M (τ i) i) :=
          height_sum_le _ _
      _ = ∑ τ : Equiv.Perm (Fin k), height (∏ i, M (τ i) i) :=
          Finset.sum_congr rfl fun τ _ ↦ height_units_smul _ _
      _ ≤ ∑ τ : Equiv.Perm (Fin k), ∏ i, ((M (τ i) i).support.card * height (M (τ i) i)) :=
          Finset.sum_le_sum fun τ _ ↦ height_prod_le _ _
      _ ≤ ∑ _τ : Equiv.Perm (Fin k), ∏ _i : Fin k, 2 ^ S * (2 ^ S * height P) :=
          Finset.sum_le_sum fun τ _ ↦ Finset.prod_le_prod' fun i _ ↦ hentry _ _
      _ = k.factorial * (2 ^ S * (2 ^ S * height P)) ^ k := by
          rw [Finset.sum_const, Finset.prod_const, Finset.card_univ, Finset.card_univ,
            Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
      _ ≤ (2 ^ r (Fin.last m)) ^ k * (2 ^ S * (2 ^ S * height P)) ^ k :=
          Nat.mul_le_mul_right _ hkfac
      _ = (2 ^ (r (Fin.last m) + 2 * S) * height P) ^ k := by
          rw [← mul_pow]
          congr 1
          rw [pow_add, two_mul, pow_add]
          ring
      _ ≤ (2 ^ (3 * (m + 1) * r 0) * height P) ^ k := by
          refine Nat.pow_le_pow_left (Nat.mul_le_mul_right _
            (Nat.pow_le_pow_right (by norm_num) ?_)) k
          have := hr0 (Fin.last m)
          nlinarith
  · rw [Matrix.det_apply]
    refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun τ _ ↦ ?_)
    rw [Units.smul_def, smul_eq_C_mul]
    refine (degreeOf_C_mul_le _ _ _).trans ((degreeOf_prod_le _ _ _).trans ?_)
    calc ∑ i, (M (τ i) i).degreeOf h ≤ ∑ _i : Fin k, r h :=
          Finset.sum_le_sum fun i _ ↦ hdeg' _ _ _
      _ = k * r h := by simp
end Schmidt
end
-- RothLemma
section
namespace Schmidt
open MvPolynomial
noncomputable def rothOmega (m : ℕ) (ε : ℝ) : ℝ :=
  24 * (2 ^ m)⁻¹ * (ε / 12) ^ (2 ^ (m - 1))
lemma rothOmega_pos (m : ℕ) {ε : ℝ} (hε : 0 < ε) : 0 < rothOmega m ε := by
  unfold rothOmega
  positivity
lemma rothOmega_one (ε : ℝ) : rothOmega 1 ε = ε := by
  unfold rothOmega
  norm_num
  ring
lemma rothOmega_sq (m : ℕ) [NeZero m] (ε : ℝ) :
    rothOmega m (ε ^ 2 / 12) = 2 * rothOmega (m + 1) ε := by
  unfold rothOmega
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  simp only [Nat.add_sub_cancel]
  have h1 : (ε ^ 2 / 12 / 12) ^ 2 ^ n = (ε / 12) ^ 2 ^ (n + 1) := by
    have : ε ^ 2 / 12 / 12 = (ε / 12) ^ 2 := by ring
    rw [this, ← pow_mul, ← pow_succ']
  rw [h1, pow_succ 2 (n + 1)]
  field_simp
lemma rothOmega_le (m : ℕ) (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    rothOmega m ε ≤ ε ^ 2 / 24 := by
  unfold rothOmega
  have h0 : 0 ≤ ε / 12 := by positivity
  have h1 : ε / 12 ≤ 1 := by linarith
  have h2 : (ε / 12) ^ 2 ^ (m - 1) ≤ (ε / 12) ^ 2 :=
    pow_le_pow_of_le_one h0 h1 (by
      have : 2 ^ 1 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this)
  have h3 : ((2 : ℝ) ^ m)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (2 : ℝ) ^ 2 ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    norm_num at this ⊢
    linarith
  calc 24 * ((2 : ℝ) ^ m)⁻¹ * (ε / 12) ^ 2 ^ (m - 1) ≤ 24 * (1 / 4) * (ε / 12) ^ 2 := by
        gcongr
    _ = ε ^ 2 / 24 := by ring
noncomputable def rothWeight {σ : Type*} [Fintype σ] (r : σ → ℕ) (j : σ →₀ ℕ) : ℝ :=
  ∑ h, (j h : ℝ) / r h
lemma rothWeight_nonneg {σ : Type*} [Fintype σ] (r : σ → ℕ) (j : σ →₀ ℕ) :
    0 ≤ rothWeight r j :=
  Finset.sum_nonneg fun _ _ ↦ by positivity
lemma rothWeight_add {σ : Type*} [Fintype σ] (r : σ → ℕ) (a b : σ →₀ ℕ) :
    rothWeight r (a + b) = rothWeight r a + rothWeight r b := by
  simp only [rothWeight, Finsupp.add_apply, Nat.cast_add, add_div, Finset.sum_add_distrib]
lemma rothWeight_single {σ : Type*} [Fintype σ] [DecidableEq σ] (r : σ → ℕ) (v : σ) (n : ℕ) :
    rothWeight r (Finsupp.single v n) = n / r v := by
  simp only [rothWeight, Finsupp.single_apply]
  rw [Finset.sum_eq_single v (fun b _ hb ↦ by simp [Ne.symm hb]) (by simp)]
  simp
lemma rothWeight_mul {σ : Type*} [Fintype σ] (r : σ → ℕ) (k : ℕ) (j : σ →₀ ℕ) :
    rothWeight (fun h ↦ k * r h) j = rothWeight r j / k := by
  simp only [rothWeight, Nat.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [div_div, mul_comm (r h : ℝ)]
def IndexGE {σ : Type*} [Fintype σ] (r : σ → ℕ) (α : σ → ℚ) (P : MvPolynomial σ ℚ)
    (θ : ℝ) : Prop :=
  ∀ j : σ →₀ ℕ, rothWeight r j < θ → MvPolynomial.eval α (hasseDeriv j P) = 0
section Index
variable {σ : Type*} [Fintype σ] {r : σ → ℕ} {α : σ → ℚ}
lemma eval_hasseDeriv_eq_coeff (P : MvPolynomial σ ℚ) (j : σ →₀ ℕ) :
    MvPolynomial.eval α (hasseDeriv j P) = (aeval (fun v ↦ C (α v) + X v) P).coeff j :=
  (coeff_aeval_C_add_X α j P).symm
lemma IndexGE.mono {P : MvPolynomial σ ℚ} {θ θ' : ℝ} (hP : IndexGE r α P θ) (h : θ' ≤ θ) :
    IndexGE r α P θ' :=
  fun j hj ↦ hP j (hj.trans_le h)
lemma indexGE_of_nonpos (P : MvPolynomial σ ℚ) {θ : ℝ} (hθ : θ ≤ 0) : IndexGE r α P θ :=
  fun j hj ↦ absurd (hj.trans_le hθ) (not_lt.mpr (rothWeight_nonneg r j))
lemma IndexGE.le {P : MvPolynomial σ ℚ} {θ : ℝ} (hP : IndexGE r α P θ) {j : σ →₀ ℕ}
    (hj : MvPolynomial.eval α (hasseDeriv j P) ≠ 0) : θ ≤ rothWeight r j := by
  by_contra h
  exact hj (hP j (not_le.mp h))
lemma IndexGE.add {P Q : MvPolynomial σ ℚ} {θ : ℝ} (hP : IndexGE r α P θ)
    (hQ : IndexGE r α Q θ) : IndexGE r α (P + Q) θ := fun j hj ↦ by
  rw [hasseDeriv_add, map_add, hP j hj, hQ j hj, add_zero]
lemma IndexGE.smul {P : MvPolynomial σ ℚ} {θ : ℝ} (hP : IndexGE r α P θ) (c : ℚ) :
    IndexGE r α (c • P) θ := fun j hj ↦ by
  rw [hasseDeriv_smul, smul_eval, hP j hj, mul_zero]
lemma IndexGE.sum {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial σ ℚ} {θ : ℝ}
    (hP : ∀ i ∈ s, IndexGE r α (P i) θ) : IndexGE r α (∑ i ∈ s, P i) θ := by
  induction s using Finset.cons_induction with
  | empty => exact fun j _ ↦ by simp [hasseDeriv_zero_right]
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    exact (hP a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hP i (Finset.mem_cons_of_mem hi))
lemma IndexGE.hasseDeriv {P : MvPolynomial σ ℚ} {θ : ℝ} (hP : IndexGE r α P θ)
    (i : σ →₀ ℕ) : IndexGE r α (Schmidt.hasseDeriv i P) (θ - rothWeight r i) := by
  intro j hj
  rw [hasseDeriv_hasseDeriv, map_mul, hP (i + j) (by rw [rothWeight_add]; linarith), mul_zero]
lemma IndexGE.mul {P Q : MvPolynomial σ ℚ} {θ θ' : ℝ} (hP : IndexGE r α P θ)
    (hQ : IndexGE r α Q θ') : IndexGE r α (P * Q) (θ + θ') := by
  classical
  intro j hj
  rw [eval_hasseDeriv_eq_coeff, map_mul, coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hw : rothWeight r x.1 + rothWeight r x.2 = rothWeight r j := by
    rw [← rothWeight_add, hx]
  by_cases h1 : rothWeight r x.1 < θ
  · rw [← eval_hasseDeriv_eq_coeff, hP _ h1, zero_mul]
  · rw [← eval_hasseDeriv_eq_coeff (P := Q), hQ _ (by linarith), mul_zero]
lemma IndexGE.prod {ι : Type*} (s : Finset ι) {P : ι → MvPolynomial σ ℚ} {θ : ι → ℝ}
    (hP : ∀ i ∈ s, IndexGE r α (P i) (θ i)) :
    IndexGE r α (∏ i ∈ s, P i) (∑ i ∈ s, θ i) := by
  induction s using Finset.cons_induction with
  | empty => exact indexGE_of_nonpos _ (by simp)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (hP a (Finset.mem_cons_self a s)).mul
      (ih fun i hi ↦ hP i (Finset.mem_cons_of_mem hi))
lemma IndexGE.det {k : ℕ} {M : Matrix (Fin k) (Fin k) (MvPolynomial σ ℚ)} {θ : Fin k → ℝ}
    (hM : ∀ i j, IndexGE r α (M i j) (θ j)) : IndexGE r α M.det (∑ j, θ j) := by
  rw [Matrix.det_apply]
  refine IndexGE.sum _ fun τ _ ↦ ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℚ]
  exact (IndexGE.prod _ fun i _ ↦ hM (τ i) i).smul _
lemma exists_indexGE (P : MvPolynomial σ ℚ) (hP : P ≠ 0) :
    ∃ j : σ →₀ ℕ, MvPolynomial.eval α (Schmidt.hasseDeriv j P) ≠ 0 ∧
      IndexGE r α P (rothWeight r j) := by
  classical
  have hT : (aeval (fun v ↦ C (α v) + X v) P : MvPolynomial σ ℚ) ≠ 0 := by
    intro h0
    apply hP
    have : aeval (fun v ↦ C (-α v) + X v) (aeval (fun v ↦ C (α v) + X v) P) = P := by
      rw [comp_aeval_apply]
      conv_rhs => rw [← aeval_X_left_apply P]
      refine congrArg (fun f ↦ aeval f P) (funext fun v ↦ ?_)
      simp only [map_add, aeval_C, aeval_X, algebraMap_eq, map_neg]
      ring
    rw [← this, h0, map_zero]
  obtain ⟨d, hd⟩ := ne_zero_iff.mp hT
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (aeval (fun v ↦ C (α v) + X v) P).support
    (rothWeight r) ⟨d, mem_support_iff.mpr hd⟩
  refine ⟨j, ?_, fun j' hj' ↦ ?_⟩
  · rw [eval_hasseDeriv_eq_coeff]
    exact mem_support_iff.mp hj
  · rw [eval_hasseDeriv_eq_coeff]
    by_contra h
    exact absurd (hmin j' (mem_support_iff.mpr h)) (not_le.mpr hj')
lemma exists_hasseDeriv_mul_ne_zero (hr : ∀ h, 0 < r h) {P Q : MvPolynomial σ ℚ}
    {a b : σ →₀ ℕ} (ha : MvPolynomial.eval α (Schmidt.hasseDeriv a P) ≠ 0)
    (hb : MvPolynomial.eval α (Schmidt.hasseDeriv b Q) ≠ 0) :
    ∃ c : σ →₀ ℕ, rothWeight r c ≤ rothWeight r a + rothWeight r b ∧
      MvPolynomial.eval α (Schmidt.hasseDeriv c (P * Q)) ≠ 0 := by
  classical
  set L : ℕ := ∏ h, r h with hLdef
  have hL : 0 < L := Finset.prod_pos fun h _ ↦ hr h
  set w : σ → ℕ := fun h ↦ L / r h with hwdef
  have hdvd : ∀ h, r h ∣ L := fun h ↦ Finset.dvd_prod_of_mem r (Finset.mem_univ h)
  have hw : ∀ j : σ →₀ ℕ, ((Finsupp.weight w j : ℕ) : ℝ) = L * rothWeight r j := by
    intro j
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Nat.cast_sum, rothWeight,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [smul_eq_mul, Nat.cast_mul, Nat.cast_div (hdvd h) (by exact_mod_cast (hr h).ne')]
    ring
  set f : MvPowerSeries σ ℚ :=
    ((aeval (fun v ↦ C (α v) + X v) P : MvPolynomial σ ℚ) : MvPowerSeries σ ℚ) with hf
  set g : MvPowerSeries σ ℚ :=
    ((aeval (fun v ↦ C (α v) + X v) Q : MvPolynomial σ ℚ) : MvPowerSeries σ ℚ) with hg
  have hfa : MvPowerSeries.coeff a f ≠ 0 := by
    rw [hf, coeff_coe, ← eval_hasseDeriv_eq_coeff]
    exact ha
  have hgb : MvPowerSeries.coeff b g ≠ 0 := by
    rw [hg, coeff_coe, ← eval_hasseDeriv_eq_coeff]
    exact hb
  have hfg : f * g =
      ((aeval (fun v ↦ C (α v) + X v) (P * Q) : MvPolynomial σ ℚ) : MvPowerSeries σ ℚ) := by
    rw [map_mul, coe_mul]
  have hle : (f * g).weightedOrder w ≤ ((Finsupp.weight w a + Finsupp.weight w b : ℕ) : ℕ∞) := by
    rw [MvPowerSeries.weightedOrder_mul]
    push_cast
    exact add_le_add (MvPowerSeries.weightedOrder_le w hfa) (MvPowerSeries.weightedOrder_le w hgb)
  have hfin : (((f * g).weightedOrder w).toNat : ℕ∞) = (f * g).weightedOrder w :=
    ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) hle)
  obtain ⟨c, hc, hcw⟩ := MvPowerSeries.exists_coeff_ne_zero_and_weightedOrder w hfin
  refine ⟨c, ?_, ?_⟩
  · have h1 : Finsupp.weight w c ≤ Finsupp.weight w a + Finsupp.weight w b := by
      rw [← hcw] at hle
      exact_mod_cast hle
    have h2 : ((Finsupp.weight w c : ℕ) : ℝ) ≤
        (Finsupp.weight w a : ℕ) + (Finsupp.weight w b : ℕ) := by
      exact_mod_cast h1
    rw [hw, hw, hw, ← mul_add] at h2
    exact le_of_mul_le_mul_left h2 (by exact_mod_cast hL)
  · rw [eval_hasseDeriv_eq_coeff, ← coeff_coe, ← hfg]
    exact hc
omit [Fintype σ] in
lemma eval_hasseDeriv_rename {τ : Type*} {f : τ → σ} (hf : Function.Injective f)
    (j : τ →₀ ℕ) (P : MvPolynomial τ ℚ) :
    MvPolynomial.eval α (Schmidt.hasseDeriv (j.mapDomain f) (rename f P)) =
      MvPolynomial.eval (α ∘ f) (Schmidt.hasseDeriv j P) := by
  rw [hasseDeriv_rename hf, eval_rename]
lemma rothWeight_mapDomain {τ : Type*} [Fintype τ] {f : τ → σ} (_hf : Function.Injective f)
    (j : τ →₀ ℕ) : rothWeight r (j.mapDomain f) = rothWeight (r ∘ f) j := by
  classical
  have h1 : rothWeight r (j.mapDomain f) = (j.mapDomain f).sum fun h n ↦ (n : ℝ) / r h := by
    rw [rothWeight, Finsupp.sum_fintype _ _ (by simp)]
  have h2 : rothWeight (r ∘ f) j = j.sum fun h n ↦ (n : ℝ) / r (f h) := by
    rw [rothWeight, Finsupp.sum_fintype _ _ (by simp)]
    rfl
  rw [h1, h2, Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
end Index
section ToPoly
variable {R : Type*} [CommRing R]
noncomputable def toPoly (P : MvPolynomial (Fin 1) R) : Polynomial R :=
  aeval (fun _ ↦ Polynomial.X) P
lemma single_zero_apply_eq (e : Fin 1 →₀ ℕ) : Finsupp.single 0 (e 0) = e := by
  refine Finsupp.ext fun i ↦ ?_
  rw [Subsingleton.elim i 0, Finsupp.single_eq_same]
lemma toPoly_monomial (e : Fin 1 →₀ ℕ) (c : R) :
    toPoly (monomial e c) = Polynomial.monomial (e 0) c := by
  rw [toPoly, aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_one,
    Polynomial.algebraMap_apply, Polynomial.C_mul_X_pow_eq_monomial]
  rfl
lemma coeff_toPoly (P : MvPolynomial (Fin 1) R) (n : ℕ) :
    (toPoly P).coeff n = P.coeff (Finsupp.single 0 n) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial e c =>
    rw [toPoly_monomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases h : e 0 = n
    · rw [if_pos h, if_pos (by rw [← h, single_zero_apply_eq])]
    · rw [if_neg h, if_neg (by rintro rfl; simp at h)]
  | add p q hp hq =>
    rw [toPoly, map_add, Polynomial.coeff_add]
    exact congrArg₂ (· + ·) hp hq
lemma toPoly_injective : Function.Injective (toPoly (R := R)) := by
  intro P Q h
  ext e
  rw [← single_zero_apply_eq e, ← coeff_toPoly, ← coeff_toPoly, h]
lemma eval_toPoly (x : R) (P : MvPolynomial (Fin 1) R) :
    (toPoly P).eval x = MvPolynomial.eval (fun _ ↦ x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [toPoly]
  | add p q hp hq => simp only [toPoly, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [toPoly, map_mul, aeval_X, Polynomial.eval_mul, Polynomial.eval_X, eval_X] at hp ⊢
    rw [hp]
lemma hasseDeriv_toPoly (i : ℕ) (P : MvPolynomial (Fin 1) R) :
    Polynomial.hasseDeriv i (toPoly P) = toPoly (hasseDeriv (Finsupp.single 0 i) P) := by
  ext n
  rw [Polynomial.hasseDeriv_coeff, coeff_toPoly, coeff_toPoly, coeff_hasseDeriv,
    Finsupp.prod_single_index (by simp), Finsupp.single_add, nsmul_eq_mul]
  simp
lemma map_toPoly {S : Type*} [CommRing S] (f : R →+* S) (P : MvPolynomial (Fin 1) R) :
    (toPoly P).map f = toPoly (map f P) := by
  ext n
  rw [Polynomial.coeff_map, coeff_toPoly, coeff_toPoly, coeff_map]
end ToPoly
lemma isPrimitive_C_mul_X_sub_C {p q : ℤ} (hpq : IsCoprime p q) :
    (Polynomial.C q * Polynomial.X - Polynomial.C p).IsPrimitive := by
  intro c hc
  rw [Polynomial.C_dvd_iff_dvd_coeff] at hc
  have h1 := hc 1
  have h0 := hc 0
  simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
    Polynomial.coeff_C, Polynomial.coeff_X_zero, mul_zero, zero_sub,
    dvd_neg, one_ne_zero, ite_false, sub_zero] at h1 h0
  exact hpq.isUnit_of_dvd' h0 h1
lemma pow_le_height_of_dvd (f : MvPolynomial (Fin 1) ℤ) (hf : f ≠ 0) (p : ℤ) (q : ℕ)
    (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) (l : ℕ)
    (hdvd : (Polynomial.X - Polynomial.C ((p : ℚ) / q)) ^ l ∣
      (toPoly f).map (Int.castRingHom ℚ)) :
    q ^ l ≤ height f := by
  classical
  set g := toPoly f with hg
  have hg0 : g ≠ 0 := fun h0 ↦ hf (toPoly_injective (by rw [← hg, h0]; simp [toPoly]))
  have hprim : ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ l).IsPrimitive := by
    induction l with
    | zero => simp [Polynomial.isPrimitive_one]
    | succ l ih =>
      rw [pow_succ]
      exact (ih (dvd_trans (pow_dvd_pow _ (Nat.le_succ l)) hdvd)).mul
        (isPrimitive_C_mul_X_sub_C hpq)
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd : (Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ l ∣ g := by
    rw [Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ hprim]
    have e : ((Polynomial.C (q : ℤ) * Polynomial.X - Polynomial.C p) ^ l).map
        (Int.castRingHom ℚ) =
        Polynomial.C ((q : ℚ) ^ l) * (Polynomial.X - Polynomial.C ((p : ℚ) / q)) ^ l := by
      rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_C, Polynomial.map_X, Polynomial.C_pow, ← mul_pow]
      congr 1
      rw [mul_sub, ← Polynomial.C_mul]
      congr 2
      simp only [eq_intCast]
      field_simp
    rw [e]
    exact ((Polynomial.isUnit_C.mpr (pow_ne_zero _ hq0).isUnit).mul_left_dvd).mpr hdvd
  obtain ⟨h, hh⟩ := hd
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hh
    exact hg0 hh
  have hlc : g.leadingCoeff = (q : ℤ) ^ l * h.leadingCoeff := by
    rw [hh, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_pow]
    congr 2
    rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.leadingCoeff_add_of_degree_lt']
    · rw [Polynomial.leadingCoeff_C_mul_X]
    · rw [Polynomial.degree_C_mul_X (by exact_mod_cast hq.ne')]
      exact (Polynomial.degree_C_le).trans_lt (by norm_num)
  have hdvd' : (q : ℤ) ^ l ∣ g.leadingCoeff := ⟨_, hlc⟩
  have hlc0 : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
  have h1 : q ^ l ≤ g.leadingCoeff.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr hdvd'
    rw [Int.natAbs_pow, Int.natAbs_natCast] at this
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr hlc0) this
  have h2 : g.leadingCoeff.natAbs ≤ height f := by
    rw [Polynomial.leadingCoeff, hg, coeff_toPoly]
    have hmem : Finsupp.single 0 (toPoly f).natDegree ∈ f.support := by
      rw [mem_support_iff, ← coeff_toPoly]
      exact hlc0
    exact Finset.le_sup (f := fun j ↦ (f.coeff j).natAbs) hmem
  exact h1.trans h2
def RothStatement (m : ℕ) [NeZero m] : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∀ r : Fin m → ℕ, (∀ h, 0 < r h) →
    (∀ h h' : Fin m, (h : ℕ) + 1 = h' → (r h' : ℝ) ≤ rothOmega m ε * r h) →
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ (p : Fin m → ℤ) (q : Fin m → ℕ), (∀ h, 0 < q h) →
    (∀ h, IsCoprime (p h) (q h : ℤ)) →
    (∀ h, (q 0 : ℝ) ^ (γ * r 0) ≤ (q h : ℝ) ^ (r h : ℝ)) →
    (∀ h, (2 : ℝ) ^ (3 * m) ≤ (q h : ℝ) ^ (rothOmega m ε * γ)) →
    ∀ P : MvPolynomial (Fin m) ℤ, P ≠ 0 → (∀ h, P.degreeOf h ≤ r h) →
    (height P : ℝ) ≤ (q 0 : ℝ) ^ (rothOmega m ε * γ * r 0) →
    ∃ j : Fin m →₀ ℕ, rothWeight r j ≤ ε ∧
      MvPolynomial.eval (fun h ↦ (p h : ℚ) / q h) (map (Int.castRingHom ℚ) (hasseDeriv j P)) ≠ 0
theorem rothStatement_one : RothStatement 1 := by
  intro ε hε hε1 r hr hω γ hγ hγ1 p q hq hpq h104 h105 P hP hdeg hheight
  classical
  rw [rothOmega_one] at h105 hheight
  set α : ℚ := (p 0 : ℚ) / q 0 with hα
  set g := (toPoly P).map (Int.castRingHom ℚ) with hg
  have hg0 : g ≠ 0 := by
    rw [hg, map_toPoly]
    intro h0
    apply hP
    have h1 : map (Int.castRingHom ℚ) P = 0 := toPoly_injective (by rw [h0]; simp [toPoly])
    exact map_injective (Int.castRingHom ℚ) Int.cast_injective (by rw [h1, map_zero])
  set l := g.rootMultiplicity α with hl
  have hdvd : (Polynomial.X - Polynomial.C α) ^ l ∣ g :=
    (Polynomial.le_rootMultiplicity_iff hg0).mp le_rfl
  have hne : (Polynomial.hasseDeriv l g).eval α ≠ 0 := by
    intro h0
    have : l + 1 ≤ g.rootMultiplicity α := by
      rw [Polynomial.le_rootMultiplicity_iff hg0, Polynomial.X_sub_C_pow_dvd_iff,
        ← Polynomial.taylor_apply, Polynomial.X_pow_dvd_iff]
      intro d hd
      rw [Polynomial.taylor_coeff]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd | rfl
      · have h1 := hdvd
        rw [Polynomial.X_sub_C_pow_dvd_iff, ← Polynomial.taylor_apply,
          Polynomial.X_pow_dvd_iff] at h1
        have := h1 d hd
        rwa [Polynomial.taylor_coeff] at this
      · exact h0
    omega
  have hql := pow_le_height_of_dvd P hP (p 0) (q 0) (hq 0) (hpq 0) l hdvd
  have hq1 : (1 : ℝ) < q 0 := by
    have h1 : (1 : ℝ) ≤ q 0 := by exact_mod_cast hq 0
    rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · have := h105 0
      rw [← h1, Real.one_rpow] at this
      norm_num at this
  have hl' : (l : ℝ) ≤ ε * r 0 := by
    have h2 : (q 0 : ℝ) ^ (l : ℝ) ≤ (q 0 : ℝ) ^ (ε * γ * r 0) := by
      rw [Real.rpow_natCast]
      calc (q 0 : ℝ) ^ l = ((q 0 ^ l : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ height P := by exact_mod_cast hql
        _ ≤ _ := hheight
    have h3 := (Real.rpow_le_rpow_left_iff hq1).mp h2
    have h4 : ε * γ * r 0 ≤ ε * r 0 := by
      have : (0 : ℝ) ≤ r 0 := by positivity
      nlinarith
    linarith
  refine ⟨Finsupp.single 0 l, ?_, ?_⟩
  · rw [rothWeight_single, div_le_iff₀ (by exact_mod_cast hr 0)]
    exact hl'
  · have hpt : (fun h : Fin 1 ↦ (p h : ℚ) / q h) = fun _ ↦ α := by
      funext h
      rw [Subsingleton.elim h 0]
    rw [hpt, map_hasseDeriv, ← eval_toPoly, ← hasseDeriv_toPoly, ← map_toPoly]
    exact hne
lemma roth_r_le {m : ℕ} {ω : ℝ} (_hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (r : Fin m → ℕ)
    (hω : ∀ h h' : Fin m, (h : ℕ) + 1 = h' → (r h' : ℝ) ≤ ω * r h) :
    ∀ h h' : Fin m, h < h' → (r h' : ℝ) ≤ ω * r h := by
  intro h h' hh
  obtain ⟨n, hn⟩ : ∃ n, (h' : ℕ) = h + 1 + n := ⟨h' - (h + 1), by omega⟩
  induction n generalizing h' with
  | zero => exact hω h h' (by omega)
  | succ n ihn =>
    have hlt : (h : ℕ) + 1 + n < m := by omega
    set h'' : Fin m := ⟨h + 1 + n, hlt⟩
    have h1 := ihn h'' (by simp only [h'', Fin.lt_def]; omega) rfl
    have h2 := hω h'' h' (by simp [h'']; omega)
    have h3 : (0 : ℝ) ≤ r h'' := by positivity
    nlinarith
lemma roth_final_ineq {ε θ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (k r : ℕ) (hk : 0 < k)
    (hkr : k ≤ r + 1) (hr : 0 < r)
    (h : ∑ i ∈ Finset.range k, max (θ - i / r) 0 < k * ε ^ 2 / 4) : θ < ε := by
  by_contra hθ
  push Not at hθ
  have hθ0 : 0 < θ := hε.trans_le hθ
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (θ - i / r) = n * θ - (n * (n - 1 : ℝ) / 2) / r := by
    intro n
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_div]
    congr 2
    have := Finset.sum_range_id_mul_two n
    have h2 : ((∑ i ∈ Finset.range n, i : ℕ) : ℝ) * 2 = n * ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast this
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · rw [Nat.cast_sub hn] at h2
      push_cast at h2
      linarith
  by_cases hI : (k - 1 : ℝ) / r < θ
  ·
    have h1 : ∑ i ∈ Finset.range k, (θ - i / r) ≤ ∑ i ∈ Finset.range k, max (θ - i / r) 0 :=
      Finset.sum_le_sum fun i _ ↦ le_max_left _ _
    rw [hsum] at h1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have h2 : (k : ℝ) * θ - k * (k - 1) / 2 / r < k * ε ^ 2 / 4 := by linarith
    have h3 : θ - (k - 1) / 2 / r < ε ^ 2 / 4 := by
      have : (k : ℝ) * (θ - (k - 1) / 2 / r) < k * (ε ^ 2 / 4) := by
        have e : (k : ℝ) * (θ - (k - 1) / 2 / r) = k * θ - k * (k - 1) / 2 / r := by ring
        rw [e]; linarith
      exact lt_of_mul_lt_mul_left this hk'.le
    have h4 : (k - 1 : ℝ) / 2 / r = (k - 1) / r / 2 := by ring
    rw [h4] at h3
    nlinarith
  ·
    push Not at hI
    set N := ⌊θ * r⌋₊ with hN
    have hN1 : (N : ℝ) ≤ θ * r := Nat.floor_le (by positivity)
    have hN2 : θ * r < N + 1 := Nat.lt_floor_add_one _
    have hNk : N + 1 ≤ k := by
      have : (N : ℝ) ≤ k - 1 := by
        calc (N : ℝ) ≤ θ * r := hN1
          _ ≤ (k - 1) / r * r := by gcongr
          _ = k - 1 := by field_simp
      have : (N : ℝ) + 1 ≤ k := by linarith
      exact_mod_cast this
    have h1 : ∑ i ∈ Finset.range (N + 1), (θ - i / r) ≤
        ∑ i ∈ Finset.range k, max (θ - i / r) 0 := by
      calc ∑ i ∈ Finset.range (N + 1), (θ - i / r)
          ≤ ∑ i ∈ Finset.range (N + 1), max (θ - i / r) 0 :=
            Finset.sum_le_sum fun i _ ↦ le_max_left _ _
        _ ≤ ∑ i ∈ Finset.range k, max (θ - i / r) 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hNk)
              fun _ _ _ ↦ le_max_right _ _
    rw [hsum] at h1
    push_cast at h1
    have h2 : θ * r * θ / 2 ≤ (N + 1) * θ - (N + 1) * N / 2 / r := by
      have e : (N + 1 : ℝ) * θ - (N + 1) * N / 2 / r = (N + 1) * (θ - N / r / 2) := by ring
      rw [e]
      have h3 : (N : ℝ) / r ≤ θ := by rw [div_le_iff₀ hr']; linarith
      have h4 : θ / 2 ≤ θ - N / r / 2 := by linarith
      calc θ * r * θ / 2 = θ * r * (θ / 2) := by ring
        _ ≤ (N + 1) * (θ - N / r / 2) := by
          apply mul_le_mul hN2.le h4 (by positivity) (by positivity)
    have hkr' : (k : ℝ) ≤ 2 * r := by
      have : (k : ℝ) ≤ r + 1 := by exact_mod_cast hkr
      have : (1 : ℝ) ≤ r := by exact_mod_cast hr
      linarith
    have h5 : θ * r * θ / 2 < 2 * r * ε ^ 2 / 4 := by
      have : (k : ℝ) * ε ^ 2 / 4 ≤ 2 * r * ε ^ 2 / 4 := by gcongr
      have e : ((N : ℝ) + 1) * θ - (N + 1) * (N + 1 - 1) / 2 / r =
          (N + 1) * θ - (N + 1) * N / 2 / r := by ring
      linarith
    have h6 : θ * θ < ε * ε := by
      have : r * (θ * θ) < r * (ε * ε) := by nlinarith
      exact lt_of_mul_lt_mul_left this hr'.le
    nlinarith
theorem rothStatement_succ (m : ℕ) [NeZero m] (h1 : RothStatement 1) (ih : RothStatement m) :
    RothStatement (m + 1) := by
  intro ε hε hε1 r hr hω γ hγ hγ1 p q hq hpq h104 h105 P hP hdeg hheight
  classical
  set ω := rothOmega (m + 1) ε with hωdef
  set α : Fin (m + 1) → ℚ := fun h ↦ (p h : ℚ) / q h with hα
  set F := map (Int.castRingHom ℚ) P with hF
  have hF0 : F ≠ 0 := fun h0 ↦ hP (map_injective _ Int.cast_injective (by rw [← hF, h0, map_zero]))
  have hm2 : 2 ≤ m + 1 := by have := NeZero.ne m; omega
  have hε1' : ε < 1 := by linarith
  have hω0 : 0 < ω := rothOmega_pos _ hε
  have hωε : ω ≤ ε ^ 2 / 24 := rothOmega_le (m + 1) hm2 hε hε1'
  have hω1 : ω ≤ 1 := by nlinarith
  have hq1 : ∀ h, (1 : ℝ) ≤ q h := fun h ↦ by exact_mod_cast hq h
  have hrpos : ∀ h, (0 : ℝ) < r h := fun h ↦ by exact_mod_cast hr h
  have hrdec := roth_r_le hω0.le hω1 r hω
  have hr0 : ∀ h, r h ≤ r 0 := fun h ↦ by
    by_cases h0 : h = 0
    · rw [h0]
    · have h3 := hrdec 0 h (Fin.pos_iff_ne_zero.mpr h0)
      have : (r h : ℝ) ≤ r 0 := h3.trans (by nlinarith [hrpos 0])
      exact_mod_cast this
  obtain ⟨j₀, hj₀, hθ⟩ := exists_indexGE (r := r) (α := α) F hF0
  refine ⟨j₀, ?_, by rwa [map_hasseDeriv]⟩
  set θ := rothWeight r j₀ with hθdef
  set rl := r (Fin.last m) with hrl
  obtain ⟨k, D, E, hk0, hkr, hDlast, hDdeg, hE, V, U, hV, hU, hW⟩ :=
    exists_wronskian m P hP rl (hdeg _)
  set W := (Matrix.of fun i j ↦ hasseDeriv (D i + Finsupp.single (Fin.last m) (E j)) P).det
    with hWdef
  obtain ⟨V', U', hV', hU', hWVU, hVH, hUH, hVdeg, hUdeg⟩ :=
    exists_int_factorization m W V U hV hU hW
  obtain ⟨hWH, hWdeg⟩ := height_det_hasseDeriv_le m P r hdeg hr0 k hkr
    (fun i j ↦ D i + Finsupp.single (Fin.last m) (E j))
  have h10B : ∃ c, rothWeight r c ≤ k * ε ^ 2 / 6 ∧
      MvPolynomial.eval α (hasseDeriv c (map (Int.castRingHom ℚ) W)) ≠ 0 := by
    have hq0 : (0 : ℝ) < q 0 := by linarith [hq1 0]
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
    have h2q : (2 : ℝ) ^ (3 * (m + 1) * r 0) ≤ (q 0 : ℝ) ^ (ω * γ * r 0) := by
      rw [pow_mul, Real.rpow_mul hq0.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) (h105 0) _
    have hPq : (2 : ℝ) ^ (3 * (m + 1) * r 0) * height P ≤ (q 0 : ℝ) ^ (2 * ω * γ * r 0) := by
      calc (2 : ℝ) ^ (3 * (m + 1) * r 0) * height P
          ≤ (q 0 : ℝ) ^ (ω * γ * r 0) * (q 0 : ℝ) ^ (ω * γ * r 0) :=
            mul_le_mul h2q hheight (by positivity) (by positivity)
        _ = (q 0 : ℝ) ^ (2 * ω * γ * r 0) := by
            rw [← Real.rpow_add hq0]
            ring_nf
    have hWq : (height W : ℝ) ≤ (q 0 : ℝ) ^ (2 * ω * γ * r 0 * k) := by
      calc (height W : ℝ) ≤ (((2 ^ (3 * (m + 1) * r 0) * height P) ^ k : ℕ) : ℝ) := by
            exact_mod_cast hWH
        _ = ((2 : ℝ) ^ (3 * (m + 1) * r 0) * height P) ^ k := by push_cast; rfl
        _ ≤ ((q 0 : ℝ) ^ (2 * ω * γ * r 0)) ^ k := pow_le_pow_left₀ (by positivity) hPq k
        _ = (q 0 : ℝ) ^ (2 * ω * γ * r 0 * k) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    have hε' : 0 < ε ^ 2 / 12 := by positivity
    have hε1'' : ε ^ 2 / 12 < 1 / 12 := by nlinarith
    have hω' : rothOmega m (ε ^ 2 / 12) = 2 * ω := rothOmega_sq m ε
    obtain ⟨j', hj'w, hj'ne⟩ := ih (ε ^ 2 / 12) hε' hε1'' (fun h ↦ k * r (Fin.castSucc h))
      (fun h ↦ Nat.mul_pos hk0 (hr _))
      (fun h h' hh ↦ by
        rw [hω']
        have := hω (Fin.castSucc h) (Fin.castSucc h') (by simpa using hh)
        push_cast
        nlinarith)
      γ hγ hγ1 (fun h ↦ p (Fin.castSucc h)) (fun h ↦ q (Fin.castSucc h)) (fun h ↦ hq _)
      (fun h ↦ hpq _)
      (fun h ↦ by
        have := h104 (Fin.castSucc h)
        simp only [Fin.castSucc_zero] at this ⊢
        convert! pow_le_pow_left₀ (by positivity) this k using 1
        · rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
          push_cast
          ring_nf
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          push_cast
          ring_nf)
      (fun h ↦ by
        rw [hω']
        calc (2 : ℝ) ^ (3 * m) ≤ 2 ^ (3 * (m + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (q (Fin.castSucc h) : ℝ) ^ (ω * γ) := h105 _
          _ ≤ (q (Fin.castSucc h) : ℝ) ^ (2 * ω * γ) :=
              Real.rpow_le_rpow_of_exponent_le (hq1 _) (by nlinarith))
      V' hV' (fun h ↦ (hVdeg h).trans (hWdeg _))
      (by
        simp only [Fin.castSucc_zero]
        rw [hω']
        calc (height V' : ℝ) ≤ height W := by exact_mod_cast hVH
          _ ≤ _ := hWq
          _ = _ := by push_cast; ring_nf)
    obtain ⟨j'', hj''w, hj''ne⟩ := h1 (ε ^ 2 / 12) hε' hε1'' (fun _ ↦ k * rl)
      (fun _ ↦ Nat.mul_pos hk0 (hr _))
      (fun h h' hh ↦ by have := h'.2; omega)
      1 one_pos le_rfl (fun _ ↦ p (Fin.last m)) (fun _ ↦ q (Fin.last m)) (fun _ ↦ hq _)
      (fun _ ↦ hpq _) (fun _ ↦ by simp)
      (fun _ ↦ by
        simp only [rothOmega_one, mul_one]
        calc (2 : ℝ) ^ (3 * 1) ≤ 2 ^ (3 * (m + 1)) := pow_le_pow_right₀ (by norm_num) (by omega)
          _ ≤ (q (Fin.last m) : ℝ) ^ (ω * γ) := h105 _
          _ ≤ (q (Fin.last m) : ℝ) ^ (ε ^ 2 / 12) :=
              Real.rpow_le_rpow_of_exponent_le (hq1 _) (by nlinarith))
      U' hU' (fun h ↦ by
        have : h = 0 := Subsingleton.elim _ _
        subst this
        exact hUdeg.trans (hWdeg _))
      (by
        simp only [rothOmega_one, mul_one]
        have hql : (0 : ℝ) < q (Fin.last m) := by linarith [hq1 (Fin.last m)]
        calc (height U' : ℝ) ≤ height W := by exact_mod_cast hUH
          _ ≤ (q 0 : ℝ) ^ (2 * ω * γ * r 0 * k) := hWq
          _ = ((q 0 : ℝ) ^ (γ * r 0)) ^ (2 * ω * k) := by
              rw [← Real.rpow_mul hq0.le]
              ring_nf
          _ ≤ ((q (Fin.last m) : ℝ) ^ (rl : ℝ)) ^ (2 * ω * k) :=
              Real.rpow_le_rpow (by positivity) (h104 _) (by positivity)
          _ = (q (Fin.last m) : ℝ) ^ (2 * ω * (k * rl)) := by
              rw [← Real.rpow_mul hql.le]
              ring_nf
          _ ≤ (q (Fin.last m) : ℝ) ^ (ε ^ 2 / 12 * ((k * rl : ℕ) : ℝ)) := by
              refine Real.rpow_le_rpow_of_exponent_le (hq1 _) ?_
              push_cast
              have : (0 : ℝ) ≤ k * rl := by positivity
              nlinarith)
    have hWmap : map (Int.castRingHom ℚ) W = rename Fin.castSucc (map (Int.castRingHom ℚ) V') *
        rename (fun _ : Fin 1 ↦ Fin.last m) (map (Int.castRingHom ℚ) U') := by
      rw [hWVU, map_mul, map_rename, map_rename]
    have hinj1 : Function.Injective (fun _ : Fin 1 ↦ Fin.last m) := fun a b _ ↦
      Subsingleton.elim a b
    have hV1 : MvPolynomial.eval α (hasseDeriv (j'.mapDomain Fin.castSucc)
        (rename Fin.castSucc (map (Int.castRingHom ℚ) V'))) ≠ 0 := by
      rw [eval_hasseDeriv_rename (Fin.castSucc_injective m), ← map_hasseDeriv]
      exact hj'ne
    have hU1 : MvPolynomial.eval α (hasseDeriv (j''.mapDomain fun _ ↦ Fin.last m)
        (rename (fun _ : Fin 1 ↦ Fin.last m) (map (Int.castRingHom ℚ) U'))) ≠ 0 := by
      rw [eval_hasseDeriv_rename hinj1, ← map_hasseDeriv]
      exact hj''ne
    obtain ⟨c, hc, hcne⟩ := exists_hasseDeriv_mul_ne_zero hr hV1 hU1
    refine ⟨c, hc.trans ?_, by rwa [hWmap]⟩
    rw [rothWeight_mapDomain (Fin.castSucc_injective m), rothWeight_mapDomain hinj1]
    have e1 : rothWeight (r ∘ Fin.castSucc) j' =
        k * rothWeight (fun h ↦ k * r (Fin.castSucc h)) j' := by
      rw [rothWeight_mul]
      field_simp
      rfl
    have e2 : rothWeight (r ∘ fun _ : Fin 1 ↦ Fin.last m) j'' =
        k * rothWeight (fun _ ↦ k * rl) j'' := by
      rw [rothWeight_mul (fun _ ↦ rl)]
      field_simp
      rfl
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left (add_le_add hj'w hj''w) hk'.le
    linarith
  have hwt : ∀ i j : Fin k, rothWeight r (D i + Finsupp.single (Fin.last m) (E j)) ≤
      ε ^ 2 / 24 + j / rl := by
    intro i j
    have hrl : (0 : ℝ) < rl := hrpos _
    rw [rothWeight_add, rothWeight_single]
    have h3 : rothWeight r (D i) ≤ ω := by
      calc rothWeight r (D i) ≤ ∑ h, (D i h : ℝ) * (ω / rl) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            by_cases hh : h = Fin.last m
            · rw [hh, hDlast]
              simp
            · have h4 := hrdec h (Fin.last m) (Fin.lt_last_iff_ne_last.mpr hh)
              rw [div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              rw [inv_eq_one_div, div_le_div_iff₀ (hrpos h) hrl]
              linarith
        _ = ω / rl * (D i).degree := by
            rw [Finsupp.degree_eq_sum, ← Finset.sum_mul, mul_comm]
            push_cast
            rfl
        _ ≤ ω / rl * rl := by
            gcongr
            have := hDdeg i
            have : (i : ℕ) < k := i.2
            omega
        _ = ω := by field_simp
    have h5 : (E j : ℝ) / rl ≤ j / rl := by
      gcongr
      exact_mod_cast hE j
    linarith
  have hlow : IndexGE r α (map (Int.castRingHom ℚ) W)
      (∑ j : Fin k, max (θ - ε ^ 2 / 24 - j / rl) 0) := by
    rw [hWdef, RingHom.map_det]
    refine IndexGE.det fun i j ↦ ?_
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_hasseDeriv, ← hF]
    rcases le_total (θ - ε ^ 2 / 24 - j / rl) 0 with h0 | h0
    · rw [max_eq_right h0]
      exact indexGE_of_nonpos _ le_rfl
    · rw [max_eq_left h0]
      exact (hθ.hasseDeriv _).mono (by linarith [hwt i j])
  obtain ⟨c, hc, hcne⟩ := h10B
  have h2 := hlow.le hcne
  apply le_of_lt
  refine roth_final_ineq hε hε1' k rl hk0 hkr (hr _) ?_
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
  calc ∑ i ∈ Finset.range k, max (θ - i / rl) 0
      ≤ ∑ j : Fin k, (max (θ - ε ^ 2 / 24 - j / rl) 0 + ε ^ 2 / 24) := by
        rw [Finset.sum_range]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine max_le ?_ (by positivity)
        have := le_max_left (θ - ε ^ 2 / 24 - j / rl) 0
        linarith
    _ = ∑ j : Fin k, max (θ - ε ^ 2 / 24 - j / rl) 0 + k * (ε ^ 2 / 24) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ < k * ε ^ 2 / 4 := by nlinarith [sq_nonneg ε, mul_pos hk' (pow_pos hε 2)]
theorem roth_lemma (m : ℕ) [NeZero m] : RothStatement m := by
  have key : ∀ n : ℕ, RothStatement (n + 1) := by
    intro n
    induction n with
    | zero => exact rothStatement_one
    | succ n ih => exact rothStatement_succ (n + 1) rothStatement_one ih
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  exact key n
end Schmidt
end
-- GeneralizedRothLemma
section
namespace Schmidt
open MvPolynomial
section ZeroOn
variable {σ R : Type*} [CommSemiring R]
noncomputable def zeroOn (S : σ → Prop) [DecidablePred S] :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun v ↦ if S v then 0 else X v
variable (S : σ → Prop) [DecidablePred S]
lemma zeroOn_monomial (a : σ →₀ ℕ) (c : R) :
    zeroOn S (monomial a c) = if ∀ v ∈ a.support, ¬ S v then monomial a c else 0 := by
  classical
  rw [zeroOn, aeval_monomial, algebraMap_eq, Finsupp.prod]
  split_ifs with h
  · rw [monomial_eq, Finsupp.prod]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    simp [h v hv]
  · push Not at h
    obtain ⟨v, hv, hS⟩ := h
    rw [Finset.prod_eq_zero hv (by simp [hS, zero_pow (Finsupp.mem_support_iff.mp hv)]),
      mul_zero]
lemma coeff_zeroOn (a : σ →₀ ℕ) (H : MvPolynomial σ R) :
    (zeroOn S H).coeff a = if ∀ v ∈ a.support, ¬ S v then H.coeff a else 0 := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [zeroOn_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      split_ifs <;> simp_all
    · split_ifs <;> simp [coeff_monomial, hab]
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq]
    split_ifs <;> simp
lemma eval_zeroOn {A : Type*} [CommSemiring A] [Algebra R A] (y : σ → A)
    (H : MvPolynomial σ R) :
    aeval y (zeroOn S H) = aeval (fun v ↦ if S v then 0 else y v) H := by
  rw [zeroOn, comp_aeval_apply]
  congr 2
  funext v
  split_ifs <;> simp
lemma hasseDeriv_zeroOn {i : σ →₀ ℕ} (hi : ∀ v ∈ i.support, ¬ S v) (H : MvPolynomial σ R) :
    hasseDeriv i (zeroOn S H) = zeroOn S (hasseDeriv i H) := by
  classical
  ext k
  rw [coeff_hasseDeriv, coeff_zeroOn, coeff_zeroOn, coeff_hasseDeriv]
  have hiff : (∀ v ∈ (k + i).support, ¬ S v) ↔ ∀ v ∈ k.support, ¬ S v := by
    constructor
    · intro h v hv
      exact h v (Finsupp.mem_support_iff.mpr (by
        have := Finsupp.mem_support_iff.mp hv
        simp only [Finsupp.add_apply]
        omega))
    · intro h v hv
      by_cases hk : v ∈ k.support
      · exact h v hk
      · have hk0 : k v = 0 := Finsupp.notMem_support_iff.mp hk
        have : i v ≠ 0 := by
          have := Finsupp.mem_support_iff.mp hv
          simp only [Finsupp.add_apply] at this
          omega
        exact hi v (Finsupp.mem_support_iff.mpr this)
  by_cases hk : ∀ v ∈ k.support, ¬ S v
  · rw [if_pos (hiff.mpr hk), if_pos hk]
  · rw [if_neg (mt hiff.mp hk), if_neg hk, smul_zero]
lemma coeff_hasseDeriv_of_disjoint {κ a : σ →₀ ℕ} (h : ∀ v ∈ κ.support, a v = 0)
    (H : MvPolynomial σ R) : (hasseDeriv κ H).coeff a = H.coeff (a + κ) := by
  rw [coeff_hasseDeriv, Finsupp.prod, Finset.prod_eq_one (fun v hv ↦ by rw [h v hv, zero_add,
    Nat.choose_self]), one_smul]
lemma coeff_zeroOn_hasseDeriv_filter (e : σ →₀ ℕ) (H : MvPolynomial σ R) :
    (zeroOn S (hasseDeriv (e.filter S) H)).coeff (e.filter (fun v ↦ ¬ S v)) = H.coeff e := by
  have h1 : ∀ v ∈ (e.filter (fun v ↦ ¬ S v)).support, ¬ S v := fun v hv ↦ by
    rw [Finsupp.support_filter, Finset.mem_filter] at hv
    exact hv.2
  rw [coeff_zeroOn, if_pos h1]
  rw [coeff_hasseDeriv_of_disjoint (fun v hv ↦ by
    rw [Finsupp.support_filter, Finset.mem_filter] at hv
    simp [hv.2]), add_comm, Finsupp.filter_add_filter_not]
lemma aeval_C_mul_X_monomial (s : σ → R) (j : σ →₀ ℕ) (a : R) :
    aeval (fun v ↦ C (s v) * X v) (monomial j a) =
      monomial j (a * j.prod fun v k ↦ s v ^ k) := by
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, monomial_eq, Finsupp.prod, Finsupp.prod,
    C_mul, map_prod, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [mul_pow, map_pow]
lemma coeff_aeval_C_mul_X (s : σ → R) (t : σ →₀ ℕ) (H : MvPolynomial σ R) :
    (aeval (fun v ↦ C (s v) * X v) H).coeff t = (t.prod fun v k ↦ s v ^ k) * H.coeff t := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [aeval_C_mul_X_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq =>
    simp only [map_add, MvPolynomial.coeff_add, hp, hq, mul_add]
lemma coeff_aeval_of_isHomogeneous (L : σ → MvPolynomial σ R) (hLS : ∀ v, S v → L v = X v)
    (hL : ∀ v, (L v).IsHomogeneous 1) (T : MvPolynomial σ R) (κ : σ →₀ ℕ)
    (hT : ∀ e ∈ T.support, (∃ v ∈ e.support, ¬ S v) → e.degree ≠ κ.degree) :
    (aeval L T).coeff κ = T.coeff κ := by
  classical
  conv_lhs => rw [T.as_sum]
  rw [map_sum]
  simp only [aeval_monomial, algebraMap_eq]
  rw [coeff_sum]
  simp only [coeff_C_mul]
  have hX : ∀ e : σ →₀ ℕ, (∀ v ∈ e.support, S v) → (e.prod fun i k ↦ L i ^ k) = monomial e 1 := by
    intro e he
    rw [monomial_eq, C_1, one_mul, Finsupp.prod, Finsupp.prod]
    exact Finset.prod_congr rfl fun v hv ↦ by rw [hLS v (he v hv)]
  have hhom : ∀ e : σ →₀ ℕ, (e.prod fun i k ↦ L i ^ k).IsHomogeneous e.degree := by
    intro e
    rw [Finsupp.prod, Finsupp.degree]
    have := IsHomogeneous.prod e.support (fun i ↦ L i ^ e i) (fun i ↦ 1 * e i)
      (fun i _ ↦ (hL i).pow (e i))
    simp only [one_mul] at this
    exact this
  rw [Finset.sum_eq_single κ]
  · by_cases hκ : ∀ v ∈ κ.support, S v
    · rw [hX κ hκ, coeff_monomial, if_pos rfl, mul_one]
    · by_cases hT0 : T.coeff κ = 0
      · rw [hT0, zero_mul]
      · push Not at hκ
        exact absurd rfl (hT κ (mem_support_iff.mpr hT0) hκ)
  · intro e he hne
    by_cases heS : ∀ v ∈ e.support, S v
    · rw [hX e heS, coeff_monomial, if_neg hne, mul_zero]
    · push Not at heS
      rw [(hhom e).coeff_eq_zero (Ne.symm (hT e he heS)), mul_zero]
  · intro h
    rw [notMem_support_iff.mp h, zero_mul]
end ZeroOn
section Blocks
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Fin m → ι → ℚ) (k₁ : Fin m → ι)
noncomputable def substL (v : Fin m × ι) : MvPolynomial (Fin m × ι) ℚ :=
  if v.2 = k₁ v.1 then ∑ k, C (c v.1 k) * X (v.1, k) else X v
noncomputable def substLInv (v : Fin m × ι) : MvPolynomial (Fin m × ι) ℚ :=
  if v.2 = k₁ v.1 then
    C (c v.1 (k₁ v.1))⁻¹ * (X v - ∑ k ∈ Finset.univ.erase (k₁ v.1), C (c v.1 k) * X (v.1, k))
  else X v
lemma aeval_substL_substLInv (hc : ∀ h, c h (k₁ h) ≠ 0) (F : MvPolynomial (Fin m × ι) ℚ) :
    aeval (substL c k₁) (aeval (substLInv c k₁) F) = F := by
  rw [comp_aeval_apply]
  conv_rhs => rw [← aeval_X_left_apply F]
  congr 2
  funext v
  by_cases hv : v.2 = k₁ v.1
  · have h1 : ∀ k ∈ Finset.univ.erase (k₁ v.1), substL c k₁ (v.1, k) = X (v.1, k) := fun k hk ↦ by
      rw [substL, if_neg (Finset.ne_of_mem_erase hk)]
    have h2 : substL c k₁ v = ∑ k, C (c v.1 k) * X (v.1, k) := by rw [substL, if_pos hv]
    have hv' : v = (v.1, k₁ v.1) := Prod.ext rfl hv
    rw [substLInv, if_pos hv]
    simp only [map_mul, map_sub, map_sum, aeval_C, aeval_X, algebraMap_eq]
    have h3 : ∑ k ∈ Finset.univ.erase (k₁ v.1), C (c v.1 k) * substL c k₁ (v.1, k) =
        ∑ k ∈ Finset.univ.erase (k₁ v.1), C (c v.1 k) * X (v.1, k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [h1 k hk]
    rw [h2, h3, ← Finset.add_sum_erase _ _ (Finset.mem_univ (k₁ v.1)), add_sub_cancel_right,
      ← mul_assoc,
      ← C_mul, inv_mul_cancel₀ (hc v.1), C_1, one_mul, ← hv']
  · simp [substLInv, substL, hv]
lemma exists_point_of_coeff_ne_zero (hc : ∀ h, c h (k₁ h) ≠ 0) (F : MvPolynomial (Fin m × ι) ℚ)
    (E : Fin m × ι →₀ ℕ) (hE : (aeval (substLInv c k₁) F).coeff E ≠ 0) :
    ∃ z : Fin m × ι → ℚ, (∀ h, ∑ k, c h k * z (h, k) = 0) ∧
      MvPolynomial.eval z (hasseDeriv (E.filter fun v ↦ v.2 = k₁ v.1) F) ≠ 0 := by
  classical
  set K1 : Fin m × ι → Prop := fun v ↦ v.2 = k₁ v.1 with hK1
  set G := aeval (substLInv c k₁) F with hG
  set t := E.filter K1 with ht
  have hR : zeroOn K1 (hasseDeriv t G) ≠ 0 := by
    intro h0
    have := coeff_zeroOn_hasseDeriv_filter K1 E G
    rw [h0] at this
    exact hE (by simpa using this.symm)
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y (zeroOn K1 (hasseDeriv t G)) ≠ 0 := by
    by_contra! h
    exact hR (MvPolynomial.funext fun x ↦ by rw [h x, map_zero])
  set y' : Fin m × ι → ℚ := fun v ↦ if K1 v then 0 else y v with hy'
  replace hy : MvPolynomial.eval y' (hasseDeriv t G) ≠ 0 := by
    rwa [show MvPolynomial.eval y (zeroOn K1 (hasseDeriv t G)) =
      MvPolynomial.eval y' (hasseDeriv t G) from eval_zeroOn K1 y _] at hy
  set z : Fin m × ι → ℚ := fun v ↦ MvPolynomial.eval y' (substLInv c k₁ v) with hz
  set s : Fin m × ι → ℚ := fun v ↦ if K1 v then (c v.1 (k₁ v.1))⁻¹ else 0 with hs
  have key : ∀ v, zeroOn (fun u ↦ ¬ K1 u) (aeval (fun u ↦ C (y' u) + X u) (substLInv c k₁ v)) =
      C (z v) + C (s v) * X v := by
    intro v
    by_cases hv : K1 v
    · have hv' : v.2 = k₁ v.1 := hv
      have hzv : z v = (c v.1 (k₁ v.1))⁻¹ *
          (y' v - ∑ k ∈ Finset.univ.erase (k₁ v.1), c v.1 k * y' (v.1, k)) := by
        simp [hz, substLInv, hv']
      have hsv : s v = (c v.1 (k₁ v.1))⁻¹ := by simp [hs, hv]
      rw [hzv, hsv, substLInv, if_pos hv']
      simp only [zeroOn, map_mul, map_sub, map_sum, map_add, aeval_C, aeval_X, algebraMap_eq]
      rw [Finset.sum_congr rfl (fun k hk ↦ by
        rw [if_pos (show ¬ K1 (v.1, k) from Finset.ne_of_mem_erase hk)]),
        if_neg (not_not.mpr hv)]
      simp only [add_zero]
      ring
    · have hv' : ¬ v.2 = k₁ v.1 := hv
      have hzv : z v = y' v := by simp [hz, substLInv, hv']
      have hsv : s v = 0 := by simp [hs, hv]
      rw [hzv, hsv, substLInv, if_neg hv']
      simp [zeroOn, hv]
  have h2 : MvPolynomial.eval y' (hasseDeriv t G) =
      (t.prod fun v k ↦ s v ^ k) * MvPolynomial.eval z (hasseDeriv t F) := by
    have ht' : ∀ v ∈ t.support, ¬ ¬ K1 v := fun v hv ↦ by
      rw [ht, Finsupp.support_filter, Finset.mem_filter] at hv
      exact not_not.mpr hv.2
    have h3 : (aeval (fun v ↦ C (y' v) + X v) G).coeff t =
        (zeroOn (fun u ↦ ¬ K1 u) (aeval (fun v ↦ C (y' v) + X v) G)).coeff t := by
      rw [coeff_zeroOn, if_pos ht']
    have h4 : zeroOn (fun u ↦ ¬ K1 u) (aeval (fun v ↦ C (y' v) + X v) G) =
        aeval (fun v ↦ C (s v) * X v) (aeval (fun v ↦ C (z v) + X v) F) := by
      rw [hG, comp_aeval_apply (φ := aeval fun v ↦ C (y' v) + X v),
        comp_aeval_apply (φ := zeroOn fun u ↦ ¬ K1 u), comp_aeval_apply]
      refine congrArg (fun f ↦ aeval f F) (funext fun v ↦ ?_)
      simp only [map_add, aeval_C, aeval_X, algebraMap_eq]
      exact key v
    rw [← coeff_aeval_C_add_X, ← coeff_aeval_C_add_X, h3, h4, coeff_aeval_C_mul_X]
  refine ⟨z, fun h ↦ ?_, ?_⟩
  · have hz1 : z (h, k₁ h) = (c h (k₁ h))⁻¹ *
        (y' (h, k₁ h) - ∑ k ∈ Finset.univ.erase (k₁ h), c h k * y' (h, k)) := by
      simp [hz, substLInv]
    have hz2 : ∀ k ∈ Finset.univ.erase (k₁ h), z (h, k) = y' (h, k) := fun k hk ↦ by
      simp [hz, substLInv, Finset.ne_of_mem_erase hk]
    have hy0 : y' (h, k₁ h) = 0 := by simp [hy', hK1]
    have hz3 : ∑ k ∈ Finset.univ.erase (k₁ h), c h k * z (h, k) =
        ∑ k ∈ Finset.univ.erase (k₁ h), c h k * y' (h, k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hz2 k hk]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (k₁ h)), hz3, hz1, hy0, ← mul_assoc,
      mul_inv_cancel₀ (hc h)]
    ring
  · rw [h2] at hy
    exact right_ne_zero_of_mul hy
end Blocks
section Blocks2
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Fin m → ι → ℚ) (k₁ k₂ : Fin m → ι)
def IsRest (v : Fin m × ι) : Prop := v.2 ≠ k₁ v.1 ∧ v.2 ≠ k₂ v.1
instance : DecidablePred (IsRest k₁ k₂) := fun v ↦ by unfold IsRest; infer_instance
noncomputable def substL₂ (v : Fin m × ι) : MvPolynomial (Fin m × ι) ℚ :=
  if v.2 = k₁ v.1 then C (c v.1 (k₁ v.1)) * X v + C (c v.1 (k₂ v.1)) * X (v.1, k₂ v.1) else X v
noncomputable def substL₂Inv (v : Fin m × ι) : MvPolynomial (Fin m × ι) ℚ :=
  if v.2 = k₁ v.1 then C (c v.1 (k₁ v.1))⁻¹ * (X v - C (c v.1 (k₂ v.1)) * X (v.1, k₂ v.1))
  else X v
omit [Fintype ι] in
lemma aeval_substL₂Inv_substL₂ (hc : ∀ h, c h (k₁ h) ≠ 0) (hk : ∀ h, k₁ h ≠ k₂ h)
    (H : MvPolynomial (Fin m × ι) ℚ) :
    aeval (substL₂Inv c k₁ k₂) (aeval (substL₂ c k₁ k₂) H) = H := by
  rw [comp_aeval_apply]
  conv_rhs => rw [← aeval_X_left_apply H]
  refine congrArg (fun f ↦ aeval f H) (funext fun v ↦ ?_)
  by_cases hv : v.2 = k₁ v.1
  · have h2 : substL₂Inv c k₁ k₂ (v.1, k₂ v.1) = X (v.1, k₂ v.1) := by
      rw [substL₂Inv, if_neg (show ¬ (k₂ v.1 = k₁ v.1) from (hk v.1).symm)]
    rw [substL₂, if_pos hv]
    simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, h2]
    rw [substL₂Inv, if_pos hv, ← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc v.1), C_1, one_mul,
      sub_add_cancel]
  · simp [substL₂, substL₂Inv, hv]
lemma eval_aeval_eq {σ τ R : Type*} [CommRing R] (y : τ → R) (f : σ → MvPolynomial τ R)
    (p : MvPolynomial σ R) :
    MvPolynomial.eval y (aeval f p) = MvPolynomial.eval (fun v ↦ MvPolynomial.eval y (f v)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, aeval_X, hp, eval_X]
lemma eval_zeroOn' {σ R : Type*} [CommRing R] (S : σ → Prop) [DecidablePred S] (y : σ → R)
    (H : MvPolynomial σ R) :
    MvPolynomial.eval y (zeroOn S H) = MvPolynomial.eval (fun v ↦ if S v then 0 else y v) H := by
  rw [zeroOn, eval_aeval_eq]
  refine congrArg (fun f ↦ MvPolynomial.eval f H) (funext fun v ↦ ?_)
  split_ifs <;> simp
lemma zeroOn_hasseDeriv_eq (hc : ∀ h, c h (k₁ h) ≠ 0) (hk : ∀ h, k₁ h ≠ k₂ h)
    (F : MvPolynomial (Fin m × ι) ℚ) (κ : Fin m × ι →₀ ℕ) (hκ : ∀ v ∈ κ.support, IsRest k₁ k₂ v)
    (hmin : ∀ κ' : Fin m × ι →₀ ℕ, (∀ v ∈ κ'.support, IsRest k₁ k₂ v) → κ'.degree < κ.degree →
      zeroOn (IsRest k₁ k₂) (hasseDeriv κ' (aeval (substLInv c k₁) F)) = 0) :
    zeroOn (IsRest k₁ k₂) (hasseDeriv κ F) = aeval (substL₂ c k₁ k₂)
      (zeroOn (IsRest k₁ k₂) (hasseDeriv κ (aeval (substLInv c k₁) F))) := by
  classical
  have hF : F = aeval (substL c k₁) (aeval (substLInv c k₁) F) :=
    (aeval_substL_substLInv c k₁ hc F).symm
  generalize aeval (substLInv c k₁) F = G at hmin hF ⊢
  refine MvPolynomial.funext fun y ↦ ?_
  set y₀ : Fin m × ι → ℚ := fun v ↦ if IsRest k₁ k₂ v then 0 else y v with hy₀
  set w : Fin m × ι → ℚ := fun v ↦ MvPolynomial.eval y₀ (substL c k₁ v) with hw
  have hw0 : ∀ v, IsRest k₁ k₂ v → w v = 0 := fun v hv ↦ by
    simp [hw, substL, hv.1, hy₀, hv]
  have hR : MvPolynomial.eval y (aeval (substL₂ c k₁ k₂) (zeroOn (IsRest k₁ k₂) (hasseDeriv κ G)))
      = MvPolynomial.eval w (hasseDeriv κ G) := by
    rw [eval_aeval_eq, eval_zeroOn']
    refine congrArg (fun f ↦ MvPolynomial.eval f (hasseDeriv κ G)) (funext fun v ↦ ?_)
    by_cases hv : IsRest k₁ k₂ v
    · rw [if_pos hv, hw0 v hv]
    · rw [if_neg hv]
      by_cases h1 : v.2 = k₁ v.1
      · have hv' : v = (v.1, k₁ v.1) := Prod.ext rfl h1
        have h2 : ¬ IsRest k₁ k₂ (v.1, k₂ v.1) := fun h ↦ h.2 rfl
        have h3 : ¬ IsRest k₁ k₂ (v.1, k₁ v.1) := fun h ↦ h.1 rfl
        rw [hw]
        simp only [substL₂, substL, h1, ite_true, map_add, map_mul, eval_C, eval_X, map_sum]
        rw [Finset.sum_eq_add (k₁ v.1) (k₂ v.1) (hk v.1)
          (fun k _ hk' ↦ by simp [hy₀, IsRest, hk'.1, hk'.2]) (by simp) (by simp)]
        simp only [hy₀, if_neg h2, ← hv', if_neg hv]
      · have h2 : ¬ v.2 = k₁ v.1 := h1
        simp [hw, substL₂, substL, h2, hy₀, hv]
  rw [hR, eval_zeroOn']
  set L : Fin m × ι → MvPolynomial (Fin m × ι) ℚ := fun v ↦ if v.2 = k₁ v.1 then
      ∑ k, (if IsRest k₁ k₂ (v.1, k) then C (c v.1 k) * X (v.1, k) else 0)
    else if IsRest k₁ k₂ v then X v else 0 with hL
  have hκ' : ∀ v ∈ κ.support, ¬ ¬ IsRest k₁ k₂ v := fun v hv ↦ not_not.mpr (hκ v hv)
  have h4 : zeroOn (fun u ↦ ¬ IsRest k₁ k₂ u) (aeval (fun v ↦ C (y₀ v) + X v) F) =
      aeval L (aeval (fun v ↦ C (w v) + X v) G) := by
    rw [hF, comp_aeval_apply (φ := aeval fun v ↦ C (y₀ v) + X v),
      comp_aeval_apply (φ := zeroOn fun u ↦ ¬ IsRest k₁ k₂ u), comp_aeval_apply]
    refine congrArg (fun f ↦ aeval f G) (funext fun v ↦ ?_)
    simp only [map_add, aeval_C, aeval_X, algebraMap_eq]
    by_cases h1 : v.2 = k₁ v.1
    · have hwv : w v = ∑ k, c v.1 k * y₀ (v.1, k) := by simp [hw, substL, h1]
      rw [hwv, substL, if_pos h1, hL]
      simp only [h1, ite_true, map_sum, map_mul, map_add, aeval_C, aeval_X, algebraMap_eq, zeroOn,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hr : IsRest k₁ k₂ (v.1, k)
      · simp [hr]
        ring
      · simp [hr]
    · have hwv : w v = y₀ v := by simp [hw, substL, h1]
      rw [hwv, substL, if_neg h1, hL]
      simp only [h1, ite_false, aeval_X, map_add, aeval_C, algebraMap_eq, zeroOn]
      by_cases hr : IsRest k₁ k₂ v <;> simp [hr]
  have hLS : ∀ v, IsRest k₁ k₂ v → L v = X v := fun v hv ↦ by
    simp [hL, hv, hv.1]
  have hLh : ∀ v, (L v).IsHomogeneous 1 := fun v ↦ by
    simp only [hL]
    split_ifs
    · exact IsHomogeneous.sum _ _ _ fun k _ ↦ by
        split_ifs
        · exact isHomogeneous_C_mul_X _ _
        · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have hweval : ∀ H : MvPolynomial (Fin m × ι) ℚ,
      MvPolynomial.eval w (zeroOn (IsRest k₁ k₂) H) = MvPolynomial.eval w H := fun H ↦ by
    rw [eval_zeroOn']
    refine congrArg (fun f ↦ MvPolynomial.eval f H) (funext fun v ↦ ?_)
    split_ifs with hv
    · exact (hw0 v hv).symm
    · rfl
  have hT : ∀ e ∈ (aeval (fun v ↦ C (w v) + X v) G).support,
      (∃ v ∈ e.support, ¬ IsRest k₁ k₂ v) → e.degree ≠ κ.degree := by
    rintro e he ⟨v, hv, hvR⟩ hdeg
    set eR := e.filter (IsRest k₁ k₂) with heR
    set eN := e.filter (fun u ↦ ¬ IsRest k₁ k₂ u) with heN
    have hsplit : e = eR + eN := by rw [heR, heN, Finsupp.filter_add_filter_not]
    have hN0 : eN ≠ 0 := fun h0 ↦ by
      have : eN v = 0 := by rw [h0]; rfl
      rw [heN, Finsupp.filter_apply_pos (fun u ↦ ¬ IsRest k₁ k₂ u) e hvR] at this
      exact Finsupp.mem_support_iff.mp hv this
    have hdegN : 0 < eN.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff eN).mp hN0)
    have hdegR : eR.degree < κ.degree := by
      have : e.degree = eR.degree + eN.degree := by rw [hsplit, map_add]
      omega
    have hR0 := hmin eR (fun u hu ↦ by
      rw [heR, Finsupp.support_filter, Finset.mem_filter] at hu
      exact hu.2) hdegR
    have hdisj : ∀ u, eR u = 0 ∨ eN u = 0 := fun u ↦ by
      by_cases hu : IsRest k₁ k₂ u
      · right
        rw [heN, Finsupp.filter_apply]
        simp [hu]
      · left
        rw [heR, Finsupp.filter_apply]
        simp [hu]
    have hNS : ∀ u ∈ eN.support, ¬ IsRest k₁ k₂ u := fun u hu ↦ by
      rw [heN, Finsupp.support_filter, Finset.mem_filter] at hu
      exact hu.2
    apply mem_support_iff.mp he
    rw [coeff_aeval_C_add_X, hsplit, ← hasseDeriv_hasseDeriv_of_disjoint hdisj, ← hweval,
      ← hasseDeriv_zeroOn _ hNS, hR0, hasseDeriv_zero_right, map_zero]
  calc MvPolynomial.eval y₀ (hasseDeriv κ F)
      = (aeval (fun v ↦ C (y₀ v) + X v) F).coeff κ := (coeff_aeval_C_add_X _ _ _).symm
    _ = (zeroOn (fun u ↦ ¬ IsRest k₁ k₂ u) (aeval (fun v ↦ C (y₀ v) + X v) F)).coeff κ := by
        rw [coeff_zeroOn, if_pos hκ']
    _ = (aeval L (aeval (fun v ↦ C (w v) + X v) G)).coeff κ := by rw [h4]
    _ = (aeval (fun v ↦ C (w v) + X v) G).coeff κ :=
        coeff_aeval_of_isHomogeneous (IsRest k₁ k₂) L hLS hLh _ κ hT
    _ = MvPolynomial.eval w (hasseDeriv κ G) := coeff_aeval_C_add_X _ _ _
end Blocks2
section Dehom
variable {m : ℕ} {ι : Type*} [DecidableEq ι] (k₁ k₂ : Fin m → ι) {R : Type*} [CommRing R]
noncomputable def dehom (v : Fin m × ι) : MvPolynomial (Fin m) R :=
  if v.2 = k₁ v.1 then X v.1 else if v.2 = k₂ v.1 then 1 else 0
noncomputable def piK1 (a : Fin m × ι →₀ ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun h ↦ a (h, k₁ h)
omit [DecidableEq ι] in
@[simp] lemma piK1_apply (a : Fin m × ι →₀ ℕ) (h : Fin m) : piK1 k₁ a h = a (h, k₁ h) := rfl
variable [Fintype ι]
lemma aeval_dehom_monomial (a : Fin m × ι →₀ ℕ) (ha : ∀ v ∈ a.support, ¬ IsRest k₁ k₂ v)
    (r : R) : aeval (dehom k₁ k₂) (monomial a r) = monomial (piK1 k₁ a) r := by
  classical
  rw [aeval_monomial, algebraMap_eq, monomial_eq, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), Fintype.prod_prod_type]
  congr 1
  refine Finset.prod_congr rfl fun h _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (k₁ h))]
  rw [Finset.prod_eq_one fun k hk ↦ ?_]
  · simp [dehom]
  · by_cases hk2 : k = k₂ h
    · simp only [dehom]
      rw [if_neg (Finset.ne_of_mem_erase hk), if_pos hk2, one_pow]
    · have hr : IsRest k₁ k₂ (h, k) := ⟨Finset.ne_of_mem_erase hk, hk2⟩
      have : a (h, k) = 0 := by
        by_contra h0
        exact ha _ (Finsupp.mem_support_iff.mpr h0) hr
      simp [this]
lemma coeff_aeval_dehom (H : MvPolynomial (Fin m × ι) R)
    (hH : ∀ a ∈ H.support, ∀ v ∈ a.support, ¬ IsRest k₁ k₂ v) (j : Fin m →₀ ℕ) :
    (aeval (dehom k₁ k₂) H).coeff j =
      ∑ a ∈ H.support, if piK1 k₁ a = j then H.coeff a else 0 := by
  classical
  conv_lhs => rw [H.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [aeval_dehom_monomial k₁ k₂ a (hH a ha), coeff_monomial]
lemma map_zeroOn {σ R' : Type*} [CommRing R'] (f : R →+* R') (S : σ → Prop) [DecidablePred S]
    (H : MvPolynomial σ R) : map f (zeroOn S H) = zeroOn S (map f H) := by
  ext a
  rw [coeff_map, coeff_zeroOn, coeff_zeroOn, coeff_map]
  split_ifs <;> simp
omit [Fintype ι] in
lemma map_aeval_dehom {R' : Type*} [CommRing R'] (f : R →+* R') (H : MvPolynomial (Fin m × ι) R) :
    map f (aeval (dehom k₁ k₂) H) = aeval (dehom k₁ k₂) (map f H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp, aeval_X, map_X]
    congr 1
    simp only [dehom]
    split_ifs <;> simp
lemma exists_of_coeff_aeval_dehom_ne_zero (H : MvPolynomial (Fin m × ι) R)
    (hH : ∀ a ∈ H.support, ∀ v ∈ a.support, ¬ IsRest k₁ k₂ v) (j : Fin m →₀ ℕ)
    (hj : (aeval (dehom (R := R) k₁ k₂) H).coeff j ≠ 0) :
    ∃ a ∈ H.support, piK1 k₁ a = j := by
  classical
  rw [coeff_aeval_dehom k₁ k₂ H hH] at hj
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  refine ⟨a, ha, ?_⟩
  by_contra h
  exact hne (if_neg h)
lemma coeff_aeval_dehom_piK1 (H : MvPolynomial (Fin m × ι) R)
    (hH : ∀ a ∈ H.support, ∀ v ∈ a.support, ¬ IsRest k₁ k₂ v)
    (hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, piK1 k₁ a = piK1 k₁ b → a = b)
    (a : Fin m × ι →₀ ℕ) (ha : a ∈ H.support) :
    (aeval (dehom (R := R) k₁ k₂) H).coeff (piK1 k₁ a) = H.coeff a := by
  classical
  rw [coeff_aeval_dehom k₁ k₂ H hH, Finset.sum_eq_single a, if_pos rfl]
  · intro b hb hba
    exact if_neg fun h ↦ hba (hinj b hb a ha h)
  · intro h
    exact absurd ha h
end Dehom
variable {ι : Type*} [Fintype ι]
lemma prod_dvd_pow_mul_gcd {ι : Type*} [DecidableEq ι] (d : ι → ℕ) (A : ℕ) (s : Finset ι)
    (hs : s.Nonempty) (hd : ∀ k ∈ s, d k ∣ A) :
    ∏ k ∈ s, d k ∣ A ^ (s.card - 1) * s.gcd d := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simp
  | cons j s hj hs ih =>
    rw [Finset.prod_cons, Finset.card_cons, Finset.cons_eq_insert, Finset.gcd_insert]
    have ih' := ih fun k hk ↦ hd k (Finset.mem_cons_of_mem hk)
    have hdj : d j ∣ A := hd j (Finset.mem_cons_self j s)
    obtain ⟨k, hk⟩ := hs
    have hg : s.gcd d ∣ A := (Finset.gcd_dvd hk).trans (hd k (Finset.mem_cons_of_mem hk))
    have hl : Nat.lcm (d j) (s.gcd d) ∣ A := Nat.lcm_dvd hdj hg
    have h1 : d j * s.gcd d ∣ A * Nat.gcd (d j) (s.gcd d) := by
      rw [← Nat.gcd_mul_lcm, mul_comm (Nat.gcd _ _)]
      exact Nat.mul_dvd_mul_right hl _
    have h2 : s.card + 1 - 1 = (s.card - 1) + 1 := by
      have : 0 < s.card := Finset.card_pos.mpr ⟨k, hk⟩
      omega
    rw [h2, pow_succ]
    calc d j * ∏ k ∈ s, d k ∣ d j * (A ^ (s.card - 1) * s.gcd d) := Nat.mul_dvd_mul_left _ ih'
      _ = A ^ (s.card - 1) * (d j * s.gcd d) := by ring
      _ ∣ A ^ (s.card - 1) * (A * Nat.gcd (d j) (s.gcd d)) := Nat.mul_dvd_mul_left _ h1
      _ = A ^ (s.card - 1) * A * Nat.gcd (d j) (s.gcd d) := by ring
theorem exists_gcd_le_rpow (hn : 2 ≤ Fintype.card ι) (c : ι → ℤ)
    (hc : Finset.univ.gcd c = 1) (k₁ : ι) (hk₁ : c k₁ ≠ 0) :
    ∃ k₂, k₂ ≠ k₁ ∧ (Int.gcd (c k₁) (c k₂) : ℝ) ≤
      |(c k₁ : ℝ)| ^ (((Fintype.card ι : ℝ) - 2) / ((Fintype.card ι : ℝ) - 1)) := by
  classical
  set s := Finset.univ.erase k₁ with hs
  have hcard : s.card = Fintype.card ι - 1 := by
    rw [hs, Finset.card_erase_of_mem (Finset.mem_univ _)]
    rfl
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  set d : ι → ℕ := fun k ↦ Int.gcd (c k₁) (c k) with hd
  set A := (c k₁).natAbs with hA
  have hA0 : 0 < A := Int.natAbs_pos.mpr hk₁
  have hdA : ∀ k ∈ s, d k ∣ A := fun k _ ↦ Int.gcd_dvd_natAbs_left _ _
  have hgcd : s.gcd d = 1 := by
    have h1 : ((s.gcd d : ℕ) : ℤ) ∣ Finset.univ.gcd c := by
      refine Finset.dvd_gcd fun k _ ↦ ?_
      by_cases hk : k = k₁
      · subst hk
        obtain ⟨j, hj⟩ := hsne
        exact (Int.natCast_dvd_natCast.mpr (Finset.gcd_dvd hj)).trans (Int.gcd_dvd_left _ _)
      · exact (Int.natCast_dvd_natCast.mpr
          (Finset.gcd_dvd (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))).trans
          (Int.gcd_dvd_right _ _)
    rw [hc] at h1
    exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1
  have hprod := prod_dvd_pow_mul_gcd d A s hsne hdA
  rw [hgcd, mul_one, hcard] at hprod
  have hle : ∏ k ∈ s, d k ≤ A ^ (Fintype.card ι - 1 - 1) := Nat.le_of_dvd (by positivity) hprod
  obtain ⟨k₂, hk₂, hmin⟩ := Finset.exists_min_image s d hsne
  have hpow : d k₂ ^ (Fintype.card ι - 1) ≤ A ^ (Fintype.card ι - 2) := by
    rw [← hcard]
    calc d k₂ ^ s.card ≤ ∏ k ∈ s, d k := Finset.pow_card_le_prod _ _ _ hmin
      _ ≤ _ := by rw [show Fintype.card ι - 2 = Fintype.card ι - 1 - 1 by omega]; exact hle
  refine ⟨k₂, (Finset.mem_erase.mp hk₂).1, ?_⟩
  have hN : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have hAabs : |(c k₁ : ℝ)| = (A : ℝ) := by rw [hA, Nat.cast_natAbs, Int.cast_abs]
  rw [hAabs]
  have hpowR : ((d k₂ : ℝ)) ^ ((Fintype.card ι : ℝ) - 1) ≤
      (A : ℝ) ^ ((Fintype.card ι : ℝ) - 2) := by
    have h1 : ((Fintype.card ι : ℝ) - 1) = ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; simp
    have h2 : ((Fintype.card ι : ℝ) - 2) = ((Fintype.card ι - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn]; simp
    rw [h1, h2, Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hpow
  calc (d k₂ : ℝ)
        = ((d k₂ : ℝ) ^ ((Fintype.card ι : ℝ) - 1)) ^ (1 / ((Fintype.card ι : ℝ) - 1)) := by
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hN.ne', Real.rpow_one]
    _ ≤ ((A : ℝ) ^ ((Fintype.card ι : ℝ) - 2)) ^ (1 / ((Fintype.card ι : ℝ) - 1)) :=
        Real.rpow_le_rpow (by positivity) hpowR (by positivity)
    _ = _ := by rw [← Real.rpow_mul (by positivity)]; ring_nf
theorem exists_reduction {m : ℕ} (P : MvPolynomial (Fin m × ι) ℤ) (hP : P ≠ 0)
    (d : Fin m → ℕ) (hhom : IsBlockHomogeneous P d) (c : Fin m → ι → ℤ) (k₁ k₂ : Fin m → ι)
    (hk : ∀ h, k₁ h ≠ k₂ h) (hc : ∀ h, c h (k₁ h) ≠ 0) :
    ∃ Q : MvPolynomial (Fin m) ℤ, Q ≠ 0 ∧ (∀ h, Q.degreeOf h ≤ d h) ∧ height Q ≤ height P ∧
      ∀ j : Fin m →₀ ℕ, MvPolynomial.eval (fun h ↦ -(c h (k₂ h) : ℚ) / c h (k₁ h))
          (map (Int.castRingHom ℚ) (hasseDeriv j Q)) ≠ 0 →
        ∃ x : Fin m → ι → ℚ, (∀ h, ∑ k, (c h k : ℚ) * x h k = 0) ∧
          ∃ i : Fin m × ι →₀ ℕ, blockWeight d i = rothWeight d j ∧
            MvPolynomial.eval (fun p ↦ x p.1 p.2)
              (map (Int.castRingHom ℚ) (hasseDeriv i P)) ≠ 0 := by
  classical
  set cq : Fin m → ι → ℚ := fun h k ↦ (c h k : ℚ) with hcq
  have hcq0 : ∀ h, cq h (k₁ h) ≠ 0 := fun h ↦ by simp [hcq, hc h]
  set F := map (Int.castRingHom ℚ) P with hFdef
  have hF0 : F ≠ 0 := by
    intro h0
    apply hP
    exact map_injective _ Int.cast_injective (by rw [← hFdef, h0, map_zero])
  set G := aeval (substLInv cq k₁) F with hG
  have hG0 : G ≠ 0 := by
    intro h0
    apply hF0
    rw [← aeval_substL_substLInv cq k₁ hcq0 F, ← hG, h0, map_zero]
  have hex : ∃ n, ∃ κ : Fin m × ι →₀ ℕ, (∀ v ∈ κ.support, IsRest k₁ k₂ v) ∧ κ.degree = n ∧
      zeroOn (IsRest k₁ k₂) (hasseDeriv κ G) ≠ 0 := by
    obtain ⟨e, he⟩ := ne_zero_iff.mp hG0
    refine ⟨_, e.filter (IsRest k₁ k₂), fun v hv ↦ ?_, rfl, fun h0 ↦ ?_⟩
    · rw [Finsupp.support_filter, Finset.mem_filter] at hv
      exact hv.2
    · have := coeff_zeroOn_hasseDeriv_filter (IsRest k₁ k₂) e G
      rw [h0] at this
      exact he (by simpa using this.symm)
  obtain ⟨κ, hκR, hκdeg, hκ0⟩ := Nat.find_spec hex
  have hmin : ∀ κ' : Fin m × ι →₀ ℕ, (∀ v ∈ κ'.support, IsRest k₁ k₂ v) →
      κ'.degree < κ.degree → zeroOn (IsRest k₁ k₂) (hasseDeriv κ' G) = 0 := by
    intro κ' h1 h2
    by_contra h3
    exact Nat.find_min hex (hκdeg ▸ h2) ⟨κ', h1, rfl, h3⟩
  have hid := zeroOn_hasseDeriv_eq cq k₁ k₂ hcq0 hk F κ hκR hmin
  rw [← hG] at hid
  set G' := zeroOn (IsRest k₁ k₂) (hasseDeriv κ G) with hG'
  have hG'supp : ∀ a ∈ G'.support, ∀ v ∈ a.support, ¬ IsRest k₁ k₂ v := fun a ha v hv hr ↦ by
    have := mem_support_iff.mp ha
    rw [hG', coeff_zeroOn, if_neg (fun h ↦ h v hv hr)] at this
    exact this rfl
  set H := zeroOn (IsRest k₁ k₂) (hasseDeriv κ P) with hH
  have hHmap : map (Int.castRingHom ℚ) H = aeval (substL₂ cq k₁ k₂) G' := by
    rw [hH, map_zeroOn, map_hasseDeriv, ← hFdef, hid]
  have hH0 : H ≠ 0 := fun h0 ↦ hκ0 (by
    have := congrArg (aeval (substL₂Inv cq k₁ k₂)) hHmap
    rw [aeval_substL₂Inv_substL₂ cq k₁ k₂ hcq0 hk, h0, map_zero, map_zero] at this
    exact this.symm)
  have hHsupp : ∀ a ∈ H.support, ∀ v ∈ a.support, ¬ IsRest k₁ k₂ v := fun a ha v hv hr ↦ by
    have := mem_support_iff.mp ha
    rw [hH, coeff_zeroOn, if_neg (fun h ↦ h v hv hr)] at this
    exact this rfl
  have hκa : ∀ a ∈ H.support, ∀ v ∈ κ.support, a v = 0 := fun a ha v hv ↦ by
    by_contra h0
    exact hHsupp a ha v (Finsupp.mem_support_iff.mpr h0) (hκR v hv)
  have hHcoeff : ∀ a ∈ H.support, H.coeff a = P.coeff (a + κ) := fun a ha ↦ by
    rw [hH, coeff_zeroOn, if_pos (hHsupp a ha), coeff_hasseDeriv_of_disjoint (hκa a ha)]
  have hHhom : ∀ a ∈ H.support, ∀ h, ∑ k, a (h, k) = d h - ∑ k, κ (h, k) := fun a ha h ↦ by
    have h1 : (hasseDeriv κ P).coeff a ≠ 0 := by
      have := mem_support_iff.mp ha
      rwa [hH, coeff_zeroOn, if_pos (hHsupp a ha)] at this
    exact (hhom.hasseDeriv κ).sum_eq h1 h
  have hsum2 : ∀ a ∈ H.support, ∀ h, ∑ k, a (h, k) = a (h, k₁ h) + a (h, k₂ h) := fun a ha h ↦ by
    refine Finset.sum_eq_add (k₁ h) (k₂ h) (hk h) (fun k _ hk' ↦ ?_) (by simp) (by simp)
    by_contra h0
    exact hHsupp a ha (h, k) (Finsupp.mem_support_iff.mpr h0) ⟨hk'.1, hk'.2⟩
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, piK1 k₁ a = piK1 k₁ b → a = b := by
    intro a ha b hb hab
    ext ⟨h, k⟩
    have h1 : a (h, k₁ h) = b (h, k₁ h) := by
      have := congrArg (fun f ↦ f h) hab
      simpa using this
    by_cases hk1 : k = k₁ h
    · rw [hk1, h1]
    by_cases hk2 : k = k₂ h
    · have h2 := hHhom a ha h
      have h3 := hHhom b hb h
      rw [hsum2 a ha h] at h2
      rw [hsum2 b hb h] at h3
      rw [hk2]
      omega
    · have hr : IsRest k₁ k₂ (h, k) := ⟨hk1, hk2⟩
      have ha0 : a (h, k) = 0 := by
        by_contra h0
        exact hHsupp a ha _ (Finsupp.mem_support_iff.mpr h0) hr
      have hb0 : b (h, k) = 0 := by
        by_contra h0
        exact hHsupp b hb _ (Finsupp.mem_support_iff.mpr h0) hr
      rw [ha0, hb0]
  set Q : MvPolynomial (Fin m) ℤ := aeval (dehom k₁ k₂) H with hQ
  have hQex : ∀ j, Q.coeff j ≠ 0 → ∃ a ∈ H.support, piK1 k₁ a = j ∧ Q.coeff j = H.coeff a := by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := exists_of_coeff_aeval_dehom_ne_zero k₁ k₂ H hHsupp j hj
    exact ⟨a, ha, rfl, coeff_aeval_dehom_piK1 k₁ k₂ H hHsupp hinj a ha⟩
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := ne_zero_iff.mp hH0
    intro h0
    have := coeff_aeval_dehom_piK1 k₁ k₂ H hHsupp hinj a (mem_support_iff.mpr ha)
    rw [← hQ, h0] at this
    exact ha (by simpa using this.symm)
  · intro h
    rw [degreeOf_le_iff]
    intro j hj
    obtain ⟨a, ha, rfl, -⟩ := hQex j (mem_support_iff.mp hj)
    have h1 := hHhom a ha h
    rw [hsum2 a ha h] at h1
    simp only [piK1_apply]
    omega
  · refine Finset.sup_le fun j hj ↦ ?_
    obtain ⟨a, ha, -, hja⟩ := hQex j (mem_support_iff.mp hj)
    rw [hja, hHcoeff a ha]
    have hmem : a + κ ∈ P.support := by
      rw [mem_support_iff, ← hHcoeff a ha]
      exact mem_support_iff.mp ha
    exact Finset.le_sup (f := fun j ↦ (P.coeff j).natAbs) hmem
  · intro j hj
    set α : Fin m → ℚ := fun h ↦ -(c h (k₂ h) : ℚ) / c h (k₁ h) with hα
    rw [map_hasseDeriv, ← coeff_aeval_C_add_X, hQ, map_aeval_dehom, hHmap] at hj
    have hper : aeval (fun h ↦ C (α h) + X h)
        (aeval (dehom (R := ℚ) k₁ k₂) (aeval (substL₂ cq k₁ k₂) G')) =
        aeval (fun h ↦ C (cq h (k₁ h)) * X h) (aeval (dehom (R := ℚ) k₁ k₂) G') := by
      rw [comp_aeval_apply (φ := aeval (dehom (R := ℚ) k₁ k₂)), comp_aeval_apply,
        comp_aeval_apply]
      refine congrArg (fun f ↦ aeval f G') (funext fun v ↦ ?_)
      by_cases h1 : v.2 = k₁ v.1
      · have hd1 : dehom k₁ k₂ v = (X v.1 : MvPolynomial (Fin m) ℚ) := by simp [dehom, h1]
        have hd2 : dehom k₁ k₂ (v.1, k₂ v.1) = (1 : MvPolynomial (Fin m) ℚ) := by
          simp [dehom, (hk v.1).symm]
        have hαv : cq v.1 (k₁ v.1) * α v.1 + cq v.1 (k₂ v.1) = 0 := by
          have hc1 : (c v.1 (k₁ v.1) : ℚ) ≠ 0 := by exact_mod_cast hc v.1
          simp only [hcq, hα]
          rw [mul_div_assoc', mul_neg, mul_comm, neg_div, mul_div_assoc, div_self hc1, mul_one,
            neg_add_cancel]
        rw [substL₂, if_pos h1]
        simp only [map_add, map_mul, aeval_C, aeval_X, algebraMap_eq, hd1, hd2, mul_one]
        rw [mul_add, add_assoc, add_comm (C (cq v.1 (k₁ v.1)) * X v.1), ← add_assoc, ← C_mul,
          ← C_add, hαv, C_0, zero_add]
      · rw [substL₂, if_neg h1, aeval_X]
        simp only [dehom, h1, ite_false]
        split_ifs <;> simp
    rw [hper, coeff_aeval_C_mul_X] at hj
    have hj2 := right_ne_zero_of_mul hj
    obtain ⟨a, ha, haj⟩ := exists_of_coeff_aeval_dehom_ne_zero k₁ k₂ G' hG'supp j hj2
    have hκa' : ∀ v ∈ κ.support, a v = 0 := fun v hv ↦ by
      by_contra h0
      exact hG'supp a ha v (Finsupp.mem_support_iff.mpr h0) (hκR v hv)
    have hE : G.coeff (a + κ) ≠ 0 := by
      have := mem_support_iff.mp ha
      rwa [hG', coeff_zeroOn, if_pos (hG'supp a ha), coeff_hasseDeriv_of_disjoint hκa'] at this
    obtain ⟨z, hzV, hz⟩ := exists_point_of_coeff_ne_zero cq k₁ hcq0 F (a + κ) hE
    refine ⟨fun h k ↦ z (h, k), hzV, (a + κ).filter (fun v ↦ v.2 = k₁ v.1), ?_, ?_⟩
    · unfold blockWeight rothWeight
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      congr 1
      have hκ1 : κ (h, k₁ h) = 0 := by
        by_contra h0
        exact (hκR _ (Finsupp.mem_support_iff.mpr h0)).1 rfl
      rw [← haj]
      simp [Finsupp.filter_apply, Finset.sum_add_distrib, hκ1]
    · rw [map_hasseDeriv]
      exact hz
lemma exists_rat_eq_neg_div (a b : ℤ) (ha : a ≠ 0) :
    ∃ (p : ℤ) (q : ℕ), 0 < q ∧ IsCoprime p (q : ℤ) ∧ (p : ℚ) / q = -(b : ℚ) / a ∧
      (q : ℤ) * Int.gcd a b = |a| := by
  set r : ℚ := Rat.divInt (-b) a with hr
  refine ⟨r.num, r.den, r.den_pos, ?_, ?_, ?_⟩
  · rw [Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  · rw [Rat.num_div_den, hr, Rat.divInt_eq_div]
    push_cast
    ring
  · rw [hr, Rat.den_divInt]
    simp only [ha, ↓reduceIte, Int.gcd_neg]
    have hd : Int.gcd a b ∣ a.natAbs := Int.gcd_dvd_natAbs_left a b
    rw [← Nat.cast_mul, Nat.div_mul_cancel hd, Int.natCast_natAbs]
lemma exists_norm_eq_abs [Nonempty ι] (c : ι → ℤ) : ∃ k, ‖c‖ = |(c k : ℝ)| := by
  obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun b ↦ ‖c b‖₊)
  refine ⟨k, ?_⟩
  rw [Pi.norm_def, hk]
  exact Int.norm_eq_abs _
theorem generalized_roth_lemma (ι : Type*) [Fintype ι] (hn : 2 ≤ Fintype.card ι)
    (m : ℕ) [NeZero m] {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) :
    ∃ C₁ C₂ C₃ : ℝ, 0 < C₁ ∧ 1 < C₂ ∧ 0 < C₃ ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ Fintype.card ι - 1 →
      ∀ d : Fin m → ℕ, (∀ h, 0 < d h) →
        (∀ h h' : Fin m, (h : ℕ) + 1 = h' → C₁ * d h' ≤ d h) →
      ∀ c : Fin m → ι → ℤ, (∀ h, Finset.univ.gcd (c h) = 1) →
        (∀ h, h ≠ 0 → ‖c 0‖ ^ (γ * d 0) ≤ ‖c h‖ ^ (d h : ℝ)) →
        (∀ h, C₂ ^ (((Fintype.card ι : ℝ) - 1) ^ 2 / γ) ≤ ‖c h‖) →
      ∀ P : MvPolynomial (Fin m × ι) ℤ, P ≠ 0 → IsBlockHomogeneous P d →
        (height P : ℝ) ≤ ‖c 0‖ ^ (C₃ * γ * d 0 / ((Fintype.card ι : ℝ) - 1) ^ 2) →
        ∃ x : Fin m → ι → ℚ, (∀ h, ∑ k, (c h k : ℚ) * x h k = 0) ∧
          ∃ i : Fin m × ι →₀ ℕ, blockWeight d i < m * σ ∧
            MvPolynomial.eval (fun p ↦ x p.1 p.2)
              (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv i P)) ≠ 0 := by
  classical
  have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set ε : ℝ := min (m * σ) (1 / 12) / 2 with hεdef
  have hmin : 0 < min (m * σ) (1 / 12) := lt_min (by positivity) (by norm_num)
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 / 12 := by
    have := min_le_right (m * σ) (1 / 12 : ℝ)
    linarith
  have hεσ : ε < m * σ := by
    have := min_le_left (m * σ) (1 / 12 : ℝ)
    linarith
  set ω := rothOmega m ε with hωdef
  have hω : 0 < ω := rothOmega_pos m hε0
  refine ⟨1 / ω, 2 ^ (3 * m / ω), ω, by positivity,
    Real.one_lt_rpow (by norm_num) (by positivity), hω, ?_⟩
  intro γ hγ hγn d hd hC₁ c hc hcH hC₂ P hP hhom hheight
  set N : ℝ := (Fintype.card ι : ℝ) - 1 with hNdef
  have hN : 1 ≤ N := by
    have : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hn
    linarith
  have hN0 : 0 < N := by linarith
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hc0 : ∀ h, c h ≠ 0 := fun h h0 ↦ by
    have := hc h
    rw [h0, (Finset.gcd_eq_zero_iff (s := Finset.univ) (f := (0 : ι → ℤ))).mpr
      (fun _ _ ↦ rfl)] at this
    exact zero_ne_one this
  choose k₁ hk₁ using fun h ↦ exists_norm_eq_abs (c h)
  have hck₁ : ∀ h, c h (k₁ h) ≠ 0 := fun h h0 ↦ hc0 h (by
    have h1 : ‖c h‖ = 0 := by rw [hk₁ h, h0]; simp
    exact norm_eq_zero.mp h1)
  choose k₂ hk₂ hgcd using fun h ↦ exists_gcd_le_rpow hn (c h) (hc h) (k₁ h) (hck₁ h)
  choose p q hq hpq hpqα hqg using fun h ↦ exists_rat_eq_neg_div (c h (k₁ h)) (c h (k₂ h))
    (hck₁ h)
  have hA1 : ∀ h, 1 ≤ ‖c h‖ := fun h ↦ by
    rw [hk₁ h]
    have : (1 : ℤ) ≤ |c h (k₁ h)| := Int.one_le_abs (hck₁ h)
    exact_mod_cast this
  have hq1 : ∀ h, (1 : ℝ) ≤ q h := fun h ↦ by exact_mod_cast hq h
  have hqA : ∀ h, (q h : ℝ) ≤ ‖c h‖ := fun h ↦ by
    have hg : 1 ≤ Int.gcd (c h (k₁ h)) (c h (k₂ h)) :=
      Nat.pos_of_ne_zero (Int.gcd_ne_zero_left (hck₁ h))
    have h1 : ((q h : ℤ) : ℝ) * (Int.gcd (c h (k₁ h)) (c h (k₂ h)) : ℤ) =
        ((|c h (k₁ h)| : ℤ) : ℝ) := by exact_mod_cast hqg h
    push_cast at h1
    rw [hk₁ h, ← h1]
    have : (1 : ℝ) ≤ (Int.gcd (c h (k₁ h)) (c h (k₂ h)) : ℝ) := by exact_mod_cast hg
    nlinarith [hq1 h]
  have hAq : ∀ h, ‖c h‖ ^ (1 / N) ≤ q h := fun h ↦ by
    have h1 : ((q h : ℤ) : ℝ) * (Int.gcd (c h (k₁ h)) (c h (k₂ h)) : ℤ) =
        ((|c h (k₁ h)| : ℤ) : ℝ) := by exact_mod_cast hqg h
    push_cast at h1
    have hg := hgcd h
    rw [hk₁ h]
    set A := |(c h (k₁ h) : ℝ)| with hA
    have hA0 : 0 < A := abs_pos.mpr (by exact_mod_cast hck₁ h)
    have hgpos : (0 : ℝ) < Int.gcd (c h (k₁ h)) (c h (k₂ h)) := by
      exact_mod_cast Nat.pos_of_ne_zero (Int.gcd_ne_zero_left (hck₁ h))
    have hsplit : A = A ^ (1 / N) * A ^ (((Fintype.card ι : ℝ) - 2) / N) := by
      rw [← Real.rpow_add hA0]
      have : 1 / N + ((Fintype.card ι : ℝ) - 2) / N = 1 := by
        field_simp
        rw [hNdef]
        ring
      rw [this, Real.rpow_one]
    have h2 : q h * (Int.gcd (c h (k₁ h)) (c h (k₂ h)) : ℝ) ≤
        q h * A ^ (((Fintype.card ι : ℝ) - 2) / N) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    have h3 : A ^ (1 / N) * A ^ (((Fintype.card ι : ℝ) - 2) / N) ≤
        q h * A ^ (((Fintype.card ι : ℝ) - 2) / N) := by
      calc A ^ (1 / N) * A ^ (((Fintype.card ι : ℝ) - 2) / N) = A := hsplit.symm
        _ = q h * (Int.gcd (c h (k₁ h)) (c h (k₂ h)) : ℝ) := h1.symm
        _ ≤ _ := h2
    exact le_of_mul_le_mul_right h3 (by positivity)
  obtain ⟨Q, hQ0, hQdeg, hQH, hQred⟩ := exists_reduction P hP d hhom c k₁ k₂
    (fun h ↦ (hk₂ h).symm) hck₁
  set γ' := γ / N with hγ'
  have hγ'0 : 0 < γ' := by positivity
  have hγ'1 : γ' ≤ 1 := by rw [hγ', div_le_one hN0]; exact hγn
  have hR1 : ∀ h h' : Fin m, (h : ℕ) + 1 = h' → (d h' : ℝ) ≤ ω * d h := fun h h' hh ↦ by
    have := hC₁ h h' hh
    rw [one_div, inv_mul_le_iff₀ hω] at this
    exact this
  have hR2 : ∀ h, (q 0 : ℝ) ^ (γ' * d 0) ≤ (q h : ℝ) ^ (d h : ℝ) := by
    intro h
    by_cases h0 : h = 0
    · subst h0
      refine Real.rpow_le_rpow_of_exponent_le (hq1 0) ?_
      have : (0 : ℝ) ≤ d 0 := by positivity
      nlinarith
    · calc (q 0 : ℝ) ^ (γ' * d 0) ≤ ‖c 0‖ ^ (γ' * d 0) :=
            Real.rpow_le_rpow (by positivity) (hqA 0) (by positivity)
        _ = (‖c 0‖ ^ (γ * d 0)) ^ (1 / N) := by
            rw [← Real.rpow_mul (by positivity)]
            congr 1
            rw [hγ']
            ring
        _ ≤ (‖c h‖ ^ (d h : ℝ)) ^ (1 / N) :=
            Real.rpow_le_rpow (by positivity) (hcH h h0) (by positivity)
        _ = (‖c h‖ ^ (1 / N)) ^ (d h : ℝ) := by
            rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]
        _ ≤ (q h : ℝ) ^ (d h : ℝ) :=
            Real.rpow_le_rpow (by positivity) (hAq h) (by positivity)
  have hR3 : ∀ h, (2 : ℝ) ^ (3 * m) ≤ (q h : ℝ) ^ (ω * γ') := by
    intro h
    calc (2 : ℝ) ^ (3 * m) = ((2 : ℝ) ^ (3 * m / ω)) ^ (N ^ 2 / γ * (ω * γ' / N)) := by
          rw [← Real.rpow_mul (by norm_num)]
          have : 3 * (m : ℝ) / ω * (N ^ 2 / γ * (ω * γ' / N)) = 3 * m := by
            rw [hγ']
            field_simp
          rw [this]
          norm_cast
      _ = (((2 : ℝ) ^ (3 * m / ω)) ^ (N ^ 2 / γ)) ^ (ω * γ' / N) := by
          rw [← Real.rpow_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_mul (by norm_num)]
      _ ≤ ‖c h‖ ^ (ω * γ' / N) := Real.rpow_le_rpow (by positivity) (hC₂ h) (by positivity)
      _ = (‖c h‖ ^ (1 / N)) ^ (ω * γ') := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1
          ring
      _ ≤ (q h : ℝ) ^ (ω * γ') := Real.rpow_le_rpow (by positivity) (hAq h) (by positivity)
  have hR4 : (height Q : ℝ) ≤ (q 0 : ℝ) ^ (ω * γ' * d 0) := by
    calc (height Q : ℝ) ≤ height P := by exact_mod_cast hQH
      _ ≤ ‖c 0‖ ^ (ω * γ * d 0 / N ^ 2) := hheight
      _ = (‖c 0‖ ^ (1 / N)) ^ (ω * γ' * d 0) := by
          rw [← Real.rpow_mul (by positivity)]
          congr 1
          rw [hγ']
          field_simp
      _ ≤ (q 0 : ℝ) ^ (ω * γ' * d 0) := Real.rpow_le_rpow (by positivity) (hAq 0) (by positivity)
  obtain ⟨j, hjw, hjne⟩ := roth_lemma m ε hε0 hε1 d hd hR1 γ' hγ'0 hγ'1 p q hq hpq hR2 hR3 Q
    hQ0 hQdeg hR4
  have hpt : (fun h ↦ (p h : ℚ) / q h) = fun h ↦ -(c h (k₂ h) : ℚ) / c h (k₁ h) :=
    funext hpqα
  rw [hpt] at hjne
  obtain ⟨x, hx, i, hi, hine⟩ := hQred j hjne
  exact ⟨x, hx, i, by rw [hi]; linarith, hine⟩
end Schmidt
end
-- PenultimateMinimum
section
open Matrix
namespace Schmidt
variable {ι : Type*} [Fintype ι]
lemma dvd_of_forall_dvd_mul {c : ι → ℤ} (hc : Finset.univ.gcd c = 1) {d t : ℤ}
    (h : ∀ j, d ∣ t * c j) : d ∣ t := by
  have h1 : d ∣ Finset.univ.gcd fun j ↦ t * c j := Finset.dvd_gcd fun j _ ↦ h j
  rw [Finset.gcd_mul_left, hc, mul_one] at h1
  exact dvd_normalize_iff.mp h1
lemma dotProduct_self_pos {c : ι → ℤ} (hc : c ≠ 0) : 0 < c ⬝ᵥ c :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i))
    (Ne.symm (dotProduct_self_eq_zero.not.mpr hc))
lemma ne_zero_of_gcd_eq_one {c : ι → ℤ} (hc : Finset.univ.gcd c = 1) : c ≠ 0 := by
  rintro rfl
  have h0 : Finset.univ.gcd (0 : ι → ℤ) = 0 := Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
  rw [h0] at hc
  exact zero_ne_one hc
lemma exists_matrix_of_finrank [DecidableEq ι] {S : Set (ι → ℤ)}
    (hS : Set.finrank ℤ S + 1 = Fintype.card ι) {c : ι → ℤ} (hc : c ≠ 0)
    (hcS : ∀ x ∈ S, c ⬝ᵥ x = 0) (k : ι) :
    ∃ T : Matrix ι ι ℤ, T.det ≠ 0 ∧ (∀ i, T i k = c i) ∧ ∀ j ≠ k, (fun i ↦ T i j) ∈ S := by
  let φ : (ι → ℤ) →ₗ[ℤ] (ι → ℚ) :=
    { toFun := fun x i ↦ (x i : ℚ)
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp }
  have hφ : ∀ x i, φ x i = (x i : ℚ) := fun _ _ ↦ rfl
  have hφinj : Function.Injective φ := fun x y h ↦ by
    ext i
    have := congrFun h i
    rw [hφ, hφ] at this
    exact_mod_cast this
  have hdot : ∀ x y : ι → ℤ, φ x ⬝ᵥ φ y = ((x ⬝ᵥ y : ℤ) : ℚ) := fun x y ↦ by
    simp [dotProduct, hφ]
  obtain ⟨m, f, hfS, hfli, hm⟩ : ∃ (m : ℕ) (f : Fin m → ι → ℚ), (∀ i, f i ∈ φ '' S) ∧
      LinearIndependent ℚ f ∧ m = Module.finrank ℚ (Submodule.span ℚ (φ '' S)) := by
    obtain ⟨f, hfS, -, hfli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (φ '' S)
    exact ⟨_, f, hfS, hfli, rfl⟩
  choose g hgS hg using hfS
  have hcf : φ c ∉ Submodule.span ℚ (Set.range f) := by
    intro hmem
    have key : ∀ u ∈ Submodule.span ℚ (Set.range f), φ c ⬝ᵥ u = 0 := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨i, rfl⟩ := hu
        rw [← hg i, hdot, hcS _ (hgS i)]
        simp
      | zero => simp
      | add u v _ _ hu hv => rw [dotProduct_add, hu, hv, add_zero]
      | smul r u _ hu => rw [dotProduct_smul, hu, smul_zero]
    have h0 := key _ hmem
    rw [dotProduct_self_eq_zero] at h0
    exact hc (hφinj (by simpa using h0))
  have hli : LinearIndependent ℚ (Fin.cons (φ c) f : Fin (m + 1) → ι → ℚ) :=
    linearIndependent_finCons.mpr ⟨hfli, hcf⟩
  have h1 : m + 1 ≤ Fintype.card ι := by
    simpa using hli.fintype_card_le_finrank
  have hmap : ∀ w ∈ Submodule.span ℤ S, φ w ∈ Submodule.span ℚ (φ '' S) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw => exact Submodule.subset_span (Set.mem_image_of_mem _ hw)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
    | smul r u _ hu => rw [map_smul]; exact zsmul_mem hu r
  have h2 : Set.finrank ℤ S ≤ m := by
    let b := Module.finBasis ℤ (Submodule.span ℤ S)
    have hb : LinearIndependent ℚ fun i ↦ φ (b i : ι → ℤ) := by
      have := (b.linearIndependent.map' (Submodule.span ℤ S).subtype
        (Submodule.ker_subtype _)).map' φ (LinearMap.ker_eq_bot.mpr hφinj)
      exact this.localization ℚ (nonZeroDivisors ℤ)
    have hsub : Submodule.span ℚ (Set.range fun i ↦ φ (b i : ι → ℤ)) ≤
        Submodule.span ℚ (φ '' S) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hmap _ (b i).2
    have := Submodule.finrank_mono hsub
    rwa [finrank_span_eq_card hb, Fintype.card_fin, ← hm] at this
  have hcard : Fintype.card ι = Fintype.card (Fin (m + 1)) := by
    rw [Fintype.card_fin]
    omega
  let e₀ : ι ≃ Fin (m + 1) := Fintype.equivOfCardEq hcard
  let e : ι ≃ Fin (m + 1) := (Equiv.swap k (e₀.symm 0)).trans e₀
  have hek : e k = 0 := by simp [e]
  let col : Fin (m + 1) → ι → ℤ := Fin.cons c g
  have hcol : ∀ p, φ (col p) = (Fin.cons (φ c) f : Fin (m + 1) → ι → ℚ) p := by
    intro p
    refine Fin.cases ?_ (fun i ↦ ?_) p
    · simp [col]
    · simp [col, hg]
  refine ⟨Matrix.of fun i j ↦ col (e j) i, ?_, fun i ↦ by simp [hek, col], fun j hj ↦ ?_⟩
  · have hT : LinearIndependent ℚ
        ((Matrix.of fun i j ↦ col (e j) i).map (Int.cast : ℤ → ℚ)).col := by
      have : ((Matrix.of fun i j ↦ col (e j) i).map (Int.cast : ℤ → ℚ)).col =
          (Fin.cons (φ c) f : Fin (m + 1) → ι → ℚ) ∘ e := by
        ext j i
        simp [Matrix.col, ← hcol, hφ]
      rw [this]
      exact hli.comp _ e.injective
    rw [Matrix.linearIndependent_cols_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hT
    have h0 := hT.ne_zero
    intro hdet
    apply h0
    have := congrArg (Int.cast : ℤ → ℚ) hdet
    rw [Int.cast_det] at this
    simpa using this
  · have he : e j ≠ 0 := fun h ↦ hj (e.injective (h.trans hek.symm))
    obtain ⟨p, hp⟩ := Fin.exists_succ_eq_of_ne_zero he
    change col (e j) ∈ S
    rw [← hp]
    simpa [col] using hgS p
lemma vecMul_eq_of_cols [DecidableEq ι] {T : Matrix ι ι ℤ} {c y : ι → ℤ} {k : ι}
    (hTk : ∀ i, T i k = c i) (hT : ∀ j ≠ k, y ⬝ᵥ (fun i ↦ T i j) = 0) :
    y ᵥ* T = (y ⬝ᵥ c) • Pi.single k 1 := by
  ext j
  by_cases hj : j = k
  · subst hj
    simp [vecMul, funext hTk]
  · simpa [hj, vecMul] using hT j hj
lemma dotProduct_self_dvd_det [DecidableEq ι] {T : Matrix ι ι ℤ} {c : ι → ℤ} {k : ι}
    (hc : Finset.univ.gcd c = 1) (hTk : ∀ i, T i k = c i)
    (hT : ∀ j ≠ k, c ⬝ᵥ (fun i ↦ T i j) = 0) : c ⬝ᵥ c ∣ T.det := by
  have h := congrArg (· ᵥ* T.adjugate) (vecMul_eq_of_cols hTk hT)
  simp only [vecMul_vecMul, mul_adjugate, vecMul_smul, vecMul_one, smul_vecMul,
    single_one_vecMul] at h
  refine dvd_of_forall_dvd_mul hc fun j ↦ ⟨T.adjugate k j, ?_⟩
  simpa using congrFun h j
lemma exists_eq_smul_of_finrank [DecidableEq ι] {S : Set (ι → ℤ)}
    (hS : Set.finrank ℤ S + 1 = Fintype.card ι) {c : ι → ℤ} (hc : Finset.univ.gcd c = 1)
    (hcS : ∀ x ∈ S, c ⬝ᵥ x = 0) {y : ι → ℤ} (hyS : ∀ x ∈ S, y ⬝ᵥ x = 0) :
    ∃ μ : ℤ, y = μ • c := by
  have hc0 := ne_zero_of_gcd_eq_one hc
  obtain ⟨k, -⟩ := Function.ne_iff.mp hc0
  obtain ⟨T, hdet, hTk, hTS⟩ := exists_matrix_of_finrank hS hc0 hcS k
  have hcT := vecMul_eq_of_cols (y := c) hTk fun j hj ↦ hcS _ (hTS j hj)
  have hyT := vecMul_eq_of_cols (y := y) hTk fun j hj ↦ hyS _ (hTS j hj)
  have hcc := (dotProduct_self_pos hc0).ne'
  have h0 : ((c ⬝ᵥ c) • y - (y ⬝ᵥ c) • c) ᵥ* T = 0 := by
    rw [sub_vecMul, smul_vecMul, smul_vecMul, hcT, hyT, smul_comm, sub_self]
  have heq := sub_eq_zero.mp (eq_zero_of_vecMul_eq_zero hdet h0)
  have hdvd : c ⬝ᵥ c ∣ y ⬝ᵥ c := dvd_of_forall_dvd_mul hc fun j ↦ ⟨y j, by
    simpa using (congrFun heq j).symm⟩
  obtain ⟨μ, hμ⟩ := hdvd
  refine ⟨μ, funext fun j ↦ mul_left_cancel₀ hcc ?_⟩
  have := congrFun heq j
  simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [this, hμ, mul_assoc]
noncomputable def adjForm [DecidableEq ι] (L : Matrix ι ι ℝ) (y : ι → ℤ) (k : ι) : ℝ :=
  ∑ j, L.adjugate j k * y j
lemma adjForm_eq_det [DecidableEq ι] (L : Matrix ι ι ℝ) (y : ι → ℤ) (k : ι) :
    adjForm L y k = (L.updateRow k fun j ↦ (y j : ℝ)).det := by
  rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
  simp [adjForm, mulVec, dotProduct]
lemma det_mul_dotProduct [DecidableEq ι] (L : Matrix ι ι ℝ) (y x : ι → ℤ) :
    L.det * ((y ⬝ᵥ x : ℤ) : ℝ) = ∑ k, adjForm L y k * eval L x k := by
  have h1 : ∑ k, adjForm L y k * eval L x k =
      ((fun j ↦ (y j : ℝ)) ᵥ* L.adjugate) ⬝ᵥ (L *ᵥ fun j ↦ (x j : ℝ)) := by
    simp [dotProduct, vecMul, adjForm, eval, mul_comm]
  rw [h1, dotProduct_mulVec, vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one, smul_dotProduct]
  simp [dotProduct]
lemma isAlgebraic_adjugate [DecidableEq ι] (L : Matrix ι ι ℝ)
    (hL : ∀ i j, IsAlgebraic ℚ (L i j)) (i j : ι) : IsAlgebraic ℚ (L.adjugate i j) := by
  rw [isAlgebraic_iff_isIntegral, ← mem_integralClosure_iff, adjugate_apply, Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun σ _ ↦ ?_
  rw [Units.smul_def]
  refine Subalgebra.zsmul_mem _ (Subalgebra.prod_mem _ fun l _ ↦ ?_) _
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · rw [mem_integralClosure_iff, ← isAlgebraic_iff_isIntegral]
    exact hL _ _
lemma abs_adjForm_le [DecidableEq ι] (L : Matrix ι ι ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hrank : Set.finrank ℤ (box L a) + 1 = Fintype.card ι) {c : ι → ℤ}
    (hc : Finset.univ.gcd c = 1) (hcbox : ∀ x ∈ box L a, c ⬝ᵥ x = 0) (k : ι) :
    |adjForm L c k| ≤ (Fintype.card ι).factorial * ∏ i ∈ Finset.univ.erase k, a i := by
  have hc0 := ne_zero_of_gcd_eq_one hc
  obtain ⟨T, hdet, hTk, hTS⟩ := exists_matrix_of_finrank hrank hc0 hcbox k
  have hdvd : c ⬝ᵥ c ∣ T.det := dotProduct_self_dvd_det hc hTk fun j hj ↦ hcbox _ (hTS j hj)
  have hcc : 0 < c ⬝ᵥ c := dotProduct_self_pos hc0
  have hccR : (0 : ℝ) < ((c ⬝ᵥ c : ℤ) : ℝ) := by exact_mod_cast hcc
  have hle : ((c ⬝ᵥ c : ℤ) : ℝ) ≤ |(T.det : ℝ)| := by
    have := Int.le_of_dvd (abs_pos.mpr hdet) ((dvd_abs _ _).mpr hdvd)
    exact_mod_cast this
  set P : ℝ := ∏ i ∈ Finset.univ.erase k, a i with hP
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ ↦ (ha i).le
  set N : Matrix ι ι ℝ := L.updateRow k (fun j ↦ (c j : ℝ)) * T.map (Int.cast : ℤ → ℝ) with hN
  have hNdet : N.det = adjForm L c k * (T.det : ℝ) := by
    rw [hN, det_mul, adjForm_eq_det, Int.cast_det]
  have hNk : ∀ j, N k j = ((c ⬝ᵥ (fun i ↦ T i j) : ℤ) : ℝ) := by
    intro j
    simp [hN, Matrix.mul_apply, dotProduct]
  have hNi : ∀ i ≠ k, ∀ j, N i j = eval L (fun l ↦ T l j) i := by
    intro i hi j
    simp [hN, Matrix.mul_apply, eval_apply, Matrix.updateRow_ne hi]
  have hterm : ∀ σ : Equiv.Perm ι, ∏ i, |N i (σ i)| ≤ ((c ⬝ᵥ c : ℤ) : ℝ) * P := by
    intro σ
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    by_cases hσ : σ k = k
    · rw [hσ, hNk k, funext hTk, abs_of_pos hccR]
      refine mul_le_mul_of_nonneg_left ?_ hccR.le
      refine Finset.prod_le_prod (fun i _ ↦ abs_nonneg _) fun i hi ↦ ?_
      have hik := Finset.ne_of_mem_erase hi
      have hσi : σ i ≠ k := fun h ↦ hik (σ.injective (h.trans hσ.symm))
      rw [hNi i hik]
      exact hTS _ hσi i
    · rw [hNk, hcbox _ (hTS _ hσ)]
      simpa using mul_nonneg hccR.le hP0
  have hdetN : |N.det| ≤ (Fintype.card ι).factorial * (((c ⬝ᵥ c : ℤ) : ℝ) * P) := by
    rw [← det_transpose, det_apply']
    calc |∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Nᵀ (σ i) i|
        ≤ ∑ σ : Equiv.Perm ι, |((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, Nᵀ (σ i) i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm ι, ((c ⬝ᵥ c : ℤ) : ℝ) * P := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [abs_mul, hs, one_mul, Finset.abs_prod]
          simpa using hterm σ
      _ = (Fintype.card ι).factorial * (((c ⬝ᵥ c : ℤ) : ℝ) * P) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul]
  have h1 : |adjForm L c k| * ((c ⬝ᵥ c : ℤ) : ℝ) ≤
      (Fintype.card ι).factorial * P * ((c ⬝ᵥ c : ℤ) : ℝ) := calc
    |adjForm L c k| * ((c ⬝ᵥ c : ℤ) : ℝ) ≤ |adjForm L c k| * |(T.det : ℝ)| :=
      mul_le_mul_of_nonneg_left hle (abs_nonneg _)
    _ = |N.det| := by rw [hNdet, abs_mul]
    _ ≤ (Fintype.card ι).factorial * (((c ⬝ᵥ c : ℤ) : ℝ) * P) := hdetN
    _ = (Fintype.card ι).factorial * P * ((c ⬝ᵥ c : ℤ) : ℝ) := by ring
  exact le_of_mul_le_mul_right h1 hccR
theorem size_rpow_le_norm_normal [DecidableEq ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C₇ C₈ C₉ : ℝ, 0 < C₈ ∧ 0 < C₉ ∧ ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∏ i, a i < size a ^ (-ε) → Set.finrank ℤ (box L a) + 1 = Fintype.card ι →
      ∀ c : ι → ℤ, Finset.univ.gcd c = 1 → (∀ x ∈ box L a, c ⬝ᵥ x = 0) → C₇ ≤ ‖c‖ →
        size a ^ C₈ ≤ ‖c‖ ∧ ‖c‖ ≤ size a ^ C₉ := by
  classical
  set F : ℝ := ((Fintype.card ι).factorial : ℝ) with hF
  have hF0 : 0 < F := by
    rw [hF]
    exact_mod_cast Nat.factorial_pos _
  have hLiou : ∀ k, ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ D : ℕ, ∀ x : ι → ℤ, adjForm L x k ≠ 0 →
      c₀ * ‖x‖ ^ (-(D : ℝ)) ≤ |adjForm L x k| := fun k ↦
    exists_le_abs_linearForm (fun j ↦ L.adjugate j k) fun j ↦ isAlgebraic_adjugate L halg j k
  choose c₀ hc₀ D₀ hD₀ using hLiou
  set D : ℕ := ∑ k, (D₀ k + 1) + 1 with hD
  have hDk : ∀ k, D₀ k + 1 ≤ D := fun k ↦ by
    have := Finset.single_le_sum (f := fun k ↦ D₀ k + 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)
    omega
  have hD0 : (D : ℝ) ≠ 0 := by
    rw [hD]
    positivity
  have hy : ∀ E : Finset ι, ∃ y : ι → ℤ,
      (∃ y' : ι → ℤ, y' ≠ 0 ∧ ∀ k ∈ E, adjForm L y' k = 0) →
        y ≠ 0 ∧ ∀ k ∈ E, adjForm L y k = 0 := by
    intro E
    by_cases h : ∃ y' : ι → ℤ, y' ≠ 0 ∧ ∀ k ∈ E, adjForm L y' k = 0
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, fun _ ↦ hy⟩
    · exact ⟨0, fun h' ↦ absurd h' h⟩
  choose y hy using hy
  set Y : ℝ := ∑ E : Finset ι, ‖y E‖ with hY
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  set B : ℝ := ∑ E : Finset ι, |L.det|⁻¹ * ∑ k, |adjForm L (y E) k| with hB
  have hBterm : ∀ E : Finset ι, 0 ≤ |L.det|⁻¹ * ∑ k, |adjForm L (y E) k| := fun E ↦
    mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun E _ ↦ hBterm E
  set S : ℝ := ∑ k, ∑ j, |L k j| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hdetpos : 0 < |L.det| := abs_pos.mpr hL
  set Cb : ℝ := |L.det|⁻¹ * S * F + 1 with hCb
  have hCb1 : 1 ≤ Cb := by
    have : 0 ≤ |L.det|⁻¹ * S * F := by positivity
    linarith
  have hCb0 : 0 < Cb := zero_lt_one.trans_le hCb1
  have hsum0 : 0 ≤ ∑ k, F / c₀ k := Finset.sum_nonneg fun k _ ↦ (div_pos hF0 (hc₀ k)).le
  have hBpow0 : 0 ≤ Cb * (B + 1) ^ (2 / ε) :=
    mul_nonneg hCb0.le (Real.rpow_nonneg (by linarith) _)
  set C₇ : ℝ := 1 + Cb ^ 2 + ∑ k, F / c₀ k + Y + Cb * (B + 1) ^ (2 / ε) with hC₇def
  refine ⟨C₇, ε / (2 * D), 2, by positivity, by norm_num,
    fun a ha hprod hrank c hc hcbox hC₇ ↦ ?_⟩
  have hc0 := ne_zero_of_gcd_eq_one hc
  obtain ⟨k₀, -⟩ := Function.ne_iff.mp hc0
  have : Nonempty ι := ⟨k₀⟩
  have hQ1 : 1 ≤ size a := one_le_size ha
  set Q : ℝ := size a with hQ
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ1
  have hnorm1 : 1 ≤ ‖c‖ := by
    have : 0 ≤ Cb ^ 2 := sq_nonneg _
    linarith
  have hM : ∀ k, |adjForm L c k| ≤ F * ∏ i ∈ Finset.univ.erase k, a i := fun k ↦
    abs_adjForm_le L ha hrank hc hcbox k
  have hprodk : ∀ k, ∏ i ∈ Finset.univ.erase k, a i = (∏ i, a i) / a k := by
    intro k
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), mul_div_cancel_left₀ _ (ha k).ne']
  have hQε : Q ^ (-ε) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hQ1 (by linarith)
  have hMQ : ∀ k, |adjForm L c k| ≤ F * Q := by
    intro k
    refine (hM k).trans (mul_le_mul_of_nonneg_left ?_ hF0.le)
    rw [hprodk, div_eq_mul_inv]
    calc (∏ i, a i) * (a k)⁻¹ ≤ 1 * Q :=
          mul_le_mul (hprod.le.trans hQε) (inv_le_size a k) (inv_nonneg.mpr (ha k).le)
            zero_le_one
      _ = Q := one_mul _
  have hupper : ‖c‖ ≤ Cb * Q := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hCb0.le hQ0.le)).mpr fun j ↦ ?_
    rw [Int.norm_eq_abs]
    have hI := det_mul_dotProduct L c (Pi.single j 1)
    have hcj : ((c ⬝ᵥ Pi.single j 1 : ℤ) : ℝ) = c j := by simp
    have hev : ∀ k, eval L (Pi.single j 1) k = L k j := by
      intro k
      simp [eval_apply, Pi.single_apply]
    simp only [hev, hcj] at hI
    have h1 : |L.det| * |(c j : ℝ)| ≤ F * Q * S := by
      rw [← abs_mul, hI]
      calc |∑ k, adjForm L c k * L k j| ≤ ∑ k, |adjForm L c k| * |L k j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun k _ ↦ (abs_mul _ _).le)
        _ ≤ ∑ k, F * Q * ∑ j, |L k j| := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            exact mul_le_mul (hMQ k) (Finset.single_le_sum (f := fun j ↦ |L k j|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
              (mul_nonneg hF0.le hQ0.le)
        _ = F * Q * S := by rw [Finset.mul_sum]
    calc |(c j : ℝ)| = |L.det|⁻¹ * (|L.det| * |(c j : ℝ)|) := by
          rw [inv_mul_cancel_left₀ hdetpos.ne']
      _ ≤ |L.det|⁻¹ * (F * Q * S) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hdetpos.le)
      _ = (|L.det|⁻¹ * S * F) * Q := by ring
      _ ≤ Cb * Q := mul_le_mul_of_nonneg_right (by linarith) hQ0.le
  have hCbQ : Cb ≤ Q := by
    have h1 : Cb * Cb ≤ Cb * Q := by
      have : Cb * Cb = Cb ^ 2 := (sq Cb).symm
      linarith
    exact le_of_mul_le_mul_left h1 hCb0
  refine ⟨?_, ?_⟩
  swap
  · calc ‖c‖ ≤ Cb * Q := hupper
      _ ≤ Q * Q := mul_le_mul_of_nonneg_right hCbQ hQ0.le
      _ = Q ^ (2 : ℝ) := by rw [Real.rpow_two, sq]
  by_cases hcase : ∃ k, Q ^ (-(ε / 2)) ≤ a k ∧ adjForm L c k ≠ 0
  · obtain ⟨k, hak, hMk⟩ := hcase
    have h1 := hD₀ k c hMk
    have hp2 : 0 < Q ^ (ε / 2) := Real.rpow_pos_of_pos hQ0 _
    have hp1 : 0 < ‖c‖ ^ D₀ k := pow_pos (zero_lt_one.trans_le hnorm1) _
    have h2 : |adjForm L c k| ≤ F * Q ^ (-(ε / 2)) := by
      refine (hM k).trans (mul_le_mul_of_nonneg_left ?_ hF0.le)
      rw [hprodk, div_le_iff₀ (ha k)]
      calc ∏ i, a i ≤ Q ^ (-ε) := hprod.le
        _ = Q ^ (-(ε / 2)) * Q ^ (-(ε / 2)) := by
            rw [← Real.rpow_add hQ0]
            congr 1
            ring
        _ ≤ Q ^ (-(ε / 2)) * a k :=
            mul_le_mul_of_nonneg_left hak (Real.rpow_nonneg hQ0.le _)
    have h3 : Q ^ (ε / 2) ≤ F / c₀ k * ‖c‖ ^ D₀ k := by
      have h12 := h1.trans h2
      rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, Real.rpow_neg hQ0.le] at h12
      have h13 := mul_le_mul_of_nonneg_right h12 (mul_pos hp1 hp2).le
      have e1 : c₀ k * (‖c‖ ^ D₀ k)⁻¹ * (‖c‖ ^ D₀ k * Q ^ (ε / 2)) = c₀ k * Q ^ (ε / 2) := by
        field_simp
      have e2 : F * (Q ^ (ε / 2))⁻¹ * (‖c‖ ^ D₀ k * Q ^ (ε / 2)) = F * ‖c‖ ^ D₀ k := by
        field_simp
      rw [e1, e2] at h13
      rw [div_mul_eq_mul_div, le_div_iff₀ (hc₀ k)]
      linarith
    have h4 : F / c₀ k ≤ ‖c‖ := by
      have := Finset.single_le_sum (f := fun k ↦ F / c₀ k)
        (fun k _ ↦ (div_pos hF0 (hc₀ k)).le) (Finset.mem_univ k)
      have h0 : 0 ≤ Cb ^ 2 := sq_nonneg _
      linarith
    have h5 : Q ^ (ε / 2) ≤ ‖c‖ ^ D := calc
      Q ^ (ε / 2) ≤ F / c₀ k * ‖c‖ ^ D₀ k := h3
      _ ≤ ‖c‖ * ‖c‖ ^ D₀ k := mul_le_mul_of_nonneg_right h4 hp1.le
      _ = ‖c‖ ^ (D₀ k + 1) := (pow_succ' _ _).symm
      _ ≤ ‖c‖ ^ D := pow_le_pow_right₀ hnorm1 (hDk k)
    calc Q ^ (ε / (2 * D)) = (Q ^ (ε / 2)) ^ ((D : ℝ)⁻¹) := by
          rw [← Real.rpow_mul hQ0.le]
          congr 1
          field_simp
      _ ≤ (‖c‖ ^ D) ^ ((D : ℝ)⁻¹) :=
          Real.rpow_le_rpow hp2.le h5 (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = ‖c‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hD0,
            Real.rpow_one]
  · exfalso
    push Not at hcase
    set E : Finset ι := Finset.univ.filter fun k ↦ Q ^ (-(ε / 2)) ≤ a k with hE
    obtain ⟨hy0, hyE⟩ := hy E ⟨c, hc0, fun k hk ↦ hcase k (Finset.mem_filter.mp hk).2⟩
    have hyle : ‖y E‖ ≤ Y :=
      Finset.single_le_sum (f := fun E ↦ ‖y E‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ E)
    have hBE : |L.det|⁻¹ * ∑ k, |adjForm L (y E) k| ≤ B :=
      Finset.single_le_sum (f := fun E ↦ |L.det|⁻¹ * ∑ k, |adjForm L (y E) k|)
        (fun E _ ↦ hBterm E) (Finset.mem_univ E)
    have hQneg0 : 0 ≤ Q ^ (-(ε / 2)) := Real.rpow_nonneg hQ0.le _
    have hdot : ∀ x ∈ box L a, |((y E ⬝ᵥ x : ℤ) : ℝ)| ≤ B * Q ^ (-(ε / 2)) := by
      intro x hx
      have hI := det_mul_dotProduct L (y E) x
      have h1 : |L.det| * |((y E ⬝ᵥ x : ℤ) : ℝ)| ≤
          (∑ k, |adjForm L (y E) k|) * Q ^ (-(ε / 2)) := by
        rw [← abs_mul, hI, Finset.sum_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul]
        by_cases hk : k ∈ E
        · rw [hyE k hk]
          simp
        · have hlt : a k < Q ^ (-(ε / 2)) := by simpa [hE] using hk
          exact mul_le_mul_of_nonneg_left ((hx k).trans hlt.le) (abs_nonneg _)
      calc |((y E ⬝ᵥ x : ℤ) : ℝ)| = |L.det|⁻¹ * (|L.det| * |((y E ⬝ᵥ x : ℤ) : ℝ)|) := by
            rw [inv_mul_cancel_left₀ hdetpos.ne']
        _ ≤ |L.det|⁻¹ * ((∑ k, |adjForm L (y E) k|) * Q ^ (-(ε / 2))) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hdetpos.le)
        _ = (|L.det|⁻¹ * ∑ k, |adjForm L (y E) k|) * Q ^ (-(ε / 2)) := by ring
        _ ≤ B * Q ^ (-(ε / 2)) := mul_le_mul_of_nonneg_right hBE hQneg0
    have hCb2 : 0 ≤ Cb ^ 2 := sq_nonneg _
    by_cases hBQ : B < Q ^ (ε / 2)
    · have hzero : ∀ x ∈ box L a, y E ⬝ᵥ x = 0 := by
        intro x hx
        have h1 : |((y E ⬝ᵥ x : ℤ) : ℝ)| < 1 := by
          refine (hdot x hx).trans_lt ?_
          rw [Real.rpow_neg hQ0.le, ← div_eq_mul_inv, div_lt_one (Real.rpow_pos_of_pos hQ0 _)]
          exact hBQ
        have h2 : |y E ⬝ᵥ x| < 1 := by exact_mod_cast h1
        exact Int.abs_lt_one_iff.mp h2
      obtain ⟨μ, hμ⟩ := exists_eq_smul_of_finrank hrank hc hcbox hzero
      have hμ0 : μ ≠ 0 := by
        rintro rfl
        exact hy0 (by simpa using hμ)
      have hcy : ‖c‖ ≤ ‖y E‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
        refine le_trans ?_ (norm_le_pi_norm (y E) i)
        rw [hμ, Pi.smul_apply, smul_eq_mul, Int.norm_eq_abs, Int.norm_eq_abs, Int.cast_mul,
          abs_mul]
        have h1 : (1 : ℝ) ≤ |(μ : ℝ)| := by exact_mod_cast Int.one_le_abs hμ0
        exact le_mul_of_one_le_left (abs_nonneg _) h1
      linarith
    · push Not at hBQ
      have hQB : Q ≤ (B + 1) ^ (2 / ε) := by
        calc Q = (Q ^ (ε / 2)) ^ (2 / ε) := by
              rw [← Real.rpow_mul hQ0.le]
              have : ε / 2 * (2 / ε) = 1 := by field_simp
              rw [this, Real.rpow_one]
          _ ≤ (B + 1) ^ (2 / ε) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hQ0.le _) (by linarith)
                (div_nonneg zero_le_two hε.le)
      have hfin : ‖c‖ ≤ Cb * (B + 1) ^ (2 / ε) :=
        hupper.trans (mul_le_mul_of_nonneg_left hQB hCb0.le)
      linarith
lemma exists_primitive_normal [DecidableEq ι] {S : Set (ι → ℤ)}
    (hS : Set.finrank ℤ S + 1 = Fintype.card ι) :
    ∃ c : ι → ℤ, Finset.univ.gcd c = 1 ∧ ∀ x ∈ S, c ⬝ᵥ x = 0 := by
  have hι : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let b := Module.finBasis ℤ (Submodule.span ℤ S)
  set r := Module.finrank ℤ (Submodule.span ℤ S) with hr
  have hrS : Set.finrank ℤ S = r := rfl
  let f : (ι → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := fun v i ↦ ∑ l, ((b i : ι → ℤ) l : ℚ) * v l
      map_add' := fun v w ↦ by
        ext i
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun q v ↦ by
        ext i
        simp [Finset.mul_sum, mul_left_comm] }
  have hker : LinearMap.ker f ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hv
  set N : ℤ := ∏ l, ((v l).den : ℤ) with hN
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ ↦ Nat.cast_ne_zero.mpr (v l).den_nz
  let w : ι → ℤ := fun l ↦ (v l).num * ∏ l' ∈ Finset.univ.erase l, ((v l').den : ℤ)
  have hw : ∀ l, (w l : ℚ) = N * v l := fun l ↦ by
    have h1 : N = (v l).den * ∏ l' ∈ Finset.univ.erase l, ((v l').den : ℤ) :=
      (Finset.mul_prod_erase _ _ (Finset.mem_univ l)).symm
    have h2 : v l * (v l).den = (v l).num := Rat.mul_den_eq_num (v l)
    have h3 : w l = (v l).num * ∏ l' ∈ Finset.univ.erase l, ((v l').den : ℤ) := rfl
    rw [h3, h1]
    push_cast
    rw [← h2]
    ring
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv0
    funext l
    have h1 : (N : ℚ) * v l = 0 := by
      rw [← hw l, h0]
      simp
    exact (mul_eq_zero.mp h1).resolve_left (by exact_mod_cast hN0)
  have hwb : ∀ i, w ⬝ᵥ (b i : ι → ℤ) = 0 := fun i ↦ by
    have h1 : ∑ l, ((b i : ι → ℤ) l : ℚ) * v l = 0 := congrFun hv i
    have h2 : ((w ⬝ᵥ (b i : ι → ℤ) : ℤ) : ℚ) = N * ∑ l, ((b i : ι → ℤ) l : ℚ) * v l := by
      simp only [dotProduct, Int.cast_sum, Int.cast_mul, hw, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1, mul_zero] at h2
    exact_mod_cast h2
  have hwS : ∀ x ∈ S, w ⬝ᵥ x = 0 := by
    intro x hx
    let g : Submodule.span ℤ S →ₗ[ℤ] ℤ :=
      { toFun := fun u ↦ w ⬝ᵥ (u : ι → ℤ)
        map_add' := fun u u' ↦ by simp [dotProduct_add]
        map_smul' := fun q u ↦ by
          show w ⬝ᵥ ((q • u : Submodule.span ℤ S) : ι → ℤ) = q • (w ⬝ᵥ (u : ι → ℤ))
          rw [Submodule.coe_smul, dotProduct_smul] }
    have hg : g = 0 := b.ext fun i ↦ hwb i
    exact congrArg (fun g' : Submodule.span ℤ S →ₗ[ℤ] ℤ ↦ g' ⟨x, Submodule.subset_span hx⟩) hg
  obtain ⟨c, hc1, hc2⟩ := Finset.extract_gcd w (Finset.univ_nonempty (α := ι))
  have hg0 : Finset.univ.gcd w ≠ 0 := fun h0 ↦
    hw0 (funext fun l ↦ Finset.gcd_eq_zero_iff.mp h0 l (Finset.mem_univ l))
  refine ⟨c, hc2, fun x hx ↦ ?_⟩
  have h1 := hwS x hx
  have h2 : w ⬝ᵥ x = Finset.univ.gcd w * (c ⬝ᵥ x) := by
    simp only [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [hc1 l (Finset.mem_univ l)]
      ring
  rw [h2] at h1
  exact (mul_eq_zero.mp h1).resolve_left hg0
lemma exists_exponents [Nonempty ι] {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ E : Finset (ι → ℝ), (∀ e ∈ E, (∀ k, |e k| ≤ 2) ∧ ∑ k, e k < -(ε / 2)) ∧
      ∀ a : ι → ℝ, (∀ i, 0 < a i) → ∏ i, a i < size a ^ (-ε) →
        ∃ e ∈ E, ∀ k, a k ≤ size a ^ e k := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  set δ : ℝ := ε / (2 * n) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hnδ : n * δ = ε / 2 := by
    rw [hδ]
    field_simp
  set N : ℤ := ⌈1 / δ⌉ with hN
  refine ⟨((Fintype.piFinset fun _ : ι ↦ Finset.Icc (-N) N).image
    fun z k ↦ δ * (z k : ℝ)).filter fun e ↦ (∀ k, |e k| ≤ 2) ∧ ∑ k, e k < -(ε / 2),
    fun e he ↦ (Finset.mem_filter.mp he).2, fun a ha hprod ↦ ?_⟩
  set Q := size a with hQ
  have hQ1 : 1 ≤ Q := one_le_size ha
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ1
  have hQgt : 1 < Q := by
    by_contra hle
    have hQeq : Q = 1 := le_antisymm (not_lt.mp hle) hQ1
    have h1 : ∀ i, a i = 1 := fun i ↦ by
      have h2 : a i ≤ 1 := hQeq ▸ le_size a i
      have h3 : (a i)⁻¹ ≤ 1 := hQeq ▸ inv_le_size a i
      exact le_antisymm h2 ((inv_le_one₀ (ha i)).mp h3)
    rw [hQeq, Real.one_rpow] at hprod
    simp [h1] at hprod
  have hlQ : 0 < Real.log Q := Real.log_pos hQgt
  set φ : ι → ℝ := fun k ↦ Real.log (a k) / Real.log Q with hφ
  have hφ1 : ∀ k, -1 ≤ φ k ∧ φ k ≤ 1 := fun k ↦ by
    constructor
    · have h1 := Real.log_le_log (inv_pos.mpr hQ0) (inv_size_le ha k)
      rw [Real.log_inv] at h1
      rw [hφ, le_div_iff₀ hlQ]
      linarith
    · rw [hφ, div_le_one hlQ]
      exact Real.log_le_log (ha k) (le_size a k)
  have hφsum : ∑ k, φ k < -ε := by
    have h1 : Real.log (∏ i, a i) < Real.log (Q ^ (-ε)) :=
      Real.log_lt_log (Finset.prod_pos fun i _ ↦ ha i) hprod
    rw [Real.log_prod (fun i _ ↦ (ha i).ne'), Real.log_rpow hQ0] at h1
    rw [hφ, ← Finset.sum_div, div_lt_iff₀ hlQ]
    exact h1
  set z : ι → ℤ := fun k ↦ ⌈φ k / δ⌉ with hz
  have hz1 : ∀ k, φ k ≤ δ * z k := fun k ↦ by
    have h1 := Int.le_ceil (φ k / δ)
    rw [div_le_iff₀ hδ0] at h1
    linarith
  have hz2 : ∀ k, δ * z k < φ k + δ := fun k ↦ by
    have h1 := Int.ceil_lt_add_one (φ k / δ)
    have h2 := mul_lt_mul_of_pos_left h1 hδ0
    have h3 : δ * (φ k / δ + 1) = φ k + δ := by
      field_simp
    rw [h3] at h2
    exact h2
  refine ⟨fun k ↦ δ * (z k : ℝ), Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨z,
    Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩, fun k ↦ ?_, ?_⟩,
    fun k ↦ ?_⟩
  · have h1 : (1 : ℝ) / δ ≤ N := Int.le_ceil _
    have h2 : -(1 / δ) ≤ φ k / δ := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right (hφ1 k).1 hδ0.le
    have h3 : φ k / δ ≤ z k := Int.le_ceil _
    have h4 : (-(N : ℝ)) ≤ z k := by linarith
    exact_mod_cast h4
  · exact Int.ceil_mono (div_le_div_of_nonneg_right (hφ1 k).2 hδ0.le)
  · exact abs_le.mpr ⟨by linarith [(hφ1 k).1, hz1 k], by linarith [(hφ1 k).2, hz2 k]⟩
  · calc ∑ k, δ * (z k : ℝ) < ∑ k, (φ k + δ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hz2 k
      _ = ∑ k, φ k + n * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < -(ε / 2) := by
          rw [hnδ]
          linarith
  · have h1 : a k = Q ^ φ k := by
      have h2 : Real.log Q * φ k = Real.log (a k) := by
        rw [hφ]
        field_simp
      rw [Real.rpow_def_of_pos hQ0, h2, Real.exp_log (ha k)]
    calc a k = Q ^ φ k := h1
      _ ≤ Q ^ (δ * (z k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hQ1 (hz1 k)
lemma exists_box_matrix [DecidableEq ι] (L : Matrix ι ι ℝ) {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    (hrank : Set.finrank ℤ (box L a) + 1 = Fintype.card ι) {c : ι → ℤ} (hc : c ≠ 0)
    (hcbox : ∀ x ∈ box L a, c ⬝ᵥ x = 0) :
    ∃ G : Matrix ι ι ℤ, (∀ k, (fun i ↦ G i k) ∈ box L a) ∧
      ∀ x : ι → ℚ, ∑ k, (c k : ℚ) * x k = 0 → ∃ y : ι → ℚ, ∀ l, x l = ∑ k, (G l k : ℚ) * y k := by
  obtain ⟨k₀, -⟩ := Function.ne_iff.mp hc
  obtain ⟨T, hdet, hTk, hTS⟩ := exists_matrix_of_finrank hrank hc hcbox k₀
  refine ⟨Matrix.of fun i k ↦ if k = k₀ then 0 else T i k, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hk : k = k₀
    · have h1 : (fun i ↦ (Matrix.of fun i k ↦ if k = k₀ then 0 else T i k) i k) =
          (0 : ι → ℤ) := by
        funext i
        simp [hk]
      rw [h1]
      exact zero_mem_box fun i ↦ (ha i).le
    · have h1 : (fun i ↦ (Matrix.of fun i k ↦ if k = k₀ then 0 else T i k) i k) =
          fun i ↦ T i k := by
        funext i
        simp [hk]
      rw [h1]
      exact hTS k hk
  · set Tq : Matrix ι ι ℚ := T.map (Int.cast : ℤ → ℚ) with hTq
    have hdetq : Tq.det ≠ 0 := by
      rw [hTq, ← Int.cast_det]
      exact_mod_cast hdet
    set y : ι → ℚ := Tq⁻¹ *ᵥ x with hy
    have hTy : Tq *ᵥ y = x := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdetq),
        Matrix.one_mulVec]
    have hxl : ∀ l, x l = ∑ k, (T l k : ℚ) * y k := fun l ↦ by
      have h1 := congrFun hTy l
      rw [← h1]
      simp [Matrix.mulVec, dotProduct, hTq]
    have hcol : ∀ k, k ≠ k₀ → ∑ l, (c l : ℚ) * (T l k : ℚ) = 0 := fun k hk ↦ by
      have h1 := hcbox _ (hTS k hk)
      have h2 : ((c ⬝ᵥ (fun i ↦ T i k) : ℤ) : ℚ) = 0 := by
        rw [h1]
        simp
      simpa [dotProduct] using h2
    have hy0 : y k₀ = 0 := by
      have h1 : ∑ l, (c l : ℚ) * x l = ∑ k, (∑ l, (c l : ℚ) * (T l k : ℚ)) * y k := by
        calc ∑ l, (c l : ℚ) * x l = ∑ l, ∑ k, (c l : ℚ) * (T l k : ℚ) * y k :=
              Finset.sum_congr rfl fun l _ ↦ by
                rw [hxl l, Finset.mul_sum]
                exact Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ∑ k, (∑ l, (c l : ℚ) * (T l k : ℚ)) * y k := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun k _ ↦ (Finset.sum_mul _ _ _).symm
      rw [hx, Finset.sum_eq_single k₀ (fun k _ hk ↦ by rw [hcol k hk, zero_mul]) (by simp)] at h1
      have h2 : ∑ l, (c l : ℚ) * (T l k₀ : ℚ) ≠ 0 := by
        have h3 : ∑ l, (c l : ℚ) * (T l k₀ : ℚ) = ((c ⬝ᵥ c : ℤ) : ℚ) := by
          simp [dotProduct, hTk]
        rw [h3]
        exact_mod_cast (dotProduct_self_pos hc).ne'
      exact (mul_eq_zero.mp h1.symm).resolve_left h2
    refine ⟨y, fun l ↦ ?_⟩
    rw [hxl l]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k = k₀
    · simp [hk, hy0]
    · simp [hk]
lemma abs_eval_sum_le (L : Matrix ι ι ℝ) {a : ι → ℝ} {G : Matrix ι ι ℤ}
    (hG : ∀ k, (fun i ↦ G i k) ∈ box L a) {z : ι → ℤ} {B : ℝ} (hz : ∀ k, |(z k : ℝ)| ≤ B)
    (i : ι) : |eval L (fun l ↦ ∑ k, G l k * z k) i| ≤ Fintype.card ι * B * a i := by
  have h1 : eval L (fun l ↦ ∑ k, G l k * z k) i = ∑ k, (z k : ℝ) * eval L (fun l ↦ G l k) i := by
    simp only [eval_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h1]
  calc |∑ k, (z k : ℝ) * eval L (fun l ↦ G l k) i|
      ≤ ∑ k, |(z k : ℝ) * eval L (fun l ↦ G l k) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : ι, B * a i := Finset.sum_le_sum fun k _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hz k) (hG k i) (abs_nonneg _) ((abs_nonneg _).trans (hz k))
    _ = Fintype.card ι * B * a i := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
lemma exists_seq_of_unbounded {α : Type*} (p : α → Prop) (N F : α → ℝ) (K : ℝ)
    (h : ∀ H : ℝ, ∃ x, p x ∧ H < N x) :
    ∃ x : ℕ → α, (∀ h, p (x h)) ∧ (∀ h, K < N (x h)) ∧ ∀ h, F (x h) < N (x (h + 1)) := by
  choose g hg hgN using h
  let x : ℕ → α := fun n ↦ Nat.rec (g K) (fun _ y ↦ g (max K (F y))) n
  refine ⟨x, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ (le_max_right _ _).trans_lt (hgN _)⟩
  · cases h <;> exact hg _
  · cases h with
    | zero => exact hgN K
    | succ n => exact (le_max_left _ _).trans_lt (hgN _)
lemma exists_degrees {m : ℕ} (lam : Fin m → ℝ) (hlam : ∀ h, 0 < lam h) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (d : Fin m → ℕ) (Λ : ℝ), 0 < Λ ∧
      ∀ h, 0 < d h ∧ Λ ≤ d h * lam h ∧ d h * lam h ≤ (1 + σ) * Λ := by
  set Λ : ℝ := (∑ h, lam h + 1) / σ with hΛ
  have hsum : 0 ≤ ∑ h, lam h := Finset.sum_nonneg fun h _ ↦ (hlam h).le
  have hΛ0 : 0 < Λ := div_pos (by linarith) hσ
  have hle : ∀ h, lam h ≤ σ * Λ := fun h ↦ by
    have h1 : σ * Λ = ∑ h, lam h + 1 := by
      rw [hΛ]
      field_simp
    have h2 := Finset.single_le_sum (f := lam) (fun h _ ↦ (hlam h).le) (Finset.mem_univ h)
    linarith
  refine ⟨fun h ↦ ⌈Λ / lam h⌉₊, Λ, hΛ0, fun h ↦
    ⟨Nat.ceil_pos.mpr (div_pos hΛ0 (hlam h)), ?_, ?_⟩⟩
  · have h1 := Nat.le_ceil (Λ / lam h)
    rwa [div_le_iff₀ (hlam h)] at h1
  · have h1 := Nat.ceil_lt_add_one (div_pos hΛ0 (hlam h)).le
    have h2 : (⌈Λ / lam h⌉₊ : ℝ) * lam h ≤ (Λ / lam h + 1) * lam h :=
      mul_le_mul_of_nonneg_right h1.le (hlam h).le
    rw [add_mul, div_mul_cancel₀ _ (hlam h).ne', one_mul] at h2
    linarith [hle h]
lemma prod_abs_pow_le [Nonempty ι] {ε σ : ℝ} (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hσε : 42 * (Fintype.card ι : ℝ) ^ 3 * σ ≤ ε) (e : ι → ℝ) (he : ∀ k, |e k| ≤ 2)
    (hesum : ∑ k, e k < -(ε / 2)) {m : ℕ} {B : ℝ} (hB : 1 ≤ B) (Q : Fin m → ℝ)
    (hQ : ∀ h, 1 < Q h) (d : Fin m → ℕ) (hd : ∀ h, 0 < d h) {Λ : ℝ} (hΛ : 0 < Λ)
    (hdΛ : ∀ h, Λ ≤ d h * Real.log (Q h) ∧ d h * Real.log (Q h) ≤ (1 + σ) * Λ)
    (j : Fin m × ι →₀ ℕ) (hjdeg : ∀ h, ∑ k, j (h, k) ≤ d h)
    (hjβ : ∀ k, |∑ h, (j (h, k) : ℝ) / d h - m / Fintype.card ι| ≤
      3 * Fintype.card ι * m * σ)
    (U : Fin m × ι → ℝ) (hU : ∀ h k, |U (h, k)| ≤ B * Q h ^ e k) :
    ∏ p, |U p| ^ j p ≤
      B ^ (∑ h, d h) * Real.exp (-(m / Fintype.card ι * Λ * (ε / 6))) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  set μ : ℝ := m / n with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hB0 : 0 < B := by linarith
  have hQ0 : ∀ h, 0 < Q h := fun h ↦ by linarith [hQ h]
  set t : ℝ := n ^ 2 * σ with ht
  have ht0 : 0 ≤ t := by positivity
  have hσt : σ ≤ t := by
    have h0 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
    calc σ = 1 * σ := (one_mul _).symm
      _ ≤ n ^ 2 * σ := mul_le_mul_of_nonneg_right h0 hσ.le
  have hmn : (m : ℝ) = μ * n := by
    rw [hμ]
    field_simp
  have h1 : ∏ p, |U p| ^ j p ≤ ∏ p : Fin m × ι, (B * Q p.1 ^ e p.2) ^ j p :=
    Finset.prod_le_prod (fun p _ ↦ by positivity) fun p _ ↦
      pow_le_pow_left₀ (abs_nonneg _) (hU p.1 p.2) _
  have h2 : ∏ p : Fin m × ι, (B * Q p.1 ^ e p.2) ^ j p = B ^ (∑ p, j p) *
      Real.exp (∑ k, e k * ∑ h, (j (h, k) : ℝ) * Real.log (Q h)) := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Real.exp_sum]
    congr 1
    rw [Fintype.prod_prod_type, Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun h _ ↦ ?_
    rw [Real.rpow_def_of_pos (hQ0 h), ← Real.exp_nat_mul]
    congr 1
    ring
  have h3 : B ^ (∑ p, j p) ≤ B ^ (∑ h, d h) := by
    refine pow_le_pow_right₀ hB ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun h _ ↦ hjdeg h
  have hS : ∀ k, |∑ h, (j (h, k) : ℝ) * Real.log (Q h) - Λ * μ| ≤ Λ * μ * (7 * t) := by
    intro k
    set s : ℝ := ∑ h, (j (h, k) : ℝ) / d h with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun h _ ↦ by positivity
    have hterm : ∀ h, (j (h, k) : ℝ) * Real.log (Q h) =
        (j (h, k) : ℝ) / d h * (d h * Real.log (Q h)) := fun h ↦ by
      have : (d h : ℝ) ≠ 0 := by exact_mod_cast (hd h).ne'
      field_simp
    have hlow : Λ * s ≤ ∑ h, (j (h, k) : ℝ) * Real.log (Q h) := by
      rw [hs, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      rw [hterm, mul_comm]
      exact mul_le_mul_of_nonneg_left (hdΛ h).1 (by positivity)
    have hup : ∑ h, (j (h, k) : ℝ) * Real.log (Q h) ≤ (1 + σ) * Λ * s := by
      rw [hs, Finset.mul_sum]
      refine Finset.sum_le_sum fun h _ ↦ ?_
      rw [hterm, mul_comm ((1 + σ) * Λ)]
      exact mul_le_mul_of_nonneg_left (hdΛ h).2 (by positivity)
    have hβ := abs_le.mp (hjβ k)
    have e3 : 3 * n * (m : ℝ) * σ = μ * (3 * t) := by
      rw [hmn, ht]
      ring
    rw [e3] at hβ
    have hΛμ : 0 ≤ Λ * μ := by positivity
    have hprod : (1 + σ) * (1 + 3 * t) ≤ 1 + 7 * t := by
      nlinarith [mul_le_mul_of_nonneg_right hσ1 ht0]
    rw [abs_le]
    constructor
    · have : Λ * (μ - μ * (3 * t)) ≤ Λ * s := mul_le_mul_of_nonneg_left (by linarith) hΛ.le
      nlinarith
    · have h4 : (1 + σ) * Λ * s ≤ (1 + σ) * Λ * (μ + μ * (3 * t)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : (1 + σ) * Λ * (μ + μ * (3 * t)) = Λ * μ * ((1 + σ) * (1 + 3 * t)) := by ring
      have h6 := mul_le_mul_of_nonneg_left hprod hΛμ
      linarith
  have h4 : ∑ k, e k * ∑ h, (j (h, k) : ℝ) * Real.log (Q h) ≤ -(μ * Λ * (ε / 6)) := by
    have hΛμ : 0 ≤ Λ * μ := by positivity
    have hk : ∀ k, e k * ∑ h, (j (h, k) : ℝ) * Real.log (Q h) ≤
        e k * (Λ * μ) + 2 * (Λ * μ * (7 * t)) := by
      intro k
      have h5 : e k * (∑ h, (j (h, k) : ℝ) * Real.log (Q h) - Λ * μ) ≤
          2 * (Λ * μ * (7 * t)) := by
        calc e k * (∑ h, (j (h, k) : ℝ) * Real.log (Q h) - Λ * μ)
            ≤ |e k * (∑ h, (j (h, k) : ℝ) * Real.log (Q h) - Λ * μ)| := le_abs_self _
          _ = |e k| * |∑ h, (j (h, k) : ℝ) * Real.log (Q h) - Λ * μ| := abs_mul _ _
          _ ≤ 2 * (Λ * μ * (7 * t)) :=
              mul_le_mul (he k) (hS k) (abs_nonneg _) zero_le_two
      linarith
    calc ∑ k, e k * ∑ h, (j (h, k) : ℝ) * Real.log (Q h)
        ≤ ∑ k, (e k * (Λ * μ) + 2 * (Λ * μ * (7 * t))) := Finset.sum_le_sum fun k _ ↦ hk k
      _ = (Λ * μ) * (∑ k, e k) + n * (2 * (Λ * μ * (7 * t))) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          ring
      _ ≤ (Λ * μ) * (-(ε / 2)) + (Λ * μ) * (ε / 3) := by
          have h6 : n * (2 * (Λ * μ * (7 * t))) = (Λ * μ) * (14 * n ^ 3 * σ) := by
            rw [ht]
            ring
          rw [h6]
          have h7 : 14 * n ^ 3 * σ ≤ ε / 3 := by linarith
          exact add_le_add (mul_le_mul_of_nonneg_left hesum.le hΛμ)
            (mul_le_mul_of_nonneg_left h7 hΛμ)
      _ = -(μ * Λ * (ε / 6)) := by ring
  calc ∏ p, |U p| ^ j p ≤ ∏ p : Fin m × ι, (B * Q p.1 ^ e p.2) ^ j p := h1
    _ = B ^ (∑ p, j p) * Real.exp (∑ k, e k * ∑ h, (j (h, k) : ℝ) * Real.log (Q h)) := h2
    _ ≤ B ^ (∑ h, d h) * Real.exp (-(μ * Λ * (ε / 6))) :=
        mul_le_mul h3 (Real.exp_le_exp.mpr h4) (Real.exp_pos _).le (by positivity)
lemma abs_eval_lt_one [Nonempty ι] {ε σ : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hσε : 42 * (Fintype.card ι : ℝ) ^ 3 * σ ≤ ε) (e : ι → ℝ) (he : ∀ k, |e k| ≤ 2)
    (hesum : ∑ k, e k < -(ε / 2)) {m : ℕ} (hm : 0 < m) {C₅ B : ℝ} (hC₅ : 1 ≤ C₅) (hB : 1 ≤ B)
    (Q : Fin m → ℝ) (hQ : ∀ h, 1 < Q h) (d : Fin m → ℕ) (hd : ∀ h, 0 < d h) {Λ lam : ℝ}
    (hΛ : 0 < Λ)
    (hlam : 12 * Fintype.card ι * Real.log (2 ^ Fintype.card ι * C₅ * B) / ε < lam)
    (hQlam : ∀ h, lam ≤ Real.log (Q h))
    (hdΛ : ∀ h, Λ ≤ d h * Real.log (Q h) ∧ d h * Real.log (Q h) ≤ (1 + σ) * Λ)
    (F : MvPolynomial (Fin m × ι) ℝ) (hFdeg : ∀ j ∈ F.support, ∀ h, ∑ k, j (h, k) ≤ d h)
    (hFcoeff : ∀ j, |F.coeff j| ≤ C₅ ^ (∑ h, d h))
    (hFβ : ∀ j, F.coeff j ≠ 0 → ∀ k, |∑ h, (j (h, k) : ℝ) / d h - m / Fintype.card ι| ≤
      3 * Fintype.card ι * m * σ)
    (U : Fin m × ι → ℝ) (hU : ∀ h k, |U (h, k)| ≤ B * Q h ^ e k) :
    |MvPolynomial.eval U F| < 1 := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hn1 : 1 ≤ n := by
    rw [hn]
    exact_mod_cast Fintype.card_pos
  set A : ℝ := 2 ^ Fintype.card ι * C₅ * B with hA
  have hA1 : 1 ≤ A := by
    have h2 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ one_le_two
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h2 hC₅) hB
  have hA0 : 0 < A := by linarith
  have hlogA : 0 ≤ Real.log A := Real.log_nonneg hA1
  have hlam0 : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  set D : ℕ := ∑ h, d h with hD
  set E : ℝ := Real.exp (-(m / n * Λ * (ε / 6))) with hE
  have hC₅0 : 0 < C₅ := by linarith
  have hB0 : 0 < B := by linarith
  have hmono : ∀ j ∈ F.support, |F.coeff j * ∏ p, U p ^ j p| ≤ C₅ ^ D * (B ^ D * E) := by
    intro j hj
    rw [abs_mul, Finset.abs_prod]
    simp_rw [abs_pow]
    exact mul_le_mul (hFcoeff j) (prod_abs_pow_le hσ hσ1 hσε e he hesum hB Q hQ d hd hΛ hdΛ j
      (hFdeg j hj) (hFβ j (MvPolynomial.mem_support_iff.mp hj)) U hU)
      (Finset.prod_nonneg fun p _ ↦ by positivity) (by positivity)
  have h1 := abs_eval_le_of_block F d hFdeg U (by positivity) hmono
  have h2 : (2 : ℝ) ^ (Fintype.card ι * ∑ h, d h) * (C₅ ^ D * (B ^ D * E)) = A ^ D * E := by
    rw [hA, mul_pow, mul_pow, ← pow_mul]
    ring
  rw [h2] at h1
  refine h1.trans_lt ?_
  have h3 : A ^ D = Real.exp (D * Real.log A) := by
    rw [Real.exp_nat_mul, Real.exp_log hA0]
  rw [h3, hE, ← Real.exp_add, Real.exp_lt_one_iff]
  have hDle : (D : ℝ) ≤ m * (2 * Λ / lam) := by
    rw [hD, Nat.cast_sum]
    calc ∑ h, (d h : ℝ) ≤ ∑ _h : Fin m, 2 * Λ / lam := Finset.sum_le_sum fun h _ ↦ by
          rw [le_div_iff₀ hlam0]
          have h4 : (d h : ℝ) * lam ≤ d h * Real.log (Q h) :=
            mul_le_mul_of_nonneg_left (hQlam h) (Nat.cast_nonneg _)
          have h5 := (hdΛ h).2
          nlinarith
      _ = m * (2 * Λ / lam) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have key : 2 * Real.log A / lam < ε / (6 * n) := by
    rw [div_lt_div_iff₀ hlam0 (by positivity)]
    have h6 : 12 * n * Real.log A < lam * ε := by rwa [div_lt_iff₀ hε] at hlam
    linarith
  have hmΛ : 0 < (m : ℝ) * Λ := by positivity
  calc (D : ℝ) * Real.log A + -(m / n * Λ * (ε / 6))
      ≤ m * (2 * Λ / lam) * Real.log A + -(m / n * Λ * (ε / 6)) := by
        have := mul_le_mul_of_nonneg_right hDle hlogA
        linarith
    _ = (m * Λ) * (2 * Real.log A / lam) - (m * Λ) * (ε / (6 * n)) := by
        field_simp
        ring
    _ < 0 := by
        have := mul_lt_mul_of_pos_left key hmΛ
        linarith
def IsGoodPair (L : Matrix ι ι ℝ) (ε : ℝ) (e : ι → ℝ) (x : (ι → ℝ) × (ι → ℤ)) : Prop :=
  (∀ i, 0 < x.1 i) ∧ ∏ i, x.1 i < size x.1 ^ (-ε) ∧
    Set.finrank ℤ (box L x.1) + 1 = Fintype.card ι ∧ (∀ k, x.1 k ≤ size x.1 ^ e k) ∧
    Finset.univ.gcd x.2 = 1 ∧ ∀ y ∈ box L x.1, x.2 ⬝ᵥ y = 0
theorem norm_normal_le_of_exponents [DecidableEq ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn : 2 ≤ Fintype.card ι) (e : ι → ℝ) (he : ∀ k, |e k| ≤ 2) (hesum : ∑ k, e k < -(ε / 2)) :
    ∃ H : ℝ, ∀ a : ι → ℝ, (∀ i, 0 < a i) → ∏ i, a i < size a ^ (-ε) →
      Set.finrank ℤ (box L a) + 1 = Fintype.card ι → (∀ k, a k ≤ size a ^ e k) →
      ∀ c : ι → ℤ, Finset.univ.gcd c = 1 → (∀ x ∈ box L a, c ⬝ᵥ x = 0) → ‖c‖ ≤ H := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn2 : (2 : ℝ) ≤ n := by
    rw [hn_def]
    exact_mod_cast hn
  have hn12 : 0 < (n - 1) ^ 2 := by
    have : 0 < n - 1 := by linarith
    positivity
  obtain ⟨C₇, C₈, C₉, hC₈, hC₉, hsize⟩ := size_rpow_le_norm_normal L hL halg hε
  set σ : ℝ := ε / (42 * n ^ 3) with hσ_def
  have hn3 : (8 : ℝ) ≤ n ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hn2 3
    norm_num at this
    exact this
  have hσ : 0 < σ := by positivity
  have hσε : 42 * n ^ 3 * σ ≤ ε := by
    rw [hσ_def]
    field_simp
    exact le_refl _
  have hσ1 : σ < 1 := by
    rw [hσ_def, div_lt_one (by positivity)]
    linarith
  obtain ⟨C₄, hpoly⟩ := polynomial_theorem L hL halg hσ
  set m : ℕ := ⌊C₄⌋₊ + 1 with hm_def
  have hmC : C₄ < m := by
    rw [hm_def]
    push_cast
    exact Nat.lt_floor_add_one C₄
  have hm0 : 0 < m := Nat.succ_pos _
  have : NeZero m := ⟨hm0.ne'⟩
  obtain ⟨C₅, hC₅, hpoly⟩ := hpoly m hmC
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hroth⟩ := generalized_roth_lemma ι hn m hσ hσ1
  set γ : ℝ := min 1 (C₈ / (2 * C₉)) with hγ_def
  have hγ0 : 0 < γ := lt_min one_pos (by positivity)
  have hγ1 : γ ≤ n - 1 := (min_le_left _ _).trans (by linarith)
  have hγC : γ * (2 * C₉) ≤ C₈ := by
    have h1 : γ ≤ C₈ / (2 * C₉) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at h1
  set B : ℝ := n ^ 2 / σ with hB_def
  have hB1 : 1 ≤ B := by
    rw [hB_def, one_le_div hσ]
    nlinarith
  set A : ℝ := 2 ^ Fintype.card ι * C₅ * B with hA_def
  have hA1 : 1 ≤ A := by
    have h2 : (1 : ℝ) ≤ 2 ^ Fintype.card ι := one_le_pow₀ one_le_two
    have h3 : 1 ≤ 2 ^ Fintype.card ι * C₅ := one_le_mul_of_one_le_of_one_le h2 hC₅
    exact one_le_mul_of_one_le_of_one_le h3 hB1
  have hC₅0 : 0 < C₅ := by linarith
  have hlogC₅ : 0 ≤ Real.log C₅ := Real.log_nonneg hC₅
  set lam : ℝ := max (12 * n * Real.log A / ε)
    (2 * m * Real.log C₅ * (n - 1) ^ 2 / (C₈ * C₃ * γ)) + 1 with hlam_def
  have hlamA : 12 * n * Real.log A / ε < lam := by
    rw [hlam_def]
    exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hlamC : 2 * m * Real.log C₅ * (n - 1) ^ 2 / (C₈ * C₃ * γ) < lam := by
    rw [hlam_def]
    exact (le_max_right _ _).trans_lt (lt_add_one _)
  have hlam0 : 0 < lam := by
    have h1 : 0 ≤ 12 * n * Real.log A / ε := by
      have := Real.log_nonneg hA1
      positivity
    linarith
  set C₁' : ℝ := max C₁ 1 with hC₁'_def
  have hC₁' : 1 ≤ C₁' := le_max_right _ _
  set K : ℝ := max C₇ (max (C₂ ^ ((n - 1) ^ 2 / γ)) (Real.exp (lam * C₉))) with hK_def
  by_contra hcon
  have hunb : ∀ H : ℝ, ∃ x, IsGoodPair L ε e x ∧ H < ‖x.2‖ := by
    intro H
    by_contra h
    refine hcon ⟨H, fun a ha hprod hrank hea c hc hcbox ↦ ?_⟩
    by_contra hlt
    exact h ⟨(a, c), ⟨ha, hprod, hrank, hea, hc, hcbox⟩, not_le.mp hlt⟩
  obtain ⟨xs, hxs, hxK, hxF⟩ := exists_seq_of_unbounded (IsGoodPair L ε e) (fun x ↦ ‖x.2‖)
    (fun x ↦ size x.1 ^ (2 * C₁' * C₉)) K hunb
  set a : Fin m → ι → ℝ := fun h ↦ (xs h).1 with ha_def
  set c : Fin m → ι → ℤ := fun h ↦ (xs h).2 with hc_def
  set Q : Fin m → ℝ := fun h ↦ size (a h) with hQ_def
  have hapos : ∀ h i, 0 < a h i := fun h ↦ (hxs h).1
  have hQ1 : ∀ h, 1 ≤ Q h := fun h ↦ one_le_size (hapos h)
  have hQ0 : ∀ h, 0 < Q h := fun h ↦ zero_lt_one.trans_le (hQ1 h)
  have hcK : ∀ h, K < ‖c h‖ := fun h ↦ hxK h
  have hnorm : ∀ h, Q h ^ C₈ ≤ ‖c h‖ ∧ ‖c h‖ ≤ Q h ^ C₉ := fun h ↦ by
    obtain ⟨h1, h2, h3, -, h5, h6⟩ := hxs h
    exact hsize _ h1 h2 h3 _ h5 h6 ((le_max_left _ _).trans (hcK h).le)
  have hrpow : ∀ h (t : ℝ), Q h ^ t = Real.exp (Real.log (Q h) * t) := fun h t ↦
    Real.rpow_def_of_pos (hQ0 h) t
  have hlamQ : ∀ h, lam < Real.log (Q h) := fun h ↦ by
    have h1 : Real.exp (lam * C₉) < Q h ^ C₉ :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt ((hcK h).trans_le (hnorm h).2)
    rw [hrpow, Real.exp_lt_exp] at h1
    exact lt_of_mul_lt_mul_right h1 hC₉.le
  set lq : Fin m → ℝ := fun h ↦ Real.log (Q h) with hlq_def
  have hlq0 : ∀ h, 0 < lq h := fun h ↦ hlam0.trans (hlamQ h)
  have hQgt : ∀ h, 1 < Q h := fun h ↦ by
    by_contra hle
    have h1 : Q h = 1 := le_antisymm (not_lt.mp hle) (hQ1 h)
    have h0 : 0 < Real.log (Q h) := hlq0 h
    rw [h1, Real.log_one] at h0
    exact lt_irrefl _ h0
  have hstep : ∀ h h' : Fin m, (h : ℕ) + 1 = h' → 2 * C₁' * lq h ≤ lq h' := by
    intro h h' hh'
    have h1 : Q h ^ (2 * C₁' * C₉) < ‖c h'‖ := by
      have h2 : size (xs h).1 ^ (2 * C₁' * C₉) < ‖(xs ((h : ℕ) + 1)).2‖ := hxF h
      rw [hh'] at h2
      exact h2
    have h3 := h1.trans_le (hnorm h').2
    rw [hrpow, hrpow, Real.exp_lt_exp] at h3
    have h4 : 2 * C₁' * lq h * C₉ < lq h' * C₉ := by
      calc 2 * C₁' * lq h * C₉ = Real.log (Q h) * (2 * C₁' * C₉) := by ring
        _ < lq h' * C₉ := h3
    exact (lt_of_mul_lt_mul_right h4 hC₉.le).le
  obtain ⟨d, Λ, hΛ, hd⟩ := exists_degrees lq hlq0 hσ
  have hd0 : ∀ h, 0 < d h := fun h ↦ (hd h).1
  have hdΛ : ∀ h, Λ ≤ d h * lq h ∧ d h * lq h ≤ (1 + σ) * Λ := fun h ↦ (hd h).2
  have hdΛ2 : ∀ h, d h * lq h ≤ 2 * Λ := fun h ↦ (hdΛ h).2.trans (by nlinarith)
  obtain ⟨P, hP0, hPhom, hPht, hPi⟩ := hpoly d hd0
  have hDle : ((∑ h, d h : ℕ) : ℝ) * lam ≤ 2 * m * Λ := by
    rw [Nat.cast_sum, Finset.sum_mul]
    calc ∑ h, (d h : ℝ) * lam ≤ ∑ _h : Fin m, 2 * Λ := Finset.sum_le_sum fun h _ ↦
          (mul_le_mul_of_nonneg_left (hlamQ h).le (Nat.cast_nonneg _)).trans (hdΛ2 h)
      _ = 2 * m * Λ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hr1 : ∀ h h' : Fin m, (h : ℕ) + 1 = h' → C₁ * d h' ≤ d h := by
    intro h h' hh'
    have h4 : C₁' * d h' * (2 * lq h) ≤ d h * (2 * lq h) := by
      calc C₁' * d h' * (2 * lq h) = d h' * (2 * C₁' * lq h) := by ring
        _ ≤ d h' * lq h' := mul_le_mul_of_nonneg_left (hstep h h' hh') (Nat.cast_nonneg _)
        _ ≤ 2 * Λ := hdΛ2 h'
        _ ≤ d h * (2 * lq h) := by linarith [(hdΛ h).1]
    have h5 := le_of_mul_le_mul_right h4 (by linarith [hlq0 h])
    calc C₁ * d h' ≤ C₁' * d h' := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
      _ ≤ d h := h5
  have hgcd : ∀ h, Finset.univ.gcd (c h) = 1 := fun h ↦ (hxs h).2.2.2.2.1
  have hr2 : ∀ h : Fin m, h ≠ 0 → ‖c 0‖ ^ (γ * d 0) ≤ ‖c h‖ ^ (d h : ℝ) := by
    intro h _
    calc ‖c 0‖ ^ (γ * d 0) ≤ (Q 0 ^ C₉) ^ (γ * d 0) :=
          Real.rpow_le_rpow (norm_nonneg _) (hnorm 0).2 (by positivity)
      _ = Real.exp (lq 0 * (C₉ * (γ * d 0))) := by
          rw [← Real.rpow_mul (hQ0 0).le, hrpow]
      _ ≤ Real.exp (lq h * (C₈ * d h)) := by
          rw [Real.exp_le_exp]
          have h1 := hdΛ2 0
          have h2 := (hdΛ h).1
          calc lq 0 * (C₉ * (γ * d 0)) = (d 0 * lq 0) * (γ * C₉) := by ring
            _ ≤ (2 * Λ) * (γ * C₉) := mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = Λ * (γ * (2 * C₉)) := by ring
            _ ≤ Λ * C₈ := mul_le_mul_of_nonneg_left hγC hΛ.le
            _ ≤ (d h * lq h) * C₈ := mul_le_mul_of_nonneg_right h2 hC₈.le
            _ = lq h * (C₈ * d h) := by ring
      _ = (Q h ^ C₈) ^ (d h : ℝ) := by
          rw [← Real.rpow_mul (hQ0 h).le, hrpow]
      _ ≤ ‖c h‖ ^ (d h : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hQ0 h).le _) (hnorm h).1 (Nat.cast_nonneg _)
  have hr3 : ∀ h, C₂ ^ ((n - 1) ^ 2 / γ) ≤ ‖c h‖ := fun h ↦
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hcK h).le
  have hr4 : (height P : ℝ) ≤ ‖c 0‖ ^ (C₃ * γ * d 0 / (n - 1) ^ 2) := by
    have hkey : ((∑ h, d h : ℕ) : ℝ) * Real.log C₅ ≤
        lq 0 * (C₈ * (C₃ * γ * d 0 / (n - 1) ^ 2)) := by
      have e1 : lq 0 * (C₈ * (C₃ * γ * d 0 / (n - 1) ^ 2)) =
          d 0 * lq 0 * (C₈ * C₃ * γ) / (n - 1) ^ 2 := by ring
      rw [e1, le_div_iff₀ hn12]
      have hlamC' : 2 * m * Real.log C₅ * (n - 1) ^ 2 < lam * (C₈ * C₃ * γ) := by
        rwa [div_lt_iff₀ (by positivity)] at hlamC
      have h0 : 0 ≤ (d 0 : ℝ) * lq 0 := mul_nonneg (Nat.cast_nonneg _) (hlq0 0).le
      have e2 : ((∑ h, d h : ℕ) : ℝ) * Real.log C₅ * (n - 1) ^ 2 * lam ≤
          d 0 * lq 0 * (C₈ * C₃ * γ) * lam := by
        calc ((∑ h, d h : ℕ) : ℝ) * Real.log C₅ * (n - 1) ^ 2 * lam
            = (((∑ h, d h : ℕ) : ℝ) * lam) * (Real.log C₅ * (n - 1) ^ 2) := by ring
          _ ≤ (2 * m * Λ) * (Real.log C₅ * (n - 1) ^ 2) :=
              mul_le_mul_of_nonneg_right hDle (by positivity)
          _ ≤ (2 * m * (d 0 * lq 0)) * (Real.log C₅ * (n - 1) ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_left (hdΛ 0).1 (by positivity)
          _ = (d 0 * lq 0) * (2 * m * Real.log C₅ * (n - 1) ^ 2) := by ring
          _ ≤ (d 0 * lq 0) * (lam * (C₈ * C₃ * γ)) := mul_le_mul_of_nonneg_left hlamC'.le h0
          _ = d 0 * lq 0 * (C₈ * C₃ * γ) * lam := by ring
      exact le_of_mul_le_mul_right e2 hlam0
    calc (height P : ℝ) ≤ C₅ ^ (∑ h, d h) := hPht
      _ = Real.exp ((∑ h, d h : ℕ) * Real.log C₅) := by
          rw [Real.exp_nat_mul, Real.exp_log hC₅0]
      _ ≤ Real.exp (lq 0 * (C₈ * (C₃ * γ * d 0 / (n - 1) ^ 2))) := Real.exp_le_exp.mpr hkey
      _ = (Q 0 ^ C₈) ^ (C₃ * γ * d 0 / (n - 1) ^ 2) := by
          rw [← Real.rpow_mul (hQ0 0).le, hrpow]
      _ ≤ ‖c 0‖ ^ (C₃ * γ * d 0 / (n - 1) ^ 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (hQ0 0).le _) (hnorm 0).1 (by positivity)
  obtain ⟨x, hx, i, hi, hxi⟩ := hroth γ hγ0 hγ1 d hd0 hr1 c hgcd hr2 hr3 P hP0 hPhom hr4
  have hG : ∀ h, ∃ G : Matrix ι ι ℤ, (∀ k, (fun i ↦ G i k) ∈ box L (a h)) ∧
      ∀ x : ι → ℚ, ∑ k, (c h k : ℚ) * x k = 0 →
        ∃ y : ι → ℚ, ∀ l, x l = ∑ k, (G l k : ℚ) * y k := fun h ↦
    exists_box_matrix L (hapos h) (hxs h).2.2.1 (ne_zero_of_gcd_eq_one (hgcd h))
      (hxs h).2.2.2.2.2
  choose G hGbox hGspan using hG
  choose y hy using fun h ↦ hGspan h (x h) (hx h)
  have hxi' : MvPolynomial.eval
      (fun p : Fin m × ι ↦ ∑ k, (G p.1 p.2 k : ℚ) * (fun q : Fin m × ι ↦ y q.1 q.2) (p.1, k))
      (MvPolynomial.map (Int.castRingHom ℚ) (hasseDeriv i P)) ≠ 0 := by
    have h1 : (fun p : Fin m × ι ↦ x p.1 p.2) =
        fun p ↦ ∑ k, (G p.1 p.2 k : ℚ) * y p.1 k := funext fun p ↦ hy p.1 p.2
    rwa [h1] at hxi
  obtain ⟨z, i', hz, hi', hzne⟩ := exists_int_point P d hd0 hPhom G i
    (fun q : Fin m × ι ↦ y q.1 q.2) hxi' (B := n / σ) (by positivity)
  have hi'2 : blockWeight d i' < 2 * m * σ := by
    have h1 : (Fintype.card ι : ℝ) / (n / σ) = σ := by
      rw [← hn_def]
      field_simp
    rw [h1] at hi'
    linarith
  set x' : Fin m → ι → ℤ := fun h l ↦ ∑ k, G h l k * z (h, k) with hx'_def
  obtain ⟨hα, hβ⟩ := hPi i'
  set F : MvPolynomial (Fin m × ι) ℝ := linExpand L (hasseDeriv i' P) with hF_def
  set U : Fin m × ι → ℝ := fun p ↦ eval L (x' p.1) p.2 with hU_def
  have hUF : MvPolynomial.eval U F =
      ((MvPolynomial.eval (fun p : Fin m × ι ↦ x' p.1 p.2) (hasseDeriv i' P) : ℤ) : ℝ) :=
    eval_linExpand L hL _ x'
  have hge : 1 ≤ |MvPolynomial.eval U F| := by
    rw [hUF, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hzne
  have hFdeg : ∀ j ∈ F.support, ∀ h, ∑ k, j (h, k) ≤ d h := by
    intro j hj h
    have h1 := ((hPhom.hasseDeriv i').aeval_blockLin (A := ℝ) fun _ ↦ L⁻¹).sum_eq
      (MvPolynomial.mem_support_iff.mp hj) h
    rw [h1]
    exact Nat.sub_le _ _
  have hU : ∀ h k, |U (h, k)| ≤ B * Q h ^ e k := by
    intro h k
    have h1 := abs_eval_sum_le L (hGbox h) (z := fun k' ↦ z (h, k')) (B := n / σ)
      (fun k' ↦ hz (h, k')) k
    have h2 : (Fintype.card ι : ℝ) * (n / σ) = B := by
      rw [hB_def, ← hn_def]
      ring
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left ((hxs h).2.2.2.1 k) (by linarith))
  have hlt : |MvPolynomial.eval U F| < 1 :=
    abs_eval_lt_one hε hσ hσ1.le hσε e he hesum hm0 hC₅ hB1 Q hQgt d hd0 hΛ hlamA
      (fun h ↦ (hlamQ h).le) hdΛ F hFdeg hα (hβ hi'2) U hU
  linarith
theorem norm_normal_le [DecidableEq ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, ∀ a : ι → ℝ, (∀ i, 0 < a i) → ∏ i, a i < size a ^ (-ε) →
      Set.finrank ℤ (box L a) + 1 = Fintype.card ι →
      ∀ c : ι → ℤ, Finset.univ.gcd c = 1 → (∀ x ∈ box L a, c ⬝ᵥ x = 0) → ‖c‖ ≤ H := by
  classical
  by_cases hn : 2 ≤ Fintype.card ι
  · have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    have hε' : 0 < min ε 1 := lt_min hε one_pos
    obtain ⟨E, hE, hEa⟩ := exists_exponents (ι := ι) hε' (min_le_right _ _)
    have key : ∀ e, e ∈ E → ∃ H : ℝ, ∀ a : ι → ℝ, (∀ i, 0 < a i) →
        ∏ i, a i < size a ^ (-(min ε 1)) →
        Set.finrank ℤ (box L a) + 1 = Fintype.card ι → (∀ k, a k ≤ size a ^ e k) →
        ∀ c : ι → ℤ, Finset.univ.gcd c = 1 → (∀ x ∈ box L a, c ⬝ᵥ x = 0) → ‖c‖ ≤ H :=
      fun e heE ↦ norm_normal_le_of_exponents L hL halg hε' (min_le_right _ _) hn e (hE e heE).1
        (hE e heE).2
    choose! Hf hHf using key
    obtain ⟨M, hM⟩ := (E.image Hf).exists_le
    refine ⟨M, fun a ha hprod hrank c hc hcbox ↦ ?_⟩
    have hprod' : ∏ i, a i < size a ^ (-(min ε 1)) :=
      hprod.trans_le (Real.rpow_le_rpow_of_exponent_le (one_le_size ha)
        (neg_le_neg (min_le_left _ _)))
    obtain ⟨e, heE, hea⟩ := hEa a ha hprod'
    exact (hHf e heE a ha hprod' hrank hea c hc hcbox).trans
      (hM _ (Finset.mem_image_of_mem _ heE))
  · refine ⟨1, fun a _ _ _ c hc _ ↦ ?_⟩
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    have huniv : (Finset.univ : Finset ι) = {i} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ _, fun j _ ↦ Subsingleton.elim j i⟩
    rw [huniv, Finset.gcd_singleton, ← Int.abs_eq_normalize] at hc
    rw [Int.norm_eq_abs]
    exact_mod_cast hc.le
theorem parallelepiped_theorem_of_rank [DecidableEq ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (ι → ℤ), (∀ c ∈ T, c ≠ 0) ∧ ∃ Q₀ : ℝ, ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∏ i, a i < size a ^ (-ε) → Q₀ ≤ size a → Set.finrank ℤ (box L a) + 1 = Fintype.card ι →
      ∃ c ∈ T, ∀ x ∈ box L a, c ⬝ᵥ x = 0 := by
  classical
  obtain ⟨H, hH⟩ := norm_normal_le L hL halg hε
  refine ⟨(Fintype.piFinset fun _ : ι ↦ Finset.Icc (-⌊H⌋) ⌊H⌋).filter (· ≠ 0), fun c hc ↦
    (Finset.mem_filter.mp hc).2, 0, fun a ha hprod _ hrank ↦ ?_⟩
  obtain ⟨c, hc, hcbox⟩ := exists_primitive_normal hrank
  refine ⟨c, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_,
    ne_zero_of_gcd_eq_one hc⟩, hcbox⟩
  have h1 : |(c i : ℝ)| ≤ H := by
    rw [← Int.norm_eq_abs]
    exact (norm_le_pi_norm c i).trans (hH a ha hprod hrank c hc hcbox)
  rw [abs_le] at h1
  rw [Finset.mem_Icc]
  refine ⟨?_, Int.le_floor.mpr h1.2⟩
  have h2 : -c i ≤ ⌊H⌋ := Int.le_floor.mpr (by push_cast; linarith)
  linarith
end Schmidt
end
-- Parallelepiped
section
open Matrix
namespace Schmidt
variable {ι : Type*} [Fintype ι]
theorem parallelepiped_theorem [LinearOrder ι] [Nontrivial ι] (L : Matrix ι ι ℝ) (hL : L.det ≠ 0)
    (halg : ∀ i j, IsAlgebraic ℚ (L i j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (ι → ℤ), (∀ c ∈ T, c ≠ 0) ∧ ∃ Q₀ : ℝ, ∀ a : ι → ℝ, (∀ i, 0 < a i) →
      ∏ i, a i < size a ^ (-ε) → Q₀ ≤ size a → ∃ c ∈ T, ∀ x ∈ box L a, c ⬝ᵥ x = 0 := by
  classical
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hε' : 0 < ε / (2 * (Fintype.card ι : ℝ) ^ 3) := by positivity
  obtain ⟨Φ, hΦ, hS1⟩ := exists_compound_box L hL hε
  have hS2 (m : ℕ) := parallelepiped_theorem_of_rank (compound L m) (compound_det_ne_zero L hL m)
    (isAlgebraic_compound L halg m) hε'
  choose T hT Q hQ using hS2
  set Q₁ := ∑ m ∈ Finset.range (Fintype.card ι), |Q m| with hQ₁_def
  have hQ₁ : ∀ m < Fintype.card ι, Q m ≤ Q₁ := fun m hm ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun m ↦ |Q m|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hm))
  obtain ⟨Q₀, hQ₀⟩ := hS1 Q₁
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hc₀ : (Pi.single i₀ 1 : ι → ℤ) ≠ 0 := by simp
  refine ⟨insert (Pi.single i₀ 1) ((Finset.range (Fintype.card ι)).biUnion
    fun m ↦ (T m).image (Φ m)), ?_, Q₀, ?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact hc₀
    · obtain ⟨m, -, hc⟩ := Finset.mem_biUnion.mp hc
      obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hc
      exact hΦ m c'
  · intro a ha hprod hsize
    by_cases hbox : ∃ x ∈ box L a, x ≠ 0
    · obtain ⟨m, -, hmn, b, hb, hbprod, hbsize, hrank, hb'⟩ := hQ₀ a ha hprod hsize hbox
      have hcard : Fintype.card (Set.powersetCard ι m) = (Fintype.card ι).choose m := by
        simpa [Nat.card_eq_fintype_card] using Set.powersetCard.card ι m
      obtain ⟨c, hcT, hc⟩ := hQ m b hb hbprod ((hQ₁ m hmn).trans hbsize) (by rw [hrank, hcard])
      exact ⟨Φ m c, Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨m, Finset.mem_range.mpr hmn, Finset.mem_image_of_mem _ hcT⟩), hb' c (hT m c hcT) hc⟩
    · push Not at hbox
      refine ⟨Pi.single i₀ 1, Finset.mem_insert_self _ _, fun x hx ↦ ?_⟩
      rw [hbox x hx, dotProduct_zero]
end Schmidt
end
open OMA.S_mo_23163
-- Adapted from the cubic case by Suaffeng. Here B is an arbitrary prime above two.
open Finset
open MvPolynomial

namespace Tower
variable {B : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L12 (via LTS Wiki)
lemma tower_pow (b : ℕ → ℝ) (n : ℕ)
    (hstep : ∀ j < n, 0 < j → b (j + 1) ^ B = b j)
    (j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    b n ^ B ^ (n - j) = b j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n + 1
    · subst j
      simp
    · have hle : j ≤ n := by omega
      have hn : 0 < n := by omega
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, pow_succ', pow_mul, hstep n (Nat.lt_succ_self _) hn]
      exact ih (fun k hk => hstep k (hk.trans (Nat.lt_succ_self _))) j hj hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L28 (via LTS Wiki)
def radix {n : ℕ} (e : Fin n → Fin B) : ℕ :=
  ∑ i : Fin n, (e i).val * B ^ i.val

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L31 (via LTS Wiki)
theorem radix_succ {n : ℕ} (e : Fin (n + 1) → Fin B) :
    radix e = (e 0).val + B * radix (fun i : Fin n => e i.succ) := by
  simp only [radix, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ac_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L38 (via LTS Wiki)
theorem radix_lt {n : ℕ} (e : Fin n → Fin B) : radix e < B ^ n := by
  induction n with
  | zero => simp [radix]
  | succ n ih =>
    rw [radix_succ, pow_succ]
    have ht := ih (fun i : Fin n => e i.succ)
    have h0 := (e 0).isLt
    rw [mul_comm (B ^ n)]
    exact lt_of_lt_of_le (show (e 0).val + B * radix (fun i : Fin n => e i.succ) < B * (radix (fun i : Fin n => e i.succ) + 1) from by rw [mul_add, mul_one]; omega) (Nat.mul_le_mul_left B ht)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L47 (via LTS Wiki)
theorem radix_injective (n : ℕ) : Function.Injective (radix (B := B) (n := n)) := by
  induction n with
  | zero =>
    intro e f _
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    intro e f heq
    rw [radix_succ, radix_succ] at heq
    have he := (e 0).isLt
    have hf := (f 0).isLt
    have hhead : (e 0).val = (f 0).val := by
      have hh := congrArg (fun t : ℕ => t % B) heq
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hf] using hh
    have htail :
        radix (fun i : Fin n => e i.succ) = radix (fun i : Fin n => f i.succ) := by
      rw [hhead] at heq
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (Nat.add_left_cancel heq)
    funext i
    refine Fin.cases ?_ (fun j => congrFun (ih htail) j) i
    exact Fin.ext hhead

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L65 (via LTS Wiki)
theorem tower_basis {n : ℕ} (b : ℕ → ℝ)
    (hstep : ∀ j < n, 0 < j → b (j + 1) ^ B = b j)
    (hdeg : (minpoly ℚ (b n)).natDegree = B ^ n) :
    LinearIndependent ℚ (fun e : Fin n → Fin B => ∏ i : Fin n, b (n - i.val) ^ (e i).val) := by
  have hp := linearIndependent_pow (K := ℚ) (b n)
  let g : (Fin n → Fin B) → Fin ((minpoly ℚ (b n)).natDegree) :=
    fun e => ⟨radix e, by rw [hdeg]; exact radix_lt e⟩
  have hg : Function.Injective g := fun _ _ h => radix_injective (B := B) n (congrArg Fin.val h)
  have hform : (fun e : Fin n → Fin B => ∏ i : Fin n, b (n - i.val) ^ (e i).val) =
      (fun i : Fin ((minpoly ℚ (b n)).natDegree) => b n ^ i.val) ∘ g := by
    funext e
    change (∏ i : Fin n, b (n - i.val) ^ (e i).val) = b n ^ radix e
    rw [radix, ← prod_pow_eq_pow_sum]
    apply prod_congr rfl
    intro i _
    have hpow := tower_pow b n hstep (n - i.val) (by omega) (by omega)
    rw [show n - (n - i.val) = i.val by omega] at hpow
    rw [← hpow, ← pow_mul, Nat.mul_comm]
  rw [hform]
  exact hp.comp g hg

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L86 (via LTS Wiki)
abbrev HomogeneousPolynomial (n : ℕ) := MvPolynomial (Option (Fin n)) ℚ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L88 (via LTS Wiki)
abbrev NormalIndex (n : ℕ) := ((Option (Fin n)) →₀ ℕ) × (Fin n →₀ ℕ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L90 (via LTS Wiki)
def offDegree {n : ℕ} (e : Option (Fin n) →₀ ℕ) : ℕ :=
  ∑ i : Fin n, e (some i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L93 (via LTS Wiki)
theorem offDegree_add {n : ℕ} (e f : Option (Fin n) →₀ ℕ) :
    offDegree (e + f) = offDegree e + offDegree f := by
  simp [offDegree, sum_add_distrib]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L97 (via LTS Wiki)
theorem offDegree_single_some {n : ℕ} (i : Fin n) (k : ℕ) :
    offDegree (Finsupp.single (some i) k) = k := by
  classical
  simp [offDegree, Finsupp.single_apply]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L102 (via LTS Wiki)
noncomputable def normalAtom {n : ℕ} (q : Fin n → HomogeneousPolynomial n) (a : NormalIndex n) :
    HomogeneousPolynomial n :=
  monomial a.1 1 * ∏ i : Fin n, q i ^ a.2 i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L106 (via LTS Wiki)
def normalIndices (B : ℕ) {n : ℕ} (d : ℕ) : Set (NormalIndex n) :=
  {a | (∀ i : Fin n, a.1 (some i) < B) ∧ a.1.degree + B * a.2.degree = d}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L109 (via LTS Wiki)
noncomputable def normalSpan (B : ℕ) {n : ℕ} (q : Fin n → HomogeneousPolynomial n) (d : ℕ) :
    Submodule ℚ (HomogeneousPolynomial n) :=
  Submodule.span ℚ (normalAtom q '' normalIndices B d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L113 (via LTS Wiki)
theorem normalSpan_mul_relation {n d : ℕ} (q : Fin n → HomogeneousPolynomial n)
    {f : HomogeneousPolynomial n} (hf : f ∈ normalSpan B q d) (i : Fin n) :
    f * q i ∈ normalSpan B q (d + B) := by
  classical
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨r, e⟩, ⟨hr, hd⟩, rfl⟩ := hf
    apply Submodule.subset_span
    refine ⟨(r, e + Finsupp.single i 1), ⟨hr, ?_⟩, ?_⟩
    · change r.degree + B * (e + Finsupp.single i 1).degree = d + B
      rw [map_add, Finsupp.degree_single]
      change r.degree + B * e.degree = d at hd
      rw [mul_add, mul_one]
      omega
    · have hprod : (∏ j : Fin n, q j ^ Finsupp.single i (1 : ℕ) j) = q i := by
        rw [Finset.prod_eq_single i]
        · simp
        · intro j _ hji
          simp [hji.symm]
        · simp
      simp only [normalAtom, Finsupp.add_apply, pow_add,
        prod_mul_distrib, hprod, mul_assoc]
  | zero =>
    simp
  | add f g _ _ hf hg =>
    rw [add_mul]
    exact Submodule.add_mem _ hf hg
  | smul a f _ hf =>
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ a hf

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L143 (via LTS Wiki)
theorem normalMonomial {n : ℕ} (hB : 1 < B) (q tail : Fin n → HomogeneousPolynomial n)
    (hrel : ∀ i, (X (some i) : HomogeneousPolynomial n) ^ B = q i + tail i)
    (htail : ∀ i, ∀ e ∈ (tail i).support, e.degree = B ∧ offDegree e < B)
    (r : Option (Fin n) →₀ ℕ) :
    monomial r (1 : ℚ) ∈ normalSpan B q r.degree := by
  classical
  generalize hm : offDegree r = m
  induction m using Nat.strong_induction_on generalizing r with
  | h m ih =>
    by_cases hbounded : ∀ i : Fin n, r (some i) < B
    · apply Submodule.subset_span
      refine ⟨(r, 0), ⟨hbounded, ?_⟩, ?_⟩
      · change r.degree + B * (0 : Fin n →₀ ℕ).degree = r.degree
        simp
      · simp [normalAtom]
    · obtain ⟨i, hi⟩ := not_forall.mp hbounded
      let r' := r - Finsupp.single (some i) B
      have hsum : r' + Finsupp.single (some i) B = r :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (le_of_not_gt hi))
      have hmass : offDegree r' + B = m := by
        rw [← hm, ← hsum, offDegree_add, offDegree_single_some]
      have hdeg : r'.degree + B = r.degree := by
        rw [← hsum, map_add, Finsupp.degree_single]
      have hd' : offDegree r' < m := by omega
      have hq := normalSpan_mul_relation q (ih _ hd' r' rfl) i
      rw [hdeg] at hq
      have ht : monomial r' (1 : ℚ) * tail i ∈ normalSpan B q r.degree := by
        rw [← (tail i).support_sum_monomial_coeff, mul_sum]
        apply Submodule.sum_mem
        intro e he
        obtain ⟨hedeg, hemass⟩ := htail i e he
        have hsmall : offDegree (r' + e) < m := by
          rw [offDegree_add]
          omega
        have hnormal := ih _ hsmall (r' + e) rfl
        rw [map_add, hedeg, hdeg] at hnormal
        rw [monomial_mul, one_mul]
        simpa [MvPolynomial.smul_monomial] using
          (normalSpan B q r.degree).smul_mem (coeff e (tail i)) hnormal
      rw [← hsum, monomial_add_single, hrel, mul_add]
      simpa only [hsum] using (normalSpan B q r.degree).add_mem hq ht

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L185 (via LTS Wiki)
theorem normalPolynomial {n d : ℕ} (hB : 1 < B) (q tail : Fin n → HomogeneousPolynomial n)
    (hrel : ∀ i, (X (some i) : HomogeneousPolynomial n) ^ B = q i + tail i)
    (htail : ∀ i, ∀ e ∈ (tail i).support, e.degree = B ∧ offDegree e < B)
    (f : HomogeneousPolynomial n) (hf : f.IsHomogeneous d) :
    f ∈ normalSpan B q d := by
  classical
  rw [← f.support_sum_monomial_coeff]
  apply Submodule.sum_mem
  intro r hr
  have hr_normal := normalMonomial hB q tail hrel htail r
  have hrdeg : r.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hr)
  rw [hrdeg] at hr_normal
  simpa [MvPolynomial.smul_monomial] using
    (normalSpan B q d).smul_mem (coeff r f) hr_normal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L202 (via LTS Wiki)
theorem normalFiber_ne_zero {n d : ℕ} (point : Fin n → ℝ)
    (hind : LinearIndependent ℚ (fun e : Fin n → Fin B =>
      ∏ i : Fin n, point i ^ (e i).val))
    (fiber : Finset (NormalIndex n)) (e : Fin n →₀ ℕ)
    (hgraded : ∀ a ∈ fiber, a ∈ normalIndices B d)
    (hindex : ∀ a ∈ fiber, a.2 = e)
    (c : NormalIndex n → ℚ) (a₀ : NormalIndex n) (ha₀ : a₀ ∈ fiber) (hc₀ : c a₀ ≠ 0) :
    (∑ a ∈ fiber, (c a : ℝ) * ∏ i : Fin n, point i ^ a.1 (some i)) ≠ 0 := by
  classical
  let digits (a : fiber) : Fin n → Fin B :=
    fun i => ⟨a.val.1 (some i), (hgraded a.val a.property).1 i⟩
  have hinj : Function.Injective digits := by
    intro a b hab
    have he : a.val.2 = b.val.2 := (hindex _ a.property).trans (hindex _ b.property).symm
    have ha := (hgraded _ a.property).2
    have hb := (hgraded _ b.property).2
    change a.val.1.degree + B * a.val.2.degree = d at ha
    change b.val.1.degree + B * b.val.2.degree = d at hb
    rw [he] at ha
    have hd : a.val.1.degree = b.val.1.degree := by omega
    have hs (i : Fin n) : a.val.1 (some i) = b.val.1 (some i) :=
      congrArg Fin.val (congrFun hab i)
    simp only [Finsupp.degree_eq_sum, Fintype.sum_option, hs] at hd
    apply Subtype.ext
    apply Prod.ext _ he
    ext i
    cases i with
    | none => omega
    | some i => exact hs i
  intro hzero
  apply hc₀
  have hzero' : (∑ a : fiber, c a.val • ∏ i : Fin n, point i ^ (digits a i).val) = 0 := by
    simp only [digits, Algebra.smul_def, Finset.univ_eq_attach]
    change (∑ a ∈ fiber.attach, (c a.val : ℝ) * ∏ i : Fin n, point i ^ a.val.1 (some i)) = 0
    exact (Finset.sum_attach fiber (fun a =>
      (c a : ℝ) * ∏ i : Fin n, point i ^ a.1 (some i))).trans hzero
  exact Fintype.linearIndependent_iff.mp (hind.comp digits hinj)
    (fun a : fiber => c a.val) hzero' ⟨a₀, ha₀⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L241 (via LTS Wiki)
noncomputable def radialEval {σ : Type} (v : σ → ℝ) :
    MvPolynomial σ ℝ →+* Polynomial ℝ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L245 (via LTS Wiki)
theorem radialEval_monomial {σ : Type} (v : σ → ℝ) (e : σ →₀ ℕ) (c : ℝ) :
    radialEval v (monomial e c) =
      Polynomial.monomial e.degree (c * ∏ i ∈ e.support, v i ^ e i) := by
  change eval₂ Polynomial.C (fun i => Polynomial.C (v i) * Polynomial.X) (monomial e c) = _
  rw [eval₂_monomial]
  simp_rw [mul_pow, ← map_pow]
  rw [Finsupp.prod, prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, ← Finsupp.degree_apply,
    ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L254 (via LTS Wiki)
theorem support_of_radialCoeff {σ : Type} (p : MvPolynomial σ ℝ) (v : σ → ℝ) (k : ℕ)
    (hne : (radialEval v p).coeff k ≠ 0) : ∃ e ∈ p.support, e.degree = k := by
  by_contra hnone
  apply hne
  rw [← p.support_sum_monomial_coeff, map_sum, Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro e he
  rw [radialEval_monomial, Polynomial.coeff_monomial, if_neg]
  exact fun h => hnone ⟨e, he, h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L264 (via LTS Wiki)
noncomputable def lineEval {σ : Type} (point dir : σ → ℝ) :
    MvPolynomial σ ℚ →+* Polynomial ℝ :=
  eval₂Hom (Polynomial.C.comp (algebraMap ℚ ℝ))
    (fun i => Polynomial.C (point i) + Polynomial.C (dir i) * Polynomial.X)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L269 (via LTS Wiki)
noncomputable def towerLine {n : ℕ} (point dir : Fin n → ℝ) :
    HomogeneousPolynomial n →+* Polynomial ℝ :=
  lineEval (Option.elim · 1 point) (Option.elim · 0 dir)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L273 (via LTS Wiki)
theorem towerLine_monomial_const {n : ℕ} (point dir : Fin n → ℝ)
    (r : Option (Fin n) →₀ ℕ) :
    (towerLine point dir (monomial r 1)).coeff 0 = ∏ i : Fin n, point i ^ r (some i) := by
  change Polynomial.constantCoeff (towerLine point dir (monomial r 1)) = _
  simp only [towerLine, lineEval, eval₂Hom_monomial, map_one, one_mul]
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp [Fintype.prod_option]
  apply prod_congr rfl
  intro i _
  change Polynomial.constantCoeff (((Polynomial.C (point i) + Polynomial.C (dir i) *
    Polynomial.X) ^ r (some i))) = _
  rw [map_pow, map_add, map_mul]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L287 (via LTS Wiki)
theorem normalAtom_lineCoeff {n k : ℕ} (q : Fin n → HomogeneousPolynomial n)
    (point dir : Fin n → ℝ)
    (hq0 : ∀ i, (towerLine point dir (q i)).coeff 0 = 0)
    (a : NormalIndex n) (hk : k ≤ a.2.degree) :
    (towerLine point dir (normalAtom q a)).coeff k =
      if a.2.degree = k then
        (∏ i : Fin n, point i ^ a.1 (some i)) *
          ∏ i : Fin n, (towerLine point dir (q i)).coeff 1 ^ a.2 i
      else 0 := by
  let ψ := towerLine point dir
  let T (i : Fin n) := (ψ (q i)).divX
  have hsplit (i : Fin n) : ψ (q i) = Polynomial.X * T i := by
    simpa [T, ψ, hq0 i] using (Polynomial.X_mul_divX_add (ψ (q i))).symm
  have hexpand :
      ψ (normalAtom q a) = Polynomial.X ^ a.2.degree *
        (ψ (monomial a.1 1) * ∏ i : Fin n, T i ^ a.2 i) := by
    rw [normalAtom, map_mul, map_prod]
    simp_rw [map_pow, hsplit, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    ac_rfl
  change (ψ (normalAtom q a)).coeff k = _
  rw [hexpand, Polynomial.coeff_X_pow_mul']
  by_cases h : a.2.degree = k
  · rw [if_pos h, if_pos (le_of_eq h), Nat.sub_eq_zero_of_le hk]
    change Polynomial.constantCoeff (ψ (monomial a.1 1) * ∏ i : Fin n, T i ^ a.2 i) = _
    rw [map_mul, map_prod]
    simp_rw [map_pow, show Polynomial.constantCoeff (ψ (monomial a.1 1)) =
      ∏ i : Fin n, point i ^ a.1 (some i) from towerLine_monomial_const point dir a.1]
    simp [T, ψ, Polynomial.coeff_divX]
  · rw [if_neg h, if_neg (by omega : ¬ a.2.degree ≤ k)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L317 (via LTS Wiki)
theorem normalLine_nonzero {n d : ℕ} (q : Fin n → HomogeneousPolynomial n)
    (point : Fin n → ℝ)
    (hind : LinearIndependent ℚ (fun e : Fin n → Fin B =>
      ∏ i : Fin n, point i ^ (e i).val))
    (hq0 : ∀ dir i, (towerLine point dir (q i)).coeff 0 = 0)
    (hq1 : Function.Surjective (fun dir : Fin n → ℝ =>
      fun i : Fin n => (towerLine point dir (q i)).coeff 1))
    (f : HomogeneousPolynomial n) (hf : f ≠ 0) (hnormal : f ∈ normalSpan B q d) :
    ∃ (dir : Fin n → ℝ) (k : ℕ), B * k ≤ d ∧ (towerLine point dir f).coeff k ≠ 0 := by
  classical
  obtain ⟨c, hc, hsum⟩ :=
    (Finsupp.mem_span_image_iff_linearCombination ℚ).mp hnormal
  have hgraded : ∀ a ∈ c.support, a ∈ normalIndices B d := hc
  have hcne : c.support.Nonempty := by
    by_contra hnone
    have hcz : c = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp hnone)
    exact hf (by simpa [hcz] using hsum.symm)
  obtain ⟨a₀, ha₀, hmin⟩ := c.support.exists_min_image (fun a : NormalIndex n => a.2.degree) hcne
  let k := a₀.2.degree
  let coeffAt (a : NormalIndex n) : ℝ := (c a : ℝ) * ∏ i : Fin n, point i ^ a.1 (some i)
  let S : MvPolynomial (Fin n) ℝ :=
    ∑ a ∈ c.support.filter (fun a => a.2.degree = k), monomial a.2 (coeffAt a)
  have hkl : B * k ≤ d := by
    have hdegree := (hgraded a₀ ha₀).2
    change a₀.1.degree + B * k = d at hdegree
    omega
  have hS : S.IsHomogeneous k := by
    apply IsHomogeneous.sum
    exact fun a ha => isHomogeneous_monomial _ (mem_filter.mp ha).2
  have hSne : S ≠ 0 := by
    intro hzero
    have hcoeff := congrArg (coeff a₀.2) hzero
    simp only [S, coeff_sum, coeff_monomial, coeff_zero] at hcoeff
    rw [← sum_filter] at hcoeff
    have filter_eq :
        (c.support.filter (fun a => a.2.degree = k)).filter (fun a => a.2 = a₀.2) =
          c.support.filter (fun a => a.2 = a₀.2) := by
      ext a
      simp only [mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, by simp only [k, h.2]⟩, h.2⟩
    rw [filter_eq] at hcoeff
    exact normalFiber_ne_zero point hind _ a₀.2
      (fun a ha => hgraded a (mem_filter.mp ha).1) (fun a ha => (mem_filter.mp ha).2)
      c a₀ (mem_filter.mpr ⟨ha₀, rfl⟩) (Finsupp.mem_support_iff.mp ha₀) hcoeff
  obtain ⟨y, hy⟩ : ∃ y : Fin n → ℝ, eval y S ≠ 0 := by
    by_contra! h
    exact hSne (hS.eq_zero_of_forall_eval_eq_zero h)
  obtain ⟨dir, hdir⟩ := hq1 y
  have hdir_coeff (i : Fin n) : (towerLine point dir (q i)).coeff 1 = y i := congrFun hdir i
  refine ⟨dir, k, hkl, ?_⟩
  have hcoeff : (towerLine point dir f).coeff k = eval y S := by
    calc
      _ = ∑ a ∈ c.support, if a.2.degree = k then
          coeffAt a * ∏ i : Fin n, y i ^ a.2 i else 0 := by
        rw [← hsum, Finsupp.linearCombination_apply, Finsupp.sum, map_sum,
          Polynomial.finsetSum_coeff]
        apply sum_congr rfl
        intro a ha
        have hcast : towerLine point dir (C (c a)) = Polynomial.C (c a : ℝ) :=
          by simp [towerLine, lineEval]
        rw [smul_eq_C_mul, map_mul, hcast, Polynomial.coeff_C_mul,
          normalAtom_lineCoeff q point dir (hq0 dir) a (hmin a ha)]
        simp_rw [hdir_coeff]
        split <;> simp [coeffAt, mul_assoc]
      _ = _ := by
        rw [← sum_filter]
        change _ = eval y (∑ a ∈ c.support.filter (fun a => a.2.degree = k), monomial a.2 (coeffAt a))
        rw [map_sum]
        apply sum_congr rfl
        intro a _
        rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  exact fun h => hy (hcoeff.symm.trans h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L392 (via LTS Wiki)
theorem offDegree_single_none {n : ℕ} (a : ℕ) :
    offDegree (Finsupp.single (none : Option (Fin n)) a) = 0 := by
  classical
  simp [offDegree]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L397 (via LTS Wiki)
noncomputable def towerTail (B : ℕ) {n : ℕ} (p : Polynomial ℚ) (i : Fin n) : HomogeneousPolynomial n :=
  if hi : i.val + 1 < n then
    monomial (Finsupp.single (some (⟨i.val + 1, hi⟩ : Fin n)) 1 + Finsupp.single none (B - 1)) 1
  else
    -∑ r : Fin B, monomial (Finsupp.single (some i) r.val + Finsupp.single none (B - r.val))
      (p.coeff r.val)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L404 (via LTS Wiki)
noncomputable def towerRelation (B : ℕ) {n : ℕ} (p : Polynomial ℚ) (i : Fin n) :
    HomogeneousPolynomial n :=
  X (some i) ^ B - towerTail B p i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L408 (via LTS Wiki)
theorem towerTail_support {n : ℕ} (hB : 1 < B) (p : Polynomial ℚ) (i : Fin n)
    (r : Option (Fin n) →₀ ℕ) (hr : r ∈ (towerTail B p i).support) :
    r.degree = B ∧ offDegree r < B := by
  classical
  by_cases h : i.val + 1 < n
  · rw [towerTail, dif_pos h] at hr
    have he := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hr)
    rw [he, map_add, Finsupp.degree_single, Finsupp.degree_single, offDegree_add,
      offDegree_single_some, offDegree_single_none]
    omega
  · rw [towerTail, dif_neg h, support_neg] at hr
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hr)
    have he := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hj)
    rw [he, map_add, Finsupp.degree_single, Finsupp.degree_single, offDegree_add,
      offDegree_single_some, offDegree_single_none]
    have hjlt := j.isLt
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L426 (via LTS Wiki)
theorem monicCubic_expansion (p : Polynomial ℚ) (hm : p.Monic) (hd : p.natDegree = B) :
    p = Polynomial.X ^ B +
      ∑ r : Fin B, Polynomial.C (p.coeff r.val) * Polynomial.X ^ r.val := by
  have he := p.as_sum_range_C_mul_X_pow
  rw [hd, Finset.sum_range_succ, show p.coeff B = 1 from by rw [← hd]; exact hm, map_one, one_mul, add_comm, ← Fin.sum_univ_eq_sum_range] at he
  exact he
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L439 (via LTS Wiki)
noncomputable def curve (a b : ℝ) : Polynomial ℝ :=
  Polynomial.C a + Polynomial.C b * Polynomial.X

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L442 (via LTS Wiki)
theorem curve_comp_coeff_zero (p : Polynomial ℝ) (a b : ℝ) :
    (p.comp (curve a b)).coeff 0 = p.eval a := by
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp]
  simp [curve]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L447 (via LTS Wiki)
theorem curve_comp_coeff_one (p : Polynomial ℝ) (a b : ℝ) :
    (p.comp (curve a b)).coeff 1 = p.derivative.eval a * b := by
  have h1 : (p.comp (curve a b)).derivative.coeff 0 = (p.comp (curve a b)).coeff 1 := by
    rw [Polynomial.coeff_derivative]
    simp
  rw [← h1, Polynomial.derivative_comp]
  have hd : (curve a b).derivative = Polynomial.C b := by simp [curve]
  rw [hd, Polynomial.coeff_C_mul, curve_comp_coeff_zero, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L456 (via LTS Wiki)
@[simp] theorem towerLine_X_none {n : ℕ} (point dir : Fin n → ℝ) :
    towerLine point dir (X none) = 1 := by
  simp [towerLine, lineEval]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L460 (via LTS Wiki)
@[simp] theorem towerLine_X_some {n : ℕ} (point dir : Fin n → ℝ) (i : Fin n) :
    towerLine point dir (X (some i)) = curve (point i) (dir i) := by
  simp [towerLine, lineEval, curve]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L464 (via LTS Wiki)
theorem towerLine_monomial_pair {n : ℕ} (point dir : Fin n → ℝ) (i : Fin n)
    (r z : ℕ) (c : ℚ) :
    towerLine point dir (monomial (Finsupp.single (some i) r + Finsupp.single none z) c) =
      Polynomial.C (c : ℝ) * curve (point i) (dir i) ^ r := by
  rw [monomial_add_single, ← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
    towerLine_X_none, towerLine_X_some, one_pow, mul_one]
  simp [towerLine, lineEval]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L472 (via LTS Wiki)
theorem towerLine_relation_next {n : ℕ} (p : Polynomial ℚ) (point dir : Fin n → ℝ)
    (i : Fin n) (hi : i.val + 1 < n) :
    towerLine point dir (towerRelation B p i) =
      curve (point i) (dir i) ^ B -
        curve (point ⟨i.val + 1, hi⟩) (dir ⟨i.val + 1, hi⟩) := by
  rw [towerRelation, map_sub, map_pow, towerLine_X_some, towerTail, dif_pos hi,
    towerLine_monomial_pair]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L481 (via LTS Wiki)
theorem towerLine_relation_last {n : ℕ} (p : Polynomial ℚ) (hm : p.Monic)
    (hd : p.natDegree = B) (point dir : Fin n → ℝ) (i : Fin n) (hi : ¬ i.val + 1 < n) :
    towerLine point dir (towerRelation B p i) =
      (p.map (algebraMap ℚ ℝ)).comp (curve (point i) (dir i)) := by
  rw [towerRelation, map_sub, map_pow, towerLine_X_some, towerTail, dif_neg hi,
    map_neg, map_sum, sub_neg_eq_add]
  simp_rw [towerLine_monomial_pair]
  let ψ := (Polynomial.compRingHom (curve (point i) (dir i))).comp
    (Polynomial.mapRingHom (algebraMap ℚ ℝ))
  have he := congrArg ψ (monicCubic_expansion p hm hd)
  simp only [map_add, map_sum, map_mul, map_pow] at he
  simpa [ψ] using he.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L494 (via LTS Wiki)
noncomputable def towerDiagonal (B : ℕ) {n : ℕ} (p : Polynomial ℚ) (point : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if i.val + 1 < n then (B : ℝ) * point i ^ (B - 1) else p.derivative.aeval (point i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L498 (via LTS Wiki)
theorem towerLine_relation_coeffs {n : ℕ} (p : Polynomial ℚ) (hm : p.Monic)
    (hd : p.natDegree = B) (point dir : Fin n → ℝ)
    (hnext : ∀ i : Fin n, ∀ h : i.val + 1 < n, point i ^ B = point ⟨i.val + 1, h⟩)
    (hroot : ∀ i : Fin n, ¬ i.val + 1 < n → p.aeval (point i) = 0)
    (i : Fin n) :
    (towerLine point dir (towerRelation B p i)).coeff 0 = 0 ∧
      (towerLine point dir (towerRelation B p i)).coeff 1 =
        if h : i.val + 1 < n then
          towerDiagonal B p point i * dir i - dir ⟨i.val + 1, h⟩
        else towerDiagonal B p point i * dir i := by
  by_cases hi : i.val + 1 < n
  · rw [towerLine_relation_next p point dir i hi, dif_pos hi, towerDiagonal, if_pos hi]
    have hcubic : (Polynomial.X ^ B : Polynomial ℝ).comp (curve (point i) (dir i)) =
        curve (point i) (dir i) ^ B := by
      change Polynomial.compRingHom (curve (point i) (dir i)) (Polynomial.X ^ B) = _
      rw [map_pow, Polynomial.coe_compRingHom_apply, Polynomial.X_comp]
    have h0 : ((curve (point i) (dir i)) ^ B).coeff 0 = point i ^ B := by
      rw [← hcubic, curve_comp_coeff_zero, Polynomial.eval_pow, Polynomial.eval_X]
    have h1 : ((curve (point i) (dir i)) ^ B).coeff 1 = (B : ℝ) * point i ^ (B - 1) * dir i := by
      rw [← hcubic, curve_comp_coeff_one, Polynomial.derivative_X_pow, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    constructor
    · rw [Polynomial.coeff_sub, h0, hnext i hi]
      simp [curve]
    · rw [Polynomial.coeff_sub, h1]
      simp [curve]
  · rw [towerLine_relation_last p hm hd point dir i hi, dif_neg hi, towerDiagonal, if_neg hi]
    constructor
    · rw [curve_comp_coeff_zero, ← Polynomial.eval₂_eq_eval_map]
      exact hroot i hi
    · rw [curve_comp_coeff_one, Polynomial.derivative_map, ← Polynomial.eval₂_eq_eval_map]
      rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L532 (via LTS Wiki)
noncomputable def backward (n : ℕ) (diag target : ℕ → ℝ) : ℕ → ℝ
  | 0 => target (n - 1) / diag (n - 1)
  | k + 1 => (target (n - (k + 2)) + backward n diag target k) / diag (n - (k + 2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L536 (via LTS Wiki)
theorem triangular_surjective {n : ℕ} (d : Fin n → ℝ) (hd : ∀ i, d i ≠ 0) :
    Function.Surjective (fun v : Fin n → ℝ => fun i =>
      if h : i.val + 1 < n then d i * v i - v ⟨i.val + 1, h⟩ else d i * v i) := by
  intro y
  let D (j : ℕ) : ℝ := if h : j < n then d ⟨j, h⟩ else 0
  let Y (j : ℕ) : ℝ := if h : j < n then y ⟨j, h⟩ else 0
  let v (i : Fin n) : ℝ := backward n D Y (n - 1 - i.val)
  refine ⟨v, funext fun i => ?_⟩
  change (if h : i.val + 1 < n then d i * v i - v ⟨i.val + 1, h⟩ else d i * v i) = y i
  have hD : D i.val = d i := dif_pos i.isLt
  have hY : Y i.val = y i := dif_pos i.isLt
  by_cases h : i.val + 1 < n
  · have hs : n - 1 - i.val = (n - 1 - (i.val + 1)) + 1 := by omega
    have ht : n - ((n - 1 - (i.val + 1)) + 2) = i.val := by omega
    have hv : v i = (y i + v ⟨i.val + 1, h⟩) / d i := by
      change backward n D Y (n - 1 - i.val) = _
      rw [hs, backward, ht, hD, hY]
    rw [dif_pos h, hv, mul_div_cancel₀ _ (hd i), add_sub_cancel_right]
  · have hs : n - 1 - i.val = 0 := by omega
    have hi : n - 1 = i.val := by omega
    have hv : v i = y i / d i := by
      change backward n D Y (n - 1 - i.val) = _
      rw [hs, backward, hi, hD, hY]
    rw [dif_neg h, hv, mul_div_cancel₀ _ (hd i)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5f302851fdad06232e043f894cce5cc07b09bb80/proofs/mo-23163.R1.H1.lean#L561 (via LTS Wiki)
theorem tower_has_low_line {n d : ℕ} (hB : 1 < B) (b : ℕ → ℝ) (hb : b 0 = 1)
    (hdeg : ∀ j < n, (minpoly ℚ (b (j + 1))).natDegree = B ^ (j + 1))
    (hstep : ∀ j < n, 0 < j → b (j + 1) ^ B = b j)
    (f : HomogeneousPolynomial n) (hfne : f ≠ 0) (hf : f.IsHomogeneous d) :
    ∃ (dir : Fin n → ℝ) (k : ℕ), B * k ≤ d ∧
      (towerLine (fun i : Fin n => b (n - i.val)) dir f).coeff k ≠ 0 := by
  let point (i : Fin n) := b (n - i.val)
  let p := minpoly ℚ (b 1)
  let q := towerRelation B (n := n) p
  let tail := towerTail B (n := n) p
  have htop : (minpoly ℚ (b n)).natDegree = B ^ n := by
    cases n with
    | zero =>
      rw [hb]
      have h := minpoly.eq_X_sub_C_of_algebraMap_inj (B := ℝ) (1 : ℚ) (algebraMap ℚ ℝ).injective
      rw [show minpoly ℚ (1 : ℝ) = Polynomial.X - Polynomial.C (1 : ℚ) by
        simpa only [map_one] using h, Polynomial.natDegree_X_sub_C, pow_zero]
    | succ n => exact hdeg n (Nat.lt_succ_self _)
  have hind := tower_basis b hstep htop
  have hnorm := normalPolynomial hB q tail (fun i => by simp [q, tail, towerRelation])
    (towerTail_support hB p) f hf
  have hline : (∀ dir i, (towerLine point dir (q i)).coeff 0 = 0) ∧
      Function.Surjective (fun dir : Fin n → ℝ =>
        fun i : Fin n => (towerLine point dir (q i)).coeff 1) := by
    by_cases hn : n = 0
    · subst n
      exact ⟨fun _ i => Fin.elim0 i, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
    have hd : p.natDegree = B := by
      simpa [p] using hdeg 0 (Nat.pos_of_ne_zero hn)
    have hint : IsIntegral ℚ (b 1) := by
      by_contra hs
      have hzero := minpoly.eq_zero hs
      simp [p, hzero] at hd
      omega
    have hm : p.Monic := minpoly.monic hint
    have hnext (i : Fin n) (hi : i.val + 1 < n) :
        point i ^ B = point ⟨i.val + 1, hi⟩ := by
      have he := hstep (n - i.val - 1) (by omega) (by omega)
      have he1 : n - i.val - 1 + 1 = n - i.val := by omega
      have he2 : n - (i.val + 1) = n - i.val - 1 := by omega
      simpa [point, he1, he2] using he
    have hroot (i : Fin n) (hi : ¬ i.val + 1 < n) : p.aeval (point i) = 0 := by
      have hlast : n - i.val = 1 := by have hi' := i.isLt; omega
      rw [show point i = b 1 from congrArg b hlast]
      exact minpoly.aeval ℚ (b 1)
    have hpsep : p.Separable := (minpoly.irreducible hint).separable
    have hdiag (i : Fin n) : towerDiagonal B p point i ≠ 0 := by
      by_cases hi : i.val + 1 < n
      · rw [towerDiagonal, if_pos hi]
        refine mul_ne_zero (by exact_mod_cast (show B ≠ 0 by omega)) (pow_ne_zero _ ?_)
        intro hz
        let r : Fin n → Fin B := fun j => if j = i then ⟨1,hB⟩ else ⟨0,by omega⟩
        apply LinearIndependent.ne_zero r hind
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [r, point] using hz)
      · rw [towerDiagonal, if_neg hi]
        exact hpsep.aeval_derivative_ne_zero (hroot i hi)
    refine ⟨fun dir i => (towerLine_relation_coeffs p hm hd point dir hnext hroot i).1, ?_⟩
    have heq : (fun dir : Fin n → ℝ => fun i =>
        (towerLine point dir (q i)).coeff 1) =
        (fun dir : Fin n → ℝ => fun i =>
          if h : i.val + 1 < n then towerDiagonal B p point i * dir i - dir ⟨i.val + 1, h⟩
          else towerDiagonal B p point i * dir i) := by
      funext dir i
      exact (towerLine_relation_coeffs p hm hd point dir hnext hroot i).2
    rw [heq]
    exact triangular_surjective _ hdiag
  exact normalLine_nonzero q point hind hline.1 hline.2 f hfne hnorm

end Tower

open MvPolynomial Finset Module
noncomputable section
namespace Beatty

abbrev Vars (n : ℕ) := Option (Fin n)
abbrev Ex (n : ℕ) := Vars n →₀ ℕ
def Low (n d : ℕ) := {e : Ex n // e.degree < d}
instance (n d : ℕ) : Fintype (Low n d) :=
  (Finsupp.finite_of_degree_lt d).fintype

variable {n d r B : ℕ}

lemma low_big (hd : 0 < d) (n : ℕ) :
    ((d - 1) / (n + 1) + 1) ^ (n + 1) ≤ Fintype.card (Low n d) := by
  classical
  let k := (d - 1) / (n + 1)
  let f (a : Vars n → Fin (k + 1)) : Ex n := Finsupp.equivFunOnFinite.symm fun i => (a i).val
  have h (a : Vars n → Fin (k + 1)) : (f a).degree < d := by
    rw [Finsupp.degree_eq_sum]
    calc
      _ ≤ ∑ _i : Vars n, k := Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (a i).isLt
      _ = (n + 1) * k := by simp [Vars]
      _ ≤ d - 1 := Nat.mul_div_le _ _
      _ < d := by omega
  let g (a : Vars n → Fin (k + 1)) : Low n d := ⟨f a, h a⟩
  have hg : Function.Injective g := by
    intro a b hab
    have e : f a = f b := congrArg Subtype.val hab
    funext i
    exact Fin.ext (DFunLike.congr_fun e i)
  simpa [Vars, k] using Fintype.card_le_of_injective g hg

lemma low_small (n d r : ℕ) (hr : r ≤ 2 * d) :
    Fintype.card (Low n (2*d)) ≤
      Fintype.card (Low n (2*d-r)) + r * (2*d)^n := by
  classical
  let a (x : Low n (2*d)) (i : Fin n) : Fin (2*d) :=
    ⟨x.val (some i), (Finsupp.le_degree _ _).trans_lt x.property⟩
  let f (x : Low n (2*d)) : Low n (2*d-r) ⊕ (Fin r × (Fin n → Fin (2*d))) :=
    if h : x.val.degree < 2*d-r then .inl ⟨x.val, h⟩
    else .inr (⟨x.val.degree - (2*d-r), by have := x.property; omega⟩, a x)
  have hf : Function.Injective f := by
    intro x y e
    apply Subtype.ext
    simp only [f] at e
    split_ifs at e with hx hy hy
    · exact congrArg (fun x : Low n (2*d-r) => x.val) (Sum.inl.inj e)
    · have eq := Sum.inr.inj e
      have e1 := congrArg (fun z => z.1.val) eq
      have e2 := congrArg Prod.snd eq
      have hs (i : Fin n) : x.val (some i) = y.val (some i) :=
        congrArg Fin.val (congrFun e2 i)
      have hdeg : x.val.degree = y.val.degree := by
        dsimp at e1
        omega
      simp only [Finsupp.degree_eq_sum, Fintype.sum_option, hs] at hdeg
      ext i
      cases i with
      | none => omega
      | some i => exact hs i
  simpa using Fintype.card_le_of_injective f hf

lemma low_gap (hd : 0 < d) (hB : 3 * 2^n * (n+1)^(n+1) < B)
    (hr : B * r ≤ d) :
    Fintype.card (Low n d) + 3 * Fintype.card (Low n (2*d-r)) >
      3 * Fintype.card (Low n (2*d)) := by
  have hB0 : 0 < B := by omega
  have hr' : r ≤ d := (Nat.le_mul_of_pos_left r hB0).trans hr
  have hsm := low_small n d r (by omega)
  have hbig := low_big hd n
  let k := (d - 1) / (n + 1) + 1
  have hk : d ≤ (n+1)*k := by
    have h : d - 1 < k * (n + 1) := (Nat.div_lt_iff_lt_mul (by omega : 0 < n + 1)).mp (Nat.lt_succ_self _)
    rw [mul_comm k] at h
    omega
  have hlt : 3 * (r * (2*d)^n) < k^(n+1) := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((n+1)^(n+1)))
    by_cases hr0 : r = 0
    · rw [hr0, zero_mul, mul_zero, mul_zero]
      unfold k
      positivity
    calc
      _ = (3 * 2^n * (n+1)^(n+1)) * (r * d^n) := by rw [mul_pow]; ring
      _ < B * (r * d^n) := Nat.mul_lt_mul_of_pos_right hB (by positivity)
      _ = (B*r)*d^n := by ring
      _ ≤ d*d^n := Nat.mul_le_mul_right _ hr
      _ = d^(n+1) := (pow_succ' _ _).symm
      _ ≤ ((n+1)*k)^(n+1) := Nat.pow_le_pow_left hk _
      _ = _ := mul_pow _ _ _
  unfold k at hlt
  omega

section
variable {A : Type} [CommSemiring A]

def poly (c : Low n d → A) : MvPolynomial (Vars n) A :=
  ∑ i, monomial i.val (c i)

lemma coeff_poly (c : Low n d → A) (i : Low n d) : coeff i.val (poly c) = c i := by
  classical
  rw [poly, coeff_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    rw [coeff_monomial, if_neg (fun e => h (Subtype.ext e))]
  · simp

end
variable {A : Type} [Field A]

lemma jet_inj {F : MvPolynomial (Vars n) A} {e : Ex n}
    (he : coeff e F ≠ 0) (hr : e.degree = r) (c : Low n (2*d-r) → A)
    (hz : ∀ i : Low n (2*d), coeff i.val (F * poly c) = 0) : c = 0 := by
  let FF : MvPowerSeries (Vars n) A := F
  let G : MvPowerSeries (Vars n) A := poly c
  have hlow : ((2*d : ℕ) : ℕ∞) ≤ (FF * G).order := by
    apply MvPowerSeries.nat_le_order
    intro w hw
    rw [show FF * G = ↑(F * poly c) from (MvPolynomial.coe_mul _ _).symm,
      MvPolynomial.coeff_coe]
    exact hz ⟨w,hw⟩
  rw [MvPowerSeries.order_mul] at hlow
  have hF : FF.order ≤ (r : ℕ∞) := by
    rw [← hr]
    apply MvPowerSeries.order_le
    exact he
  funext i
  change c i = 0
  by_contra hi
  have hG : G.order ≤ (i.val.degree : ℕ∞) := by
    apply MvPowerSeries.order_le
    change coeff i.val (poly c) ≠ 0
    rwa [coeff_poly]
  have hh := hlow.trans (add_le_add hF hG)
  norm_cast at hh
  have := i.property
  omega

def combine (H : Low n d → MvPolynomial (Vars n) A) (c : Low n d → A) :=
  ∑ i, c i • H i

def jetMap (F : MvPolynomial (Vars n) A) (H : Low n d → MvPolynomial (Vars n) A) (r : ℕ) :
    ((Low n d → A) × (Low n (2*d-r) → A)) →ₗ[A] (Low n (2*d) → A) where
  toFun u i := coeff i.val (combine H u.1 + F * poly u.2)
  map_add' u v := by
    ext i
    simp [combine, poly, add_smul, Finset.sum_add_distrib, mul_add]
    ring
  map_smul' c u := by
    ext i
    change coeff i.val (combine H (c • u.1) + F * poly (c • u.2)) =
      c • coeff i.val (combine H u.1 + F * poly u.2)
    rw [← coeff_smul, smul_add, ← mul_smul_comm]
    simp only [combine, poly, Pi.smul_apply, Finset.smul_sum, smul_smul, smul_monomial, smul_eq_mul]

lemma many_jets {F : MvPolynomial (Vars n) A} {e : Ex n}
    (he : coeff e F ≠ 0) (hr : e.degree = r) (hd : 0 < d)
    (hB : 3 * 2^n * (n+1)^(n+1) < B) (hbr : B * r ≤ d)
    (H : Low n d → MvPolynomial (Vars n) A) :
    ∃ V : Submodule A (Low n d → A), 2 * Fintype.card (Low n d) < 3 * finrank A V ∧
      ∀ c ∈ V, ∃ q : MvPolynomial (Vars n) A,
        ∀ i : Low n (2*d), coeff i.val (combine H c + F * q) = 0 := by
  let J := jetMap F H r
  let π := (LinearMap.fst A (Low n d → A) (Low n (2*d-r) → A)).comp (LinearMap.ker J).subtype
  refine ⟨LinearMap.range π, ?_, ?_⟩
  · have hi : Function.Injective π := by
      apply (injective_iff_map_eq_zero π).mpr
      intro u hu
      change u.val.1 = 0 at hu
      have hh : J u.val = 0 := u.property
      have hz (i : Low n (2*d)) : coeff i.val (F * poly u.val.2) = 0 := by
        have h := congrFun hh i
        change coeff i.val (combine H u.val.1 + F * poly u.val.2) = 0 at h
        simpa [hu, combine] using h
      exact Subtype.ext (Prod.ext hu (jet_inj he hr u.val.2 hz))
    rw [LinearMap.finrank_range_of_inj hi]
    have heq := J.finrank_range_add_finrank_ker
    have hle := (LinearMap.range J).finrank_le
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi] at heq
    rw [Module.finrank_pi] at hle
    have := low_gap hd hB hbr
    omega
  · rintro c ⟨u, rfl⟩
    exact ⟨poly u.val.2, fun i => congrFun (show J u.val = 0 from u.property) i⟩

end Beatty
end
open MvPolynomial Finset
noncomputable section
namespace Beatty

abbrev A := ↥(algebraicClosure ℚ ℝ)
def emb : A →+* ℝ := (algebraicClosure ℚ ℝ).val.toRingHom

variable {n d B : ℕ}

def coord (a : Fin n → A) (i : Vars n) : MvPolynomial (Vars n) A :=
  Option.elim i 1 fun j => X (some j) + C (a j)

def term (a : Fin n → A) (d : ℕ) (e : Ex n) : MvPolynomial (Vars n) A :=
  X none ^ (d - e.degree) * ∏ i, coord a i ^ e i

def chart (a : Fin n → A) (p : MvPolynomial (Vars n) ℤ) : MvPolynomial (Vars n) A :=
  ∑ e ∈ p.support, C ((p.coeff e : ℤ) : A) * term a p.totalDegree e

def vals (a : Fin n → A) (x : ℤ) (i : Vars n) : ℤ :=
  Option.elim i x fun j => ⌊emb (a j) * (x : ℝ)⌋

def point (a : Fin n → A) (x : ℤ) (i : Vars n) : ℝ :=
  Option.elim i (x : ℝ)⁻¹ fun j => (x : ℝ)⁻¹ * (vals a x (some j) : ℝ) - emb (a j)

lemma point_le (a : Fin n → A) (x : ℤ) (hx : x ≠ 0) (i : Vars n) :
    |point a x i| ≤ |(x : ℝ)⁻¹| := by
  cases i with
  | none => exact le_rfl
  | some j =>
    have hxr : (x : ℝ) ≠ 0 := by exact_mod_cast hx
    have hfl : |(vals a x (some j) : ℝ) - emb (a j) * x| ≤ 1 := by
      simp only [vals, Option.elim_some]
      exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (emb (a j) * (x : ℝ))],
        by linarith [Int.floor_le (emb (a j) * (x : ℝ))]⟩
    have eq : point a x (some j) =
        (x : ℝ)⁻¹ * ((vals a x (some j) : ℝ) - emb (a j) * x) := by
      simp only [point, Option.elim_some]
      field_simp
    rw [eq, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hfl

def mv (y : Vars n → ℤ) (e : Ex n) : ℤ := ∏ i, y i ^ e i

lemma term_eval (a : Fin n → A) (x : ℤ) (hx : x ≠ 0) (e : Ex n) (he : e.degree ≤ d) :
    eval₂Hom emb (point a x) (term a d e) =
      (x : ℝ)⁻¹ ^ d * (mv (vals a x) e : ℝ) := by
  have hcoord (i : Vars n) : eval₂Hom emb (point a x) (coord a i) =
      (x : ℝ)⁻¹ * (vals a x i : ℝ) := by
    cases i with
    | none => simp [coord, vals, hx]
    | some j =>
      simp only [coord, Option.elim_some, map_add, eval₂Hom_X', eval₂Hom_C, point, sub_add_cancel]
  rw [term, map_mul, map_pow, eval₂Hom_X', map_prod]
  simp_rw [map_pow, hcoord, mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, ← mul_assoc]
  change (x : ℝ)⁻¹ ^ (d - e.degree) * (x : ℝ)⁻¹ ^ e.degree * _ = _
  rw [← pow_add, Nat.sub_add_cancel he]
  simp [mv]

lemma chart_eval (a : Fin n → A) (x : ℤ) (hx : x ≠ 0)
    (p : MvPolynomial (Vars n) ℤ) :
    eval₂Hom emb (point a x) (chart a p) =
      (x : ℝ)⁻¹ ^ p.totalDegree * (eval (vals a x) p : ℝ) := by
  have hp : eval (vals a x) p = ∑ e ∈ p.support, p.coeff e * mv (vals a x) e := by
    conv_lhs => rw [← p.support_sum_monomial_coeff, map_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    rfl
  rw [chart, map_sum, hp, Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [map_mul, eval₂Hom_C, map_intCast, term_eval a x hx e (le_totalDegree he), Int.cast_mul]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/mo-23163.R1.lean#L69-L77 (via LTS Wiki)
lemma top_ne_zero {p : MvPolynomial (Vars n) ℤ} (hp : p ≠ 0) :
    homogeneousComponent p.totalDegree p ≠ 0 := by
  classical
  have hs : p.support.Nonempty := by simpa using hp
  obtain ⟨e, he, hdeg⟩ := Finset.sup_mem_of_nonempty (f := fun e : Ex n => e.degree) hs
  have hd : e.degree = p.totalDegree := hdeg
  intro h
  have hc := congrArg (coeff e) h
  simp [coeff_homogeneousComponent, hd, mem_support_iff.mp he] at hc

open Tower

lemma chart_line (a : Fin n → A) (dir : Fin n → ℝ) (p : MvPolynomial (Vars n) ℤ) :
    radialEval (fun i : Vars n => Option.elim i 0 dir) (MvPolynomial.map emb (chart a p)) =
    towerLine (fun i => emb (a i)) dir (MvPolynomial.map (Int.castRingHom ℚ)
      (homogeneousComponent p.totalDegree p)) := by
  let v (i : Vars n) := Option.elim i 0 dir
  let L := towerLine (fun i => emb (a i)) dir
  have hcoord (i : Vars n) : radialEval v (MvPolynomial.map emb (coord a i)) = L (X i) := by
    cases i with
    | none => simp [coord, L]
    | some j => simp [coord, L, radialEval, curve, v, add_comm]
  have hzero : radialEval v (MvPolynomial.map emb (X none)) = 0 := by
    simp [radialEval, v]
  rw [chart, homogeneousComponent_apply, map_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e he
  change radialEval v _ = if e.degree = p.totalDegree then L _ else 0
  rw [term, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hzero]
  split_ifs with h
  · rw [h, Nat.sub_self, pow_zero, one_mul, map_prod, map_prod, map_monomial]
    simp_rw [map_pow, hcoord]
    rw [monomial_eq, map_mul, Finsupp.prod_fintype _ _ (by simp), map_prod]
    simp_rw [map_pow]
    congr 1
    simp [L, towerLine, lineEval, radialEval]
  · have hne : p.totalDegree - e.degree ≠ 0 :=
      Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (le_totalDegree he) h)
    rw [zero_pow hne, zero_mul, mul_zero]

lemma small_support (hB : 1 < B) (b : ℕ → ℝ) (hb : b 0 = 1)
    (hdeg : ∀ j < n, (minpoly ℚ (b (j + 1))).natDegree = B ^ (j + 1))
    (hstep : ∀ j < n, 0 < j → b (j + 1) ^ B = b j)
    (a : Fin n → A) (ha : ∀ i, emb (a i) = b (n - i.val))
    (p : MvPolynomial (Vars n) ℤ) (hp : p ≠ 0) :
    ∃ e : Ex n, coeff e (chart a p) ≠ 0 ∧ B * e.degree ≤ p.totalDegree := by
  let f := MvPolynomial.map (Int.castRingHom ℚ) (homogeneousComponent p.totalDegree p)
  have hf : f ≠ 0 := by
    apply (map_ne_zero_iff _ (MvPolynomial.map_injective (Int.castRingHom ℚ)
      (Int.cast_injective : Function.Injective (Int.castRingHom ℚ)))).mpr
    exact top_ne_zero hp
  obtain ⟨dir,k,hk,hline⟩ := tower_has_low_line hB b hb hdeg hstep f hf
    ((homogeneousComponent_isHomogeneous _ _).map _)
  have hrad := chart_line a dir p
  simp_rw [ha] at hrad
  let v (i : Vars n) := Option.elim i 0 dir
  have hn : (radialEval v (MvPolynomial.map emb (chart a p))).coeff k ≠ 0 := by
    rw [show radialEval v (MvPolynomial.map emb (chart a p)) =
      towerLine (fun i : Fin n => b (n-i.val)) dir f from hrad]
    exact hline
  obtain ⟨e,he,hde⟩ := support_of_radialCoeff _ _ _ hn
  exact ⟨e, mem_support_iff.mp (support_map_subset _ _ he), hde.symm ▸ hk⟩
end Beatty
end
open Finset Module
noncomputable section
namespace Beatty

def Boxes : Prop :=
  ∀ {ι : Type} [Fintype ι] [LinearOrder ι] [Nontrivial ι] (L : Matrix ι ι ℝ), L.det ≠ 0 →
    (∀ i j, IsAlgebraic ℚ (L i j)) → ∀ {ε : ℝ}, 0 < ε →
      ∃ T : Finset (ι → ℤ), (∀ c ∈ T, c ≠ 0) ∧ ∃ Q₀ : ℝ, ∀ a : ι → ℝ, (∀ i, 0 < a i) →
        ∏ i, a i < Schmidt.size a ^ (-ε) → Q₀ ≤ Schmidt.size a →
          ∃ c ∈ T, ∀ x ∈ Schmidt.box L a, c ⬝ᵥ x = 0

variable {I : Type} [Fintype I]

lemma choose_rows (V : Submodule A (I → A)) (h : 2 * Fintype.card I < 3 * finrank A V) :
    ∃ b : Basis I A (I → A), ∃ S : Finset I, 2 * Fintype.card I < 3 * S.card ∧
      ∀ i ∈ S, b i ∈ V := by
  classical
  obtain ⟨W, hW⟩ := V.exists_isCompl
  let a := Module.finBasis A V
  let b := Module.finBasis A W
  let c := (a.prod b).map (Submodule.prodEquivOfIsCompl V W hW)
  let e : (Fin (finrank A V) ⊕ Fin (finrank A W)) ≃ I :=
    Fintype.equivOfCardEq ((finrank_eq_card_basis c).symm.trans (finrank_pi A))
  let f (i : Fin (finrank A V)) := e (.inl i)
  have hf : Function.Injective f := e.injective.comp Sum.inl_injective
  refine ⟨c.reindex e, univ.image f, ?_, ?_⟩
  · simpa [card_image_of_injective _ hf] using h
  · intro j hj
    obtain ⟨i,-,rfl⟩ := mem_image.mp hj
    simp [f, c, Basis.reindex_apply, Basis.map_apply]

lemma rows_det [DecidableEq I] (b : Basis I A (I → A)) :
    (Matrix.of fun i j => emb (b i j)).det ≠ 0 := by
  let M : Matrix I I A := Matrix.of fun i j => b i j
  have hi : LinearIndependent A M.row := b.linearIndependent
  have hu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp hi
  have hn := (Matrix.isUnit_iff_isUnit_det M |>.mp hu).ne_zero
  change (emb.mapMatrix M).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff _ emb.injective).mpr hn

lemma narrow_box [DecidableEq I] [Nontrivial I] (S : Finset I)
    (hS : 2 * Fintype.card I < 3 * S.card) {C z Q : ℝ}
    (hC : 1 ≤ C) (hz : 1 ≤ z)
    (hl : C ^ (Fintype.card I + 1) < z) (hQ : Q * C ≤ z) :
    let a := fun i => if i ∈ S then C / z else C * z
    (∀ i, 0 < a i) ∧ (∏ i, a i) < Schmidt.size a ^ (-(1:ℝ)) ∧ Q ≤ Schmidt.size a := by
  intro a
  have hc : 0 < C := by linarith
  have hzp : 0 < z := by linarith
  have hs : ∀ i ∈ S, a i = C / z := fun i hi => if_pos hi
  have ht : ∀ i ∈ Sᶜ, a i = C * z := fun i hi => if_neg (mem_compl.mp hi)
  have hpos (i : I) : 0 < a i := by unfold a; split <;> positivity
  have hsz : 0 < Schmidt.size a := zero_lt_one.trans_le (Schmidt.one_le_size hpos)
  have hb : Schmidt.size a ≤ C * z := by
    apply Schmidt.size_le
    · intro i
      unfold a
      split
      · exact (div_le_self hc.le hz).trans (le_mul_of_one_le_right hc.le hz)
      · exact le_rfl
    · intro i
      unfold a
      split
      · rw [inv_div]
        exact (div_le_self hzp.le hC).trans (le_mul_of_one_le_left hzp.le hC)
      · exact (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le hC hz)).trans
          (one_le_mul_of_one_le_of_one_le hC hz)
  have hnum : 1 < Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have he : Sᶜ.card + 2 ≤ S.card := by have := S.card_add_card_compl; omega
  refine ⟨hpos, ?_, ?_⟩
  · rw [Real.rpow_neg_one]
    refine lt_of_lt_of_le ?_ (inv_anti₀ hsz hb)
    rw [← S.prod_mul_prod_compl, prod_congr rfl hs, prod_congr rfl ht,
      prod_const, prod_const, div_pow, mul_pow, div_mul_eq_mul_div,
      ← one_div (C * z), div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ = C ^ (Fintype.card I + 1) * z ^ (Sᶜ.card + 1) := by
        rw [← S.card_add_card_compl, pow_succ, pow_add, pow_succ]
        ring
      _ < z * z ^ (Sᶜ.card + 1) := mul_lt_mul_of_pos_right hl (by positivity)
      _ = z ^ (Sᶜ.card + 2) := (pow_succ' z (Sᶜ.card + 1)).symm
      _ ≤ z ^ S.card := pow_le_pow_right₀ hz he
  · obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    have h := Schmidt.inv_le_size a i
    rw [hs i hi, inv_div] at h
    exact (le_div_iff₀ hc |>.mpr hQ).trans h

def form (c : I → A) (v : I → ℤ) : ℝ := ∑ j, emb (c j) * v j

lemma finite_relations (boxTh : Boxes) [Nontrivial I]
    (V : Submodule A (I → A)) (h : 2 * Fintype.card I < 3 * finrank A V)
    (P : ℤ → Prop) (v : ℤ → I → ℤ) (z : ℤ → ℝ)
    (hlo : ∀ x, P x → 1 ≤ z x)
    (hb : ∀ c, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, P x → |form c (v x)| ≤ C * z x)
    (hs : ∀ c ∈ V, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, P x → |form c (v x)| ≤ C / z x) :
    ∃ T : Finset (I → ℤ), (∀ c ∈ T, c ≠ 0) ∧ ∃ R : ℝ,
      ∀ x, P x → R < z x → ∃ c ∈ T, c ⬝ᵥ v x = 0 := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  obtain ⟨b, S, hS, hm⟩ := choose_rows V h
  have hb' (i : I) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, P x →
      |form (b i) (v x)| ≤ if i ∈ S then C / z x else C * z x := by
    by_cases hi : i ∈ S
    · simpa only [if_pos hi] using hs (b i) (hm i hi)
    · simpa only [if_neg hi] using hb (b i)
  choose K hK hbound using hb'
  let C := (∑ i, K i) + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (sum_nonneg fun i _ => hK i)
  have hKC (i : I) : K i ≤ C :=
    (single_le_sum (f := K) (fun i _ => hK i) (mem_univ i)).trans (by unfold C; linarith)
  let L : Matrix I I ℝ := Matrix.of fun i j => emb (b i j)
  have ha (i j : I) : IsAlgebraic ℚ (L i j) := mem_algebraicClosure_iff.mp (b i j).property
  obtain ⟨T,hT,Q,hQ⟩ := boxTh L (rows_det b) ha (ε := 1) zero_lt_one
  refine ⟨T,hT,max (C ^ (Fintype.card I + 1)) (Q * C), ?_⟩
  intro x hx hbig
  obtain ⟨hl,hq⟩ := max_lt_iff.mp hbig
  let a (i : I) := if i ∈ S then C / z x else C * z x
  obtain ⟨hpos,hprod,hsize⟩ := narrow_box S hS hC (hlo x hx) hl hq.le
  obtain ⟨c,hc,hcx⟩ := hQ a hpos hprod hsize
  refine ⟨c,hc,hcx _ ?_⟩
  intro i
  have hz := zero_le_one.trans (hlo x hx)
  change |form (b i) (v x)| ≤ a i
  refine (hbound i x hx).trans ?_
  unfold a
  split
  · exact div_le_div_of_nonneg_right (hKC i) hz
  · exact mul_le_mul_of_nonneg_right (hKC i) hz

end Beatty
end
open MvPolynomial Finset Module
noncomputable section
namespace Beatty

variable {n d m B : ℕ}

lemma one_abs (x : ℤ) (hx : x ≠ 0) : 1 ≤ |(x : ℝ)| := by
  have hi : 1 ≤ |x| := by have := abs_pos.mpr hx; omega
  exact_mod_cast hi

lemma jet_bound (a : Fin n → A) (f : MvPolynomial (Vars n) A)
    (hz : ∀ i : Low n m, coeff i.val f = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℤ, x ≠ 0 →
      |eval₂Hom emb (point a x) f| ≤ K / |(x : ℝ)| ^ m := by
  refine ⟨∑ e ∈ f.support, |emb (coeff e f)|, sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro x hx
  have h1 := one_abs x hx
  have hut : |(x : ℝ)⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ h1
  conv_lhs => rw [← f.support_sum_monomial_coeff, map_sum]
  rw [Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro e he
  have hdeg : m ≤ e.degree := by
    by_contra! h
    exact (mem_support_iff.mp he) (hz ⟨e,h⟩)
  rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), abs_mul, Finset.abs_prod,
    div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    _ ≤ ∏ i, |(x : ℝ)⁻¹| ^ e i := by
      refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (point_le a x hx i) _
    _ = |(x : ℝ)⁻¹| ^ e.degree := by rw [prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
    _ ≤ |(x : ℝ)⁻¹| ^ m := pow_le_pow_of_le_one (abs_nonneg _) hut hdeg
    _ = _ := by rw [abs_inv, inv_pow]

def vec (a : Fin n → A) (d : ℕ) (x : ℤ) (i : Low n d) : ℤ :=
  mv (vals a x) i.val

def lifts (a : Fin n → A) (d : ℕ) (i : Low n d) := term a d i.val

lemma combine_eval (a : Fin n → A) (x : ℤ) (hx : x ≠ 0) (c : Low n d → A) :
    eval₂Hom emb (point a x) (combine (lifts a d) c) =
      (x : ℝ)⁻¹ ^ d * form c (vec a d x) := by
  rw [combine, form, map_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_C_mul, map_mul, eval₂Hom_C, lifts, term_eval a x hx i.val i.property.le]
  unfold vec
  ring

lemma all_rows (a : Fin n → A) (c : Low n d → A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℤ, x ≠ 0 →
      |form c (vec a d x)| ≤ K * |(x : ℝ)| ^ d := by
  obtain ⟨K,hK,h⟩ := jet_bound (m := 0) a (combine (lifts a d) c)
    (fun i => (Nat.not_lt_zero _ i.property).elim)
  refine ⟨K,hK,fun x hx => ?_⟩
  have hb := h x hx
  rw [combine_eval a x hx, abs_mul, abs_pow, abs_inv, inv_pow, inv_mul_eq_div,
    pow_zero, div_one] at hb
  exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le (one_abs x hx)) d)).mp hb

lemma small_rows (a : Fin n → A) (p : MvPolynomial (Vars n) ℤ)
    (c : Low n d → A) (q : MvPolynomial (Vars n) A)
    (h : ∀ i : Low n (2*d), coeff i.val (combine (lifts a d) c + chart a p * q) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℤ, x ≠ 0 → eval (vals a x) p = 0 →
      |form c (vec a d x)| ≤ K / |(x : ℝ)| ^ d := by
  obtain ⟨K,hK,hb⟩ := jet_bound a _ h
  refine ⟨K,hK,fun x hx hp => ?_⟩
  have hu := hb x hx
  rw [map_add, map_mul, chart_eval a x hx, hp, Int.cast_zero, mul_zero, zero_mul, add_zero,
    combine_eval a x hx, abs_mul, abs_pow, abs_inv, inv_pow, inv_mul_eq_div,
    Nat.mul_comm 2 d, pow_mul, sq, ← div_div] at hu
  have hpos := pow_pos (zero_lt_one.trans_le (one_abs x hx)) d
  exact (div_le_div_iff_of_pos_right hpos).mp hu

lemma finite_abs (R : ℝ) : {x : ℤ | |(x : ℝ)| ≤ R}.Finite := by
  refine (Set.finite_Icc (-⌈R⌉) ⌈R⌉).subset fun x hx => ?_
  have h : |(x : ℝ)| ≤ (⌈R⌉ : ℝ) := le_trans hx (Int.le_ceil _)
  exact abs_le.mp (by exact_mod_cast h : |x| ≤ ⌈R⌉)

lemma finite_constant (a : Fin n → A) (p : MvPolynomial (Vars n) ℤ)
    (hc : coeff 0 (chart a p) ≠ 0) :
    {x : ℤ | eval (vals a x) p = 0}.Finite := by
  let c := coeff 0 (chart a p)
  have hv : 0 < |emb c| := abs_pos.mpr ((map_ne_zero_iff _ emb.injective).mpr hc)
  have hz (i : Low n 1) : coeff i.val (chart a p - C c) = 0 := by
    have he : i.val = 0 := (Finsupp.degree_eq_zero_iff _).mp (Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ i.property))
    simp [he, c]
  obtain ⟨K,hK,h⟩ := jet_bound a _ hz
  refine (finite_abs (K / |emb c|)).subset fun x hx => ?_
  change eval (vals a x) p = 0 at hx
  change |(x : ℝ)| ≤ _
  by_cases hx0 : x = 0
  · simp only [hx0, Int.cast_zero, abs_zero]
    positivity
  have ht := h x hx0
  rw [map_sub, chart_eval a x hx0, hx, Int.cast_zero, mul_zero, eval₂Hom_C, zero_sub,
    abs_neg, pow_one] at ht
  rw [le_div_iff₀ hv, mul_comm]
  exact (le_div_iff₀ (zero_lt_one.trans_le (one_abs x hx0))).mp ht

lemma int_poly (c : Low n d → ℤ) (hc : c ≠ 0) (hd : 0 < d) :
    poly c ≠ 0 ∧ (poly c).totalDegree < d ∧
      ∀ y : Vars n → ℤ, eval y (poly c) = c ⬝ᵥ (fun i => mv y i.val) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    apply hc
    ext i
    rw [← coeff_poly c i, h, coeff_zero]
    rfl
  · refine lt_of_le_of_lt (b := d - 1) ?_ (by omega)
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_monomial_le _ _).trans (show i.val.degree ≤ d - 1 from
      Nat.le_sub_one_of_lt i.property)
  · intro y
    rw [poly, map_sum, dotProduct]
    apply sum_congr rfl
    intro i _
    rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    rfl

lemma finite_by_descent (boxTh : Boxes) (a : Fin n → A)
    (hB : 3 * 2^n * (n+1)^(n+1) < B) (hB' : 1 < B)
    (hsupp : ∀ p : MvPolynomial (Vars n) ℤ, p ≠ 0 →
      ∃ e : Ex n, coeff e (chart a p) ≠ 0 ∧ B * e.degree ≤ p.totalDegree)
    (p : MvPolynomial (Vars n) ℤ) (hp : p ≠ 0) :
    {x : ℤ | eval (vals a x) p = 0}.Finite := by
  classical
  generalize hd : p.totalDegree = d
  induction d using Nat.strong_induction_on generalizing p with
  | h d ih =>
    obtain ⟨e,he,hbe⟩ := hsupp p hp
    rw [hd] at hbe
    by_cases hd0 : e.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff _).mp hd0] at he
      exact finite_constant a p he
    have hd1 : 1 < d := hB'.trans_le ((Nat.le_mul_of_pos_right B
      (Nat.pos_of_ne_zero hd0)).trans hbe)
    have hdp : 0 < d := by omega
    letI : Nontrivial (Low n d) := by
      let i : Low n d := ⟨0, by simpa⟩
      let j : Low n d := ⟨Finsupp.single none 1, by simpa⟩
      refine ⟨i, j, fun h => ?_⟩
      have h' := congrArg (fun t : Low n d => t.val none) h
      simp [i,j] at h'
    obtain ⟨V,hV,hq⟩ := many_jets he rfl hdp hB hbe (lifts a d)
    let P (x : ℤ) := x ≠ 0 ∧ eval (vals a x) p = 0
    let z (x : ℤ) := |(x : ℝ)| ^ d
    have hlarge (c : Low n d → A) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, P x →
        |form c (vec a d x)| ≤ K * z x := by
      obtain ⟨K,hK,h⟩ := all_rows a c
      exact ⟨K,hK,fun x hx => h x hx.1⟩
    have htiny (c : Low n d → A) (hc : c ∈ V) : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, P x →
        |form c (vec a d x)| ≤ K / z x := by
      obtain ⟨q,h⟩ := hq c hc
      obtain ⟨K,hK,hk⟩ := small_rows a p c q h
      exact ⟨K,hK,fun x hx => hk x hx.1 hx.2⟩
    obtain ⟨T,hT,R,hR⟩ := finite_relations boxTh V hV P (vec a d) z
      (fun x hx => one_le_pow₀ (one_abs x hx.1)) hlarge htiny
    have hf : (⋃ c ∈ T, {x : ℤ | eval (vals a x) (poly c) = 0}).Finite := by
      apply T.finite_toSet.biUnion
      intro c hc
      obtain ⟨hn,hlt,-⟩ := int_poly c (hT c hc) hdp
      exact ih _ hlt _ hn rfl
    refine (((finite_abs R).insert 0).union hf).subset fun x hx => ?_
    by_cases hx0 : x = 0
    · exact .inl (.inl hx0)
    by_cases hxr : |(x : ℝ)| ≤ R
    · exact .inl (.inr hxr)
    have hz : R < z x := (lt_of_not_ge hxr).trans_le (le_self_pow₀ (one_abs x hx0) hdp.ne')
    obtain ⟨c,hc,hcx⟩ := hR x ⟨hx0,hx⟩ hz
    right
    apply Set.mem_biUnion hc
    change eval (vals a x) (poly c) = 0
    rw [(int_poly c (hT c hc) hdp).2.2]
    exact hcx

end Beatty
end

namespace Beatty

open MvPolynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/mo-23163.R1.lean#L50-L67 (via LTS Wiki)
lemma radical_degree {B : ℕ} (hB : B.Prime) (h2 : 2 < B) (j : ℕ) :
    (minpoly ℚ ((2 : ℝ) ^ (((B ^ j : ℕ) : ℝ)⁻¹))).natDegree = B ^ j := by
  have hpow (b : ℚ) : b ^ B ≠ 2 := by
    intro hb
    have hv := congrArg (padicValRat 2) hb
    rw [padicValRat.pow, show padicValRat 2 (2 : ℚ) = 1 from
      padicValRat.self (p := 2) (by decide)] at hv
    have hd := congrArg Int.natAbs hv
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at hd
    have : B = 1 := Nat.dvd_one.mp ⟨_,hd.symm⟩
    omega
  have hirr := X_pow_sub_C_irreducible_of_prime_pow hB h2.ne' j hpow
  have hB0 := hB.pos
  have hroot := Real.rpow_inv_natCast_pow (x := (2 : ℝ)) (by norm_num)
    (by positivity : B ^ j ≠ 0)
  have heq := minpoly.eq_of_irreducible_of_monic hirr
    (show Polynomial.aeval ((2 : ℝ) ^ (((B ^ j : ℕ) : ℝ)⁻¹))
      (Polynomial.X ^ (B ^ j) - Polynomial.C (2 : ℚ)) = 0 by simpa using sub_eq_zero.mpr hroot)
    (Polynomial.monic_X_pow_sub_C _ (by positivity))
  rw [← heq, Polynomial.natDegree_X_pow_sub_C]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/mo-23163.R1.lean#L169-L190 (via LTS Wiki)
lemma solve (boxTh : Boxes) : type_of% @OMA.S_mo_23163.main := by
  intro N hN
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  obtain ⟨B,hB,hprime⟩ := Nat.exists_infinite_primes (3 * 2^n * (n+1)^(n+1) + 3)
  have h2 : 2 < B := by omega
  have h0 := hprime.pos
  let b (j : ℕ) : ℝ := if j = 0 then 1 else (2 : ℝ) ^ (((B ^ j : ℕ) : ℝ)⁻¹)
  have hb : b 0 = 1 := by simp [b]
  have halg (j : ℕ) : IsAlgebraic ℚ (b j) := by
    by_cases hj : j = 0
    · simpa [hj, hb] using (isAlgebraic_one : IsAlgebraic ℚ (1 : ℝ))
    · apply IsAlgebraic.of_pow (n := B ^ j) (by positivity)
      rw [show b j = _ from if_neg hj, Real.rpow_inv_natCast_pow (by norm_num) (by positivity)]
      exact isAlgebraic_algebraMap (x := (2 : ℚ))
  have hdeg (j : ℕ) : (minpoly ℚ (b (j + 1))).natDegree = B ^ (j + 1) := by
    simpa [b] using radical_degree hprime h2 (j + 1)
  have hstep (j : ℕ) (hj : 0 < j) : b (j + 1) ^ B = b j := by
    simp only [b, Nat.succ_ne_zero, hj.ne', if_false, Nat.cast_pow]
    rw [← Real.rpow_mul_natCast (by norm_num)]
    congr 1
    rw [pow_succ]
    field_simp
  let a (i : Fin n) : A := ⟨b (n-i.val), mem_algebraicClosure_iff.mpr (halg _)⟩
  have hlow := small_support (show 1 < B by omega) b hb (n := n) (fun j _ => hdeg j)
    (fun j _ => hstep j) a (fun _ => rfl)
  let e : Fin (n+1) ≃ Vars n := finSuccEquivLast
  let α (i : Vars n) : ℝ := Option.elim i 1 (fun j => emb (a j))
  have ha : ∀ i, IsAlgebraic ℚ (α i) := by
    rintro (_ | i)
    · exact isAlgebraic_one
    · exact halg _
  refine ⟨α ∘ e, fun i => ha _, ?_⟩
  intro p hp
  have hf := finite_by_descent boxTh a (B := B) (by omega) (by omega) hlow (rename e p)
    ((map_ne_zero_iff _ (rename_injective e e.injective)).mpr hp)
  have heq (x : ℤ) : vals a x = fun i => ⌊α i * (x : ℝ)⌋ := by
    funext i
    cases i <;> simp [vals, α]
  refine hf.subset fun x hx => ?_
  change eval (vals a x) (rename e p) = 0
  rw [eval_rename, heq]
  exact hx

end Beatty

theorem OMA.solution : type_of% @OMA.S_mo_23163.main := by
  have h : Beatty.Boxes := by
    intro I f o t M hM ha ε hε
    exact Schmidt.parallelepiped_theorem M hM ha hε
  exact Beatty.solve h
