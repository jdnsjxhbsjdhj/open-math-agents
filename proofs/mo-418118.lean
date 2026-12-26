import OMAStatements.S_mo_418118
import Mathlib

namespace OMA_Helpers
open MvPolynomial OMA.S_mo_418118

lemma words_span {k A ι : Type} [Field k] [Ring A] [Algebra k A] (x : ι → A)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) (a : A) :
    a ∈ Submodule.span k (Set.range (fun w : List ι => (w.map x).prod)) := by
  have h : a ∈ Subalgebra.toSubmodule (Algebra.adjoin k (Set.range x)) := by rw [hx]; trivial
  rw [Algebra.adjoin_eq_span] at h
  refine Submodule.span_mono ?_ h
  intro y hy
  induction hy using Submonoid.closure_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨[i], by simp⟩
  | one => exact ⟨[], by simp⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, rfl⟩ := ha
    obtain ⟨v, rfl⟩ := hb
    exact ⟨u ++ v, by simp⟩

lemma word_smul {k B M ι : Type} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M]
    [Module B M] [IsScalarTower k B M] (x : ι → B) (e : ℕ → M) (c : ℕ × ι → k)
    (h : ∀ n i, x i • e n = c (n, i) • e (n + 1)) (n : ℕ) (w : List ι) :
    (w.map x).prod • e n = eval c (wordPoly k n w) • e (n + w.length) := by
  induction w with
  | nil => simp [wordPoly]
  | cons j w ih =>
    rw [List.map_cons, List.prod_cons, mul_smul, ih, smul_comm, h, smul_smul]
    simp only [wordPoly, map_mul, eval_X, List.length_cons, add_assoc]
    rw [mul_comm]

lemma sum_smul' {k B M ι : Type} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M]
    [Module B M] [IsScalarTower k B M] (x : ι → B) (e : ℕ → M) (c : ℕ × ι → k)
    (h : ∀ n i, x i • e n = c (n, i) • e (n + 1)) (n : ℕ) (f : List ι →₀ k) :
    (f.sum (fun w r => r • (w.map x).prod)) • e n =
      ∑ d ∈ f.support.image List.length, eval c (equation f n d) • e (n + d) := by
  rw [Finsupp.sum, Finset.sum_smul,
    ← Finset.sum_fiberwise_of_maps_to (t := f.support.image List.length) (g := List.length)
      (fun w hw => Finset.mem_image_of_mem _ hw)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [equation, map_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun w hw => ?_
  rw [smul_assoc, word_smul x e c h, smul_smul, (Finset.mem_filter.1 hw).2]
  simp

lemma coord {k B M ι : Type} [Field k] [Ring B] [Algebra k B] [AddCommGroup M] [Module k M]
    [Module B M] [IsScalarTower k B M] (x : ι → B) (e : Module.Basis ℕ k M) (c : ℕ × ι → k)
    (h : ∀ n i, x i • e n = c (n, i) • e (n + 1)) (n d : ℕ) (f : List ι →₀ k) :
    e.repr ((f.sum (fun w r => r • (w.map x).prod)) • e n) (n + d) = eval c (equation f n d) := by
  rw [sum_smul' x e c h, map_sum, Finsupp.finset_sum_apply]
  simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    add_right_inj, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · rw [equation, Finset.filter_eq_empty_iff.2]
    · simp
    · intro w hw hl
      exact hd (hl ▸ Finset.mem_image_of_mem _ hw)

section
variable {k A ι : Type} [Field k] [Ring A] [Algebra k A] {gr : ℕ → Submodule k A}

lemma one_dim (P : PointModule k A gr) (n : ℕ) {v m : P.M} (hv : v ∈ P.piece n) (h0 : v ≠ 0)
    (hm : m ∈ P.piece n) : ∃ r : k, m = r • v := by
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : P.piece n)
    (by simpa [Subtype.ext_iff] using h0)).1 (P.dim_one n) ⟨m, hm⟩
  exact ⟨r, (congrArg Subtype.val hr).symm⟩

lemma exists_basis (P : PointModule k A gr) (e : ℕ → P.M) (he : ∀ n, e n ∈ P.piece n ∧ e n ≠ 0) :
    ∃ b : Module.Basis ℕ k P.M, ∀ n, b n = e n := by
  have li : LinearIndependent k e :=
    P.internal.submodule_iSupIndep.linearIndependent _ (fun n => (he n).1) (fun n => (he n).2)
  have sp : ⊤ ≤ Submodule.span k (Set.range e) := by
    rw [← P.internal.submodule_iSup_eq_top]
    refine iSup_le fun n m hm => ?_
    obtain ⟨r, rfl⟩ := one_dim P n (he n).1 (he n).2 hm
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  exact ⟨Module.Basis.mk li sp, fun n => by simp⟩

lemma exists_coord (x : ι → A) (hx1 : ∀ i, x i ∈ gr 1) (P : PointModule k A gr) :
    ∃ c, IsCoord x P c := by
  have h : ∀ n, ∃ v : P.M, v ∈ P.piece n ∧ v ≠ 0 := fun n => by
    have : Nontrivial (P.piece n) :=
      Module.nontrivial_of_finrank_pos (R := k) (by rw [P.dim_one n]; exact one_pos)
    obtain ⟨v, hv⟩ := exists_ne (0 : P.piece n)
    exact ⟨v, v.2, by simpa using hv⟩
  choose e he using h
  have h2 : ∀ p : ℕ × ι, ∃ r : k, x p.2 • e p.1 = r • e (p.1 + 1) := fun p =>
    one_dim P (p.1 + 1) (he _).1 (he _).2
      (by rw [add_comm]; exact P.graded 1 p.1 _ _ (hx1 p.2) (he p.1).1)
  choose c hc using h2
  exact ⟨c, e, he, fun n i => hc (n, i)⟩

lemma coord_point (x : ι → A) (hx : Algebra.adjoin k (Set.range x) = ⊤) (P : PointModule k A gr)
    (c : ℕ × ι → k) (hc : IsCoord x P c) : IsPoint x c := by
  obtain ⟨e, he, hec⟩ := hc
  obtain ⟨b, hb⟩ := exists_basis P e he
  have hbc : ∀ n i, x i • b n = c (n, i) • b (n + 1) := by simpa [hb] using hec
  refine ⟨fun n => ?_, fun f hf n d => ?_⟩
  · by_contra hcon
    push Not at hcon
    have h1 : b (n + 1) ∈ Submodule.span A {b 0} := by
      have h2 : (⊤ : Submodule A P.M) ≤ Submodule.span A {b 0} := by
        rw [← P.generated, Submodule.span_le]
        intro m hm
        obtain ⟨r, rfl⟩ := one_dim P 0 (he 0).1 (he 0).2 hm
        rw [← hb, ← algebraMap_smul A r (b 0)]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      exact h2 trivial
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (words_span x hx a)
    have h3 := coord x b c hbc 0 (n + 1) f
    rw [ha, equation, map_sum, Finset.sum_eq_zero] at h3
    · simp at h3
    · intro w hw
      obtain ⟨-, hw⟩ := Finset.mem_filter.1 hw
      cases w with
      | nil => simp at hw
      | cons j w =>
        have : w.length = n := by simpa using hw
        simp [wordPoly, this, hcon]
  · rw [← coord x b c hbc n d f, show f.sum (fun w r => r • (w.map x).prod) = 0 from hf]
    simp

lemma smul_comm_of_gen (x : ι → A) (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (P Q : PointModule k A gr) (φ : P.M →ₗ[k] Q.M) (h : ∀ i m, φ (x i • m) = x i • φ m)
    (a : A) : ∀ m, φ (a • m) = a • φ m := by
  have ha : a ∈ Algebra.adjoin k (Set.range x) := by rw [hx]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | algebraMap r => intro m; simp
  | add a b _ _ ha hb => intro m; simp [add_smul, ha, hb]
  | mul a b _ _ ha hb => intro m; simp [mul_smul, ha, hb]

lemma iso_iff (x : ι → A) (hx : Algebra.adjoin k (Set.range x) = ⊤)
    (P Q : PointModule k A gr) (c d : ℕ × ι → k) (hc : IsCoord x P c) (hd : IsCoord x Q d) :
    Iso P Q ↔ SamePoint c d := by
  obtain ⟨e, he, hec⟩ := hc
  obtain ⟨e', he', hec'⟩ := hd
  constructor
  · rintro ⟨φ, hφ⟩
    have h : ∀ n, ∃ r : k, φ (e n) = r • e' n := fun n =>
      one_dim Q n (he' n).1 (he' n).2 (hφ n _ (he n).1)
    choose u hu using h
    have hu0 : ∀ n, u n ≠ 0 := fun n h0 => by
      have := hu n
      rw [h0, zero_smul] at this
      exact (he n).2 (by simpa using this)
    have hk : ∀ (r : k) (m : P.M), φ (r • m) = r • φ m := fun r m =>
      φ.toLinearMap.map_smul_of_tower r m
    refine fun n => ⟨u (n + 1) / u n, div_ne_zero (hu0 _) (hu0 _), fun i => ?_⟩
    have h1 : φ (x i • e n) = x i • φ (e n) := map_smul _ _ _
    rw [hec, hu, hk, hu, smul_comm (x i), hec', smul_smul, smul_smul] at h1
    have h2 := smul_left_injective k (he' (n + 1)).2 h1
    have := hu0 n
    field_simp
    linear_combination -h2
  · intro h
    choose u hu0 hu using h
    obtain ⟨b, hb⟩ := exists_basis P e he
    obtain ⟨b', hb'⟩ := exists_basis Q e' he'
    let v : ℕ → k := fun n => ∏ j ∈ Finset.range n, u j
    have hv : ∀ n, v n ≠ 0 := fun n => Finset.prod_ne_zero_iff.2 fun j _ => hu0 j
    let φ : P.M ≃ₗ[k] Q.M :=
      b.equiv (b'.unitsSMul fun n => Units.mk0 (v n) (hv n)) (Equiv.refl ℕ)
    have hφ : ∀ n, φ (e n) = v n • e' n := fun n => by
      rw [← hb, ← hb']
      simp [φ, Module.Basis.unitsSMul_apply, Units.smul_def]
    have hx' : ∀ i m, φ (x i • m) = x i • φ m := by
      intro i m
      induction b.mem_span m using Submodule.span_induction with
      | zero => simp
      | add m m' _ _ h h' => simp only [smul_add, map_add, h, h']
      | smul r m _ h => rw [smul_comm, map_smul, h, map_smul, smul_comm]
      | mem y hy =>
        obtain ⟨n, rfl⟩ := hy
        rw [hb, hec, map_smul, hφ, hφ, smul_comm (x i), hec', hu, smul_smul, smul_smul]
        congr 1
        simp only [v, Finset.prod_range_succ]
        ring
    have key := smul_comm_of_gen x hx P Q φ.toLinearMap hx'
    refine ⟨{ φ with map_smul' := fun a m => key a m }, fun n m hm => ?_⟩
    obtain ⟨r, rfl⟩ := one_dim P n (he n).1 (he n).2 hm
    change φ (r • e n) ∈ _
    rw [map_smul, hφ]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (he' n).1)

lemma gr_span [GradedAlgebra gr] (x : ι → A) (hx1 : ∀ i, x i ∈ gr 1)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) (i : ℕ) (a : A) (ha : a ∈ gr i) :
    a ∈ Submodule.span k {y | ∃ w : List ι, w.length = i ∧ y = (w.map x).prod} := by
  have hw : ∀ w : List ι, (w.map x).prod ∈ gr w.length := by
    intro w
    induction w with
    | nil => simpa using SetLike.GradedOne.one_mem (A := gr)
    | cons j w ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      exact SetLike.GradedMul.mul_mem (hx1 j) ih
  have h : ∀ a : A, GradedAlgebra.proj gr i a ∈
      Submodule.span k {y | ∃ w : List ι, w.length = i ∧ y = (w.map x).prod} := by
    intro a
    induction words_span x hx a using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rw [GradedAlgebra.proj_apply]
      by_cases hl : w.length = i
      · subst hl
        rw [DirectSum.decompose_of_mem_same _ (hw w)]
        exact Submodule.subset_span ⟨w, rfl, rfl⟩
      · rw [DirectSum.decompose_of_mem_ne _ (hw w) hl]
        exact zero_mem _
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have := h a
  rwa [GradedAlgebra.proj_apply, DirectSum.decompose_of_mem_same _ ha] at this

lemma exists_action (x : ι → A) (hx : Algebra.adjoin k (Set.range x) = ⊤) (c : ℕ × ι → k)
    (hc : IsPoint x c) : ∃ ρ : A →ₐ[k] Module.End k (ℕ →₀ k),
      ∀ i n, ρ (x i) (Finsupp.single n 1) = c (n, i) • Finsupp.single (n + 1) 1 := by
  let X : ι → Module.End k (ℕ →₀ k) := fun i =>
    Finsupp.linearCombination k (fun n => c (n, i) • Finsupp.single (n + 1) (1 : k))
  have hX : ∀ n i, X i • (Finsupp.single n (1 : k)) =
      c (n, i) • Finsupp.single (n + 1) (1 : k) := by
    intro n i
    simp [X]
  let π := FreeAlgebra.lift k x
  let R := FreeAlgebra.lift k X
  have hπ : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hx, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨FreeAlgebra.ι k i, by simp [π]⟩
  have ker : ∀ z, π z = 0 → R z = 0 := by
    intro z hz
    obtain ⟨f, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1
      (words_span (FreeAlgebra.ι k) (FreeAlgebra.adjoin_range_ι k ι) z)
    have h1 : IsRelation x f := by
      rw [IsRelation, ← hz]
      simp [Finsupp.sum, π, map_sum, map_list_prod, Function.comp_def]
    have h2 : R (f.sum fun w r => r • (w.map (FreeAlgebra.ι k)).prod) =
        f.sum fun w r => r • (w.map X).prod := by
      simp [Finsupp.sum, R, map_sum, map_list_prod, Function.comp_def]
    rw [h2]
    refine Finsupp.basisSingleOne.ext fun n => ?_
    have h3 := sum_smul' X (fun n => Finsupp.single n (1 : k)) c hX n f
    simp only [hc.2 f h1, zero_smul, Finset.sum_const_zero] at h3
    simpa using h3
  have wd : ∀ z z', π z = π z' → R z = R z' := fun z z' h => by
    have h1 : π (z + (-1 : k) • z') = 0 := by rw [map_add, map_smul, h]; simp
    have h2 := ker _ h1
    rw [map_add, map_smul] at h2
    refine LinearMap.ext fun m => ?_
    have h3 := LinearMap.congr_fun h2 m
    rw [LinearMap.add_apply, LinearMap.smul_apply, neg_one_smul, LinearMap.zero_apply] at h3
    exact add_neg_eq_zero.1 h3
  choose s hs using hπ
  refine ⟨{ toFun := fun a => R (s a), map_one' := ?_, map_mul' := ?_, map_zero' := ?_,
            map_add' := ?_, commutes' := ?_ }, ?_⟩
  · rw [← map_one R]; exact wd _ _ (by rw [hs, map_one])
  · intro a b; rw [← map_mul R]; exact wd _ _ (by rw [hs, map_mul, hs, hs])
  · rw [← map_zero R]; exact wd _ _ (by rw [hs, map_zero])
  · intro a b; rw [← map_add R]; exact wd _ _ (by rw [hs, map_add, hs, hs])
  · intro r; rw [← AlgHom.commutes R]; exact wd _ _ (by rw [hs, AlgHom.commutes])
  · intro i n
    change R (s (x i)) _ = _
    rw [wd (s (x i)) (FreeAlgebra.ι k i) (by rw [hs]; simp [π])]
    simpa [R] using hX n i

lemma exists_module [GradedAlgebra gr] (x : ι → A) (hx1 : ∀ i, x i ∈ gr 1)
    (hx : Algebra.adjoin k (Set.range x) = ⊤) (c : ℕ × ι → k)
    (hc : IsPoint x c) : ∃ P : PointModule k A gr, IsCoord x P c := by
  obtain ⟨ρ, hρ⟩ := exists_action x hx c hc
  letI mA : Module A (ℕ →₀ k) := Module.compHom (ℕ →₀ k) ρ.toRingHom
  have hsm : ∀ (a : A) (m : ℕ →₀ k), a • m = ρ a m := fun _ _ => rfl
  haveI tw : IsScalarTower k A (ℕ →₀ k) := ⟨fun r a m => by simp [hsm]⟩
  let e : ℕ → (ℕ →₀ k) := fun n => Finsupp.single n 1
  have he : ∀ n i, x i • e n = c (n, i) • e (n + 1) := fun n i => hρ i n
  have li : LinearIndependent k e := by
    simpa [e] using (Finsupp.basisSingleOne (R := k) (ι := ℕ)).linearIndependent
  have sp : Submodule.span k (Set.range e) = ⊤ := by
    simpa [e] using (Finsupp.basisSingleOne (R := k) (ι := ℕ)).span_eq
  have hgen : ∀ n, e n ∈ Submodule.span A
      ((Submodule.span k {e 0} : Submodule k (ℕ →₀ k)) : Set (ℕ →₀ k)) := by
    intro n
    induction n with
    | zero => exact Submodule.subset_span (Submodule.subset_span rfl)
    | succ n ih =>
      obtain ⟨i, hi⟩ := hc.1 n
      have : e (n + 1) = (algebraMap k A (c (n, i))⁻¹) • x i • e n := by
        rw [he, algebraMap_smul, smul_smul, inv_mul_cancel₀ hi, one_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ih)
  refine ⟨{ M := ℕ →₀ k
            group := inferInstance
            modk := inferInstance
            modA := mA
            tower := tw
            piece := fun n => Submodule.span k {e n}
            internal := ?_
            graded := ?_
            dim_one := fun n => finrank_span_singleton (li.ne_zero n)
            generated := ?_ }, e, ?_, he⟩
  · refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      li.iSupIndep_span_singleton ?_
    rw [← Submodule.span_range_eq_iSup, sp]
  · intro i n a m ha hm
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hm
    rw [smul_comm]
    refine Submodule.smul_mem _ _ ?_
    have hs := gr_span x hx1 hx i a ha
    clear ha
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl, rfl⟩ := hy
      rw [word_smul x e c he, add_comm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    | zero => rw [zero_smul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
    | smul r a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ _ ha
  · rw [eq_top_iff]
    intro m _
    have hm : m ∈ Submodule.span k (Set.range e) := by rw [sp]; trivial
    induction hm using Submodule.span_induction with
    | mem y hy => obtain ⟨n, rfl⟩ := hy; exact hgen n
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem (ha trivial) (hb trivial)
    | smul r a _ ha => rw [← algebraMap_smul A r a]; exact Submodule.smul_mem _ _ (ha trivial)
  · exact fun n => ⟨Submodule.subset_span rfl, li.ne_zero n⟩

end
end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_418118.main := by
  intro k A ι _ _ _ _ gr _ x hx1 hx
  exact ⟨OMA_Helpers.exists_coord x hx1, OMA_Helpers.coord_point x hx,
    OMA_Helpers.exists_module x hx1 hx, OMA_Helpers.iso_iff x hx⟩
