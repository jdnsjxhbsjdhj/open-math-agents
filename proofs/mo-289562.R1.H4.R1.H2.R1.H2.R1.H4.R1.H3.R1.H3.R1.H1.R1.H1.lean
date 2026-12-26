import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

open CategoryTheory CategoryTheory.Abelian PowerSeries

noncomputable section

/-! Part 1: Degree completion ring and its Jacobson quotient -/

private def completion {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    Subring (PowerSeries R) where
  carrier := {f | ∀ i : ℕ, coeff i f ∈ A i}
  one_mem' := by
    intro i
    cases i with
    | zero => rw [coeff_zero_one]; exact SetLike.GradedOne.one_mem
    | succ i => simp [coeff_one]
  mul_mem' := by
    intro f g hf hg i
    rw [coeff_mul]
    refine (A i).sum_mem ?_
    intro p hp
    obtain ⟨j, k⟩ := p
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    subst i
    exact SetLike.GradedMul.mul_mem (hf j) (hg k)
  zero_mem' := by intro i; simp
  add_mem' := by
    intro f g hf hg i
    rw [map_add]
    exact (A i).add_mem (hf i) (hg i)
  neg_mem' := by
    intro f hf i
    rw [map_neg]
    exact (A i).neg_mem (hf i)

private def constant {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    completion A →+* A 0 :=
  ((PowerSeries.constantCoeff (R := R)).comp (completion A).subtype).codRestrict
    (SetLike.GradeZero.subsemiring A) (fun f ↦ by
      change constantCoeff (f : PowerSeries R) ∈ A 0
      rw [← coeff_zero_eq_constantCoeff_apply]
      exact f.2 0)

private lemma constant_surjective {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    Function.Surjective (constant A) := by
  intro x
  refine ⟨⟨C (x : R), ?_⟩, ?_⟩
  · intro i
    cases i with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ i => simp
  · apply Subtype.ext
    exact constantCoeff_C (x : R)

private lemma inverse_mem {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (f : completion A) : PowerSeries.invOfUnit (f : PowerSeries R) 1 ∈ completion A := by
  change ∀ i : ℕ, coeff i (invOfUnit (f : PowerSeries R) 1) ∈ A i
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [coeff_invOfUnit]
    by_cases hi : i = 0
    · subst i
      simp only [if_true, inv_one, Units.val_one]
      exact SetLike.GradedOne.one_mem
    · simp only [hi, if_false, inv_one, Units.val_one, neg_mul, one_mul]
      apply (A i).neg_mem
      refine (A i).sum_mem ?_
      intro p hp
      obtain ⟨j, k⟩ := p
      have heq := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hk : k < i
      · rw [if_pos hk, ← heq]
        exact SetLike.GradedMul.mul_mem (f.2 j) (ih k hk)
      · rw [if_neg hk]
        exact (A i).zero_mem

private lemma isUnit_of_constant_eq_one {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (f : completion A) (h : constant A f = 1) : IsUnit f := by
  have h' : PowerSeries.constantCoeff (f : PowerSeries R) = ↑(1 : Rˣ) :=
    congrArg Subtype.val h
  let g : completion A := ⟨invOfUnit (f : PowerSeries R) 1, inverse_mem A f⟩
  exact ⟨⟨f, g, Subtype.ext (mul_invOfUnit _ _ h'), Subtype.ext (invOfUnit_mul _ _ h')⟩, rfl⟩

private lemma ker_constant_le_jacobson {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    RingHom.ker (constant A) ≤ Ring.jacobson (completion A) := by
  intro f hf
  rw [Ring.jacobson_eq_sInf_isMaximal, Submodule.mem_sInf]
  intro I hI
  by_contra hn
  obtain ⟨r, i, hi, hri⟩ := hI.exists_inv hn
  have he : i = 1 - r * f := by
    have hh := congrArg (fun x => x - r * f) hri
    simpa [add_sub_cancel_left] using hh
  rw [he] at hi
  have hconst : constant A (1 - r * f) = 1 := by
    rw [map_sub, map_mul, RingHom.mem_ker.mp hf, mul_zero, map_one, sub_zero]
  exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hi (isUnit_of_constant_eq_one A _ hconst))

private def completionResidue {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    completion A →+* (A 0 ⧸ Ring.jacobson (A 0)) :=
  (Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (constant A)

private lemma completionResidue_surjective {R : Type} [Ring R] (A : ℕ → AddSubgroup R)
    [GradedRing A] : Function.Surjective (completionResidue A) :=
  Ideal.Quotient.mk_surjective.comp (constant_surjective A)

private lemma ker_completionResidue {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    RingHom.ker (completionResidue A) = Ring.jacobson (completion A) := by
  let _ : RingHomSurjective (constant A) := ⟨constant_surjective A⟩
  change Ideal.comap (constant A) (RingHom.ker (Ideal.Quotient.mk (Ring.jacobson (A 0)))) = _
  rw [Ideal.mk_ker]
  exact Module.comap_jacobson_of_ker_le (f := (constant A).toSemilinearMap)
    (constant_surjective A) (ker_constant_le_jacobson A)

private def completionResidueEquiv {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    (completion A ⧸ Ring.jacobson (completion A)) ≃+* (A 0 ⧸ Ring.jacobson (A 0)) :=
  (Ideal.quotEquivOfEq (ker_completionResidue A).symm).trans
    (RingHom.quotientKerEquivOfSurjective (completionResidue_surjective A))

private lemma completionResidueEquiv_mk {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (b : completion A) :
    completionResidueEquiv A (Ideal.Quotient.mk (Ring.jacobson (completion A)) b) =
      completionResidue A b := by
  rfl

/-! Part 2: N-graded left R-modules and graded sections -/

private structure GradedMod {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] where
  carrier : Type
  addCommGroup : AddCommGroup carrier
  module : Module R carrier
  piece : ℕ → AddSubgroup carrier
  smul_mem : ∀ {i j : ℕ} {r : R} {x : carrier}, r ∈ A i → x ∈ piece j → r • x ∈ piece (i + j)
  proj : ℕ → carrier →+ carrier
  proj_mem : ∀ i x, proj i x ∈ piece i
  proj_of_mem_same : ∀ {i : ℕ} {x : carrier}, x ∈ piece i → proj i x = x
  proj_of_mem_ne : ∀ {i j : ℕ} {x : carrier}, x ∈ piece i → j ≠ i → proj j x = 0
  sum_proj : ∀ x : carrier, ∃ s : Finset ℕ, (∀ i, i ∉ s → proj i x = 0) ∧ ∑ i ∈ s, proj i x = x

private instance {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A] (M : GradedMod A) :
    AddCommGroup M.carrier := M.addCommGroup

private instance {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A] (M : GradedMod A) :
    Module R M.carrier := M.module

private lemma sum_proj_of_subset {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    (M : GradedMod A) {x : M.carrier} {s : Finset ℕ} (hs : ∀ i, i ∉ s → M.proj i x = 0) :
    ∑ i ∈ s, M.proj i x = x := by
  classical
  obtain ⟨t, ht, hsum⟩ := M.sum_proj x
  have h1 : ∑ i ∈ s, M.proj i x = ∑ i ∈ s ∪ t, M.proj i x :=
    Finset.sum_subset Finset.subset_union_left (fun i _ hi => hs i hi)
  have h2 : ∑ i ∈ t, M.proj i x = ∑ i ∈ s ∪ t, M.proj i x :=
    Finset.sum_subset Finset.subset_union_right (fun i _ hi => ht i hi)
  rw [h1, ← h2, hsum]

private lemma proj_smul_of_mem {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    (M : GradedMod A) {e : ℕ} {r : R} (hr : r ∈ A e) (d : ℕ) (x : M.carrier) :
    M.proj (e + d) (r • x) = r • M.proj d x := by
  classical
  obtain ⟨s, hs, _⟩ := M.sum_proj x
  have hsum : ∑ j ∈ insert d s, M.proj j x = x :=
    sum_proj_of_subset M (fun j hj => hs j (fun hjs => hj (Finset.mem_insert_of_mem hjs)))
  conv_lhs => rw [← hsum]
  rw [Finset.smul_sum, map_sum, Finset.sum_eq_single d]
  · exact M.proj_of_mem_same (M.smul_mem hr (M.proj_mem d x))
  · intro j _ hjd
    exact M.proj_of_mem_ne (M.smul_mem hr (M.proj_mem j x)) (by omega)
  · intro hd
    exact (hd (Finset.mem_insert_self d s)).elim

private lemma hom_comm_proj {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    {M N : GradedMod A} (f : M.carrier →ₗ[R] N.carrier)
    (hf : ∀ i x, x ∈ M.piece i → f x ∈ N.piece i) (k : ℕ) (x : M.carrier) :
    N.proj k (f x) = f (M.proj k x) := by
  classical
  obtain ⟨s, hs, _⟩ := M.sum_proj x
  have hsum : ∑ j ∈ insert k s, M.proj j x = x :=
    sum_proj_of_subset M (fun j hj => hs j (fun hjs => hj (Finset.mem_insert_of_mem hjs)))
  conv_lhs => rw [← hsum]
  rw [map_sum, map_sum, Finset.sum_eq_single k]
  · exact N.proj_of_mem_same (hf k _ (M.proj_mem k x))
  · intro j _ hjk
    exact N.proj_of_mem_ne (hf j _ (M.proj_mem j x)) (Ne.symm hjk)
  · intro hk
    exact (hk (Finset.mem_insert_self k s)).elim

private lemma exists_graded_section {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    {M N : GradedMod A} (p : M.carrier →ₗ[R] N.carrier)
    (hp : ∀ i x, x ∈ M.piece i → p x ∈ N.piece i)
    (s : N.carrier →ₗ[R] M.carrier) (hps : p.comp s = LinearMap.id) :
    ∃ s0 : N.carrier →ₗ[R] M.carrier,
      (∀ i x, x ∈ N.piece i → s0 x ∈ M.piece i) ∧ p.comp s0 = LinearMap.id := by
  let f (x : N.carrier) : M.carrier := ∑ᶠ i : ℕ, M.proj i (s (N.proj i x))
  have hfin (x : N.carrier) :
      (Function.support fun i : ℕ => M.proj i (s (N.proj i x))).Finite := by
    obtain ⟨t, ht, _⟩ := N.sum_proj x
    refine (t.finite_toSet).subset ?_
    intro i hi
    by_contra hit
    apply hi
    simp only [ht i hit, map_zero]
  have hf_mem {d : ℕ} {x : N.carrier} (hx : x ∈ N.piece d) :
      f x = M.proj d (s x) := by
    dsimp only [f]
    rw [finsum_eq_single _ d]
    · rw [N.proj_of_mem_same hx]
    · intro i hi
      rw [N.proj_of_mem_ne hx hi, map_zero, map_zero]
  have hf_add (x y : N.carrier) : f (x + y) = f x + f y := by
    dsimp only [f]
    have heq : (fun i : ℕ => M.proj i (s (N.proj i (x + y)))) =
        fun i : ℕ => M.proj i (s (N.proj i x)) + M.proj i (s (N.proj i y)) := by
      funext i
      simp only [map_add]
    rw [heq, finsum_add_distrib (hfin x) (hfin y)]
  let fAdd : N.carrier →+ M.carrier :=
    { toFun := f
      map_zero' := by simp [f]
      map_add' := hf_add }
  have hf_smul_homog {e d : ℕ} {r : R} {x : N.carrier} (hr : r ∈ A e) (hx : x ∈ N.piece d) :
      f (r • x) = r • f x := by
    rw [hf_mem (N.smul_mem hr hx), hf_mem hx, map_smul, proj_smul_of_mem M hr d (s x)]
  have hf_smul (r : R) (x : N.carrier) : f (r • x) = r • f x := by
    refine DirectSum.Decomposition.inductionOn A ?_ ?_ ?_ r
    · simp [f]
    · intro e a
      obtain ⟨t, _, hsum⟩ := N.sum_proj x
      conv_lhs => rw [← hsum]
      conv_rhs => rw [← hsum]
      rw [Finset.smul_sum]
      change fAdd (∑ d ∈ t, (a : R) • N.proj d x) = (a : R) • fAdd (∑ d ∈ t, N.proj d x)
      rw [map_sum, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      exact hf_smul_homog a.2 (N.proj_mem d x)
    · intro r1 r2 h1 h2
      rw [add_smul, hf_add, h1, h2, add_smul]
  let s0 : N.carrier →ₗ[R] M.carrier :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  refine ⟨s0, ?_, ?_⟩
  · intro i x hx
    change f x ∈ M.piece i
    rw [hf_mem hx]
    exact M.proj_mem i (s x)
  · ext x
    obtain ⟨t, _, hsum⟩ := N.sum_proj x
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    conv_lhs => rw [← hsum]
    conv_rhs => rw [← hsum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    change p (f (N.proj d x)) = N.proj d x
    rw [hf_mem (N.proj_mem d x), ← hom_comm_proj p hp d (s (N.proj d x))]
    have hsec : p (s (N.proj d x)) = N.proj d x := LinearMap.congr_fun hps (N.proj d x)
    rw [hsec, N.proj_of_mem_same (N.proj_mem d x)]

/-! Part 3: Graded free modules, homogeneous submodules, and presentations -/

private def freeMod {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (m : ℕ) (d : Fin m → ℕ) : GradedMod A where
  carrier := Fin m → R
  addCommGroup := inferInstance
  module := inferInstance
  piece k :=
    { carrier := {v | ∀ j : Fin m, if d j ≤ k then v j ∈ A (k - d j) else v j = 0}
      zero_mem' := fun j => by
        by_cases h : d j ≤ k
        · simp [h]
        · simp [h]
      add_mem' := fun {u v} hu hv j => by
        by_cases h : d j ≤ k
        · simpa [h] using (A (k - d j)).add_mem (by simpa [h] using hu j) (by simpa [h] using hv j)
        · simp [h, show u j = 0 by simpa [h] using hu j, show v j = 0 by simpa [h] using hv j]
      neg_mem' := fun {v} hv j => by
        by_cases h : d j ≤ k
        · simpa [h] using (A (k - d j)).neg_mem (by simpa [h] using hv j)
        · simp [h, show v j = 0 by simpa [h] using hv j] }
  smul_mem := fun {i k r v} hr hv j => by
    by_cases h1 : d j ≤ k
    · have h2 : d j ≤ i + k := by omega
      rw [if_pos h2]
      have hvk : v j ∈ A (k - d j) := by simpa [h1] using hv j
      have hmul : r * v j ∈ A (i + (k - d j)) := SetLike.GradedMul.mul_mem hr hvk
      have heq : i + (k - d j) = i + k - d j := by omega
      rwa [heq] at hmul
    · have hvz : v j = 0 := by simpa [h1] using hv j
      by_cases h2 : d j ≤ i + k
      · simp [h2, hvz]
      · simp [h2, hvz]
  proj k :=
    { toFun := fun v j => if d j ≤ k then GradedRing.proj A (k - d j) (v j) else 0
      map_zero' := by funext j; split_ifs <;> simp
      map_add' := fun u v => by
        funext j
        change (if d j ≤ k then GradedRing.proj A (k - d j) (u j + v j) else 0) =
          (if d j ≤ k then GradedRing.proj A (k - d j) (u j) else 0) +
          (if d j ≤ k then GradedRing.proj A (k - d j) (v j) else 0)
        by_cases h : d j ≤ k <;> simp [h] }
  proj_mem := fun k v j => by
    by_cases h : d j ≤ k
    · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos h, GradedRing.proj_apply]
      exact (DirectSum.decompose A (v j) (k - d j)).2
    · simp [h]
  proj_of_mem_same := fun {k v} hv => by
    funext j
    by_cases h : d j ≤ k
    · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos h, GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_same A (by simpa [h] using hv j)
    · simp [h, show v j = 0 by simpa [h] using hv j]
  proj_of_mem_ne := fun {i k v} hv hki => by
    funext j
    by_cases hk : d j ≤ k
    · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos hk, GradedRing.proj_apply]
      by_cases hi : d j ≤ i
      · have hne : i - d j ≠ k - d j := by omega
        exact DirectSum.decompose_of_mem_ne A (by simpa [hi] using hv j) hne
      · have hvz : v j = 0 := by simpa [hi] using hv j
        simp [hvz]
    · simp [hk]
  sum_proj := fun v => by
    classical
    let s : Finset ℕ :=
      Finset.univ.biUnion fun j : Fin m => (DirectSum.decompose A (v j)).support.image (· + d j)
    refine ⟨s, ?_, ?_⟩
    · intro i hi
      funext j
      by_cases h : d j ≤ i
      · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, if_pos h, GradedRing.proj_apply]
        have hnot : i - d j ∉ (DirectSum.decompose A (v j)).support := by
          intro hmem
          apply hi
          rw [Finset.mem_biUnion]
          refine ⟨j, Finset.mem_univ j, Finset.mem_image.mpr ⟨i - d j, hmem, by omega⟩⟩
        rw [DFinsupp.notMem_support_iff.mp hnot]
        rfl
      · simp [h]
    · funext j
      rw [Finset.sum_apply]
      let tj : Finset ℕ := (DirectSum.decompose A (v j)).support.image (· + d j)
      have hsub : tj ⊆ s :=
        Finset.subset_biUnion_of_mem
          (fun j : Fin m => (DirectSum.decompose A (v j)).support.image (· + d j))
          (Finset.mem_univ j)
      have hzero : ∀ i ∈ s, i ∉ tj →
          (if d j ≤ i then GradedRing.proj A (i - d j) (v j) else 0) = 0 := by
        intro i _ hitj
        by_cases h : d j ≤ i
        · rw [if_pos h, GradedRing.proj_apply]
          have hnot : i - d j ∉ (DirectSum.decompose A (v j)).support := fun hm =>
            hitj (Finset.mem_image.mpr ⟨i - d j, hm, by omega⟩)
          rw [DFinsupp.notMem_support_iff.mp hnot]
          rfl
        · rw [if_neg h]
      change ∑ i ∈ s, (if d j ≤ i then GradedRing.proj A (i - d j) (v j) else 0) = v j
      rw [← Finset.sum_subset hsub hzero]
      rw [Finset.sum_image (fun a _ b _ hab => by omega)]
      have hsimp : ∑ l ∈ (DirectSum.decompose A (v j)).support,
          (if d j ≤ l + d j then GradedRing.proj A (l + d j - d j) (v j) else 0) =
          ∑ l ∈ (DirectSum.decompose A (v j)).support, (DirectSum.decompose A (v j) l : R) := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [if_pos (Nat.le_add_left (d j) l), Nat.add_sub_cancel, GradedRing.proj_apply]
      rw [hsimp]
      exact DirectSum.sum_support_decompose A (v j)

private def subMod {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    (M : GradedMod A) (N : Submodule R M.carrier)
    (hN : ∀ x ∈ N, ∀ i : ℕ, M.proj i x ∈ N) : GradedMod A where
  carrier := N
  addCommGroup := inferInstance
  module := inferInstance
  piece i := (M.piece i).comap N.subtype.toAddMonoidHom
  smul_mem := fun {i j r x} hr hx => M.smul_mem hr hx
  proj i :=
    { toFun := fun x => ⟨M.proj i x.1, hN x.1 x.2 i⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x.1 y.1) }
  proj_mem := fun i x => M.proj_mem i x.1
  proj_of_mem_same := fun {i x} hx => Subtype.ext (M.proj_of_mem_same hx)
  proj_of_mem_ne := fun {i j x} hx hji => Subtype.ext (M.proj_of_mem_ne hx hji)
  sum_proj := fun x => by
    obtain ⟨s, hs, hsum⟩ := M.sum_proj x.1
    refine ⟨s, fun i hi => Subtype.ext (hs i hi), Subtype.ext ?_⟩
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hsum

private lemma gradedPresentation {R : Type} [Ring R] {A : ℕ → AddSubgroup R} [GradedRing A]
    (M : GradedMod A) [Module.Finite R M.carrier] :
    ∃ (m : ℕ) (d : Fin m → ℕ) (p : (freeMod A m d).carrier →ₗ[R] M.carrier),
      Function.Surjective p ∧ (∀ k v, v ∈ (freeMod A m d).piece k → p v ∈ M.piece k) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := R) (M := M.carrier)
  choose t _ htsum using fun x : M.carrier => M.sum_proj x
  let T : Finset (ℕ × M.carrier) :=
    S.biUnion fun x => (t x).image fun i => (i, M.proj i x)
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  let m : ℕ := Fintype.card T
  let d : Fin m → ℕ := fun j => (e j).1.1
  let g : Fin m → M.carrier := fun j => (e j).1.2
  have hg_mem : ∀ j : Fin m, g j ∈ M.piece (d j) := by
    intro j
    have hmem : (e j).1 ∈ T := (e j).2
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨x, _, hx⟩ := hmem
    rw [Finset.mem_image] at hx
    obtain ⟨i, _, hi⟩ := hx
    have h1 : d j = i := congrArg Prod.fst hi.symm
    have h2 : g j = M.proj i x := congrArg Prod.snd hi.symm
    rw [h1, h2]
    exact M.proj_mem i x
  let p : (Fin m → R) →ₗ[R] M.carrier :=
    { toFun := fun v => ∑ j : Fin m, v j • g j
      map_add' := fun u v => by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  refine ⟨m, d, p, ?_, ?_⟩
  · intro y
    have hspan : Submodule.span R (Set.range g) = ⊤ := by
      rw [eq_top_iff, ← hS, Submodule.span_le]
      intro x hx
      rw [← htsum x]
      refine Submodule.sum_mem _ fun i hi => ?_
      apply Submodule.subset_span
      have hpair : (i, M.proj i x) ∈ T := by
        rw [Finset.mem_biUnion]
        exact ⟨x, hx, Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
      refine ⟨e.symm ⟨(i, M.proj i x), hpair⟩, ?_⟩
      change (e (e.symm ⟨(i, M.proj i x), hpair⟩)).1.2 = M.proj i x
      rw [Equiv.apply_symm_apply]
    have hy : y ∈ Submodule.span R (Set.range g) := by rw [hspan]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    obtain ⟨v, hv⟩ := hy
    exact ⟨v, hv⟩
  · intro k v hv
    change (∑ j : Fin m, v j • g j) ∈ M.piece k
    refine (M.piece k).sum_mem fun j _ => ?_
    by_cases h : d j ≤ k
    · have hvj : v j ∈ A (k - d j) := by simpa [freeMod, h] using hv j
      have hsm : v j • g j ∈ M.piece (k - d j + d j) := M.smul_mem hvj (hg_mem j)
      rwa [Nat.sub_add_cancel h] at hsm
    · have hvz : v j = 0 := by simpa [freeMod, h] using hv j
      rw [hvz, zero_smul]
      exact (M.piece k).zero_mem

/-! Part 4: Degreewise completion functor on graded modules -/

private abbrev Complete {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (M : GradedMod A) : Type :=
  ∀ i : ℕ, M.piece i

private def completeSmul {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (M : GradedMod A) (b : completion A) (x : Complete A M) : Complete A M :=
  fun i =>
    ⟨∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (b : PowerSeries R) • (x p.2 : M.carrier),
      (M.piece i).sum_mem fun p hp => by
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [← h]
        exact M.smul_mem (b.2 p.1) (x p.2).2⟩

private lemma antidiagonal_triple_sum {α : Type} [AddCommMonoid α] (i : ℕ)
    (f : ℕ → ℕ → ℕ → α) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, f q.1 q.2 p.2) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, f p.1 q.1 q.2 := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s => ⟨(s.2.1, s.2.2 + s.1.2), (s.2.2, s.1.2)⟩)
    (fun t => ⟨(t.1.1 + t.2.1, t.2.2), (t.1.1, t.2.1)⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hs
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at ht ⊢
    exact ⟨by omega, trivial⟩
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hs
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at hs
    have h : c + d = a := hs.2
    subst h
    rfl
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ht
    simp only [Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal] at ht
    have h : c + d = b := ht.2
    subst h
    rfl
  · intro s _
    rfl

private instance completeModule {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (M : GradedMod A) : Module (completion A) (Complete A M) where
  smul := completeSmul A M
  one_smul x := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (1 : PowerSeries R) • (x p.2 : M.carrier)) = _
    rw [Finset.sum_eq_single (0, i)]
    · simp [coeff_one]
    · intro p hp hne
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp1 : p.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by omega))
      simp [coeff_one, hp1]
    · intro h
      exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add i))).elim
  mul_smul a b x := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 ((a : PowerSeries R) * (b : PowerSeries R)) • (x p.2 : M.carrier)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 (a : PowerSeries R) •
          (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, coeff q.1 (b : PowerSeries R) • (x q.2 : M.carrier))
    have hlhs :
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
            coeff p.1 ((a : PowerSeries R) * (b : PowerSeries R)) • (x p.2 : M.carrier)) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1,
            coeff q.1 (a : PowerSeries R) • (coeff q.2 (b : PowerSeries R) • (x p.2 : M.carrier)) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [coeff_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun q _ => mul_smul _ _ _
    have hrhs :
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
            coeff p.1 (a : PowerSeries R) •
              (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, coeff q.1 (b : PowerSeries R) • (x q.2 : M.carrier))) =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2,
            coeff p.1 (a : PowerSeries R) • (coeff q.1 (b : PowerSeries R) • (x q.2 : M.carrier)) := by
      refine Finset.sum_congr rfl fun p _ => Finset.smul_sum
    rw [hlhs, hrhs]
    exact antidiagonal_triple_sum i (fun k l j =>
      coeff k (a : PowerSeries R) • (coeff l (b : PowerSeries R) • (x j : M.carrier)))
  smul_zero a := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (a : PowerSeries R) • (0 : M.carrier)) = 0
    simp
  smul_add a x y := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 (a : PowerSeries R) • ((x p.2 : M.carrier) + (y p.2 : M.carrier))) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (a : PowerSeries R) • (x p.2 : M.carrier)) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (a : PowerSeries R) • (y p.2 : M.carrier))
    simp only [smul_add, Finset.sum_add_distrib]
  add_smul a b x := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 ((a : PowerSeries R) + (b : PowerSeries R)) • (x p.2 : M.carrier)) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (a : PowerSeries R) • (x p.2 : M.carrier)) +
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (b : PowerSeries R) • (x p.2 : M.carrier))
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  zero_smul x := by
    funext i
    apply Subtype.ext
    change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (0 : PowerSeries R) • (x p.2 : M.carrier)) = 0
    simp

private def completeMap {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    {M N : GradedMod A} (f : M.carrier →ₗ[R] N.carrier)
    (hf : ∀ i x, x ∈ M.piece i → f x ∈ N.piece i) :
    Complete A M →ₗ[completion A] Complete A N where
  toFun x i := ⟨f (x i).1, hf i (x i).1 (x i).2⟩
  map_add' x y := by
    funext i
    apply Subtype.ext
    exact map_add f (x i).1 (y i).1
  map_smul' b x := by
    funext i
    apply Subtype.ext
    change f (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (b : PowerSeries R) • (x p.2 : M.carrier)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, coeff p.1 (b : PowerSeries R) • f (x p.2 : M.carrier)
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => map_smul f _ _

private def completeFreeEquiv {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A]
    (m : ℕ) (d : Fin m → ℕ) :
    (Fin m → completion A) ≃ₗ[completion A] Complete A (freeMod A m d) where
  toFun b i :=
    ⟨fun j => if d j ≤ i then coeff (i - d j) (b j : PowerSeries R) else 0,
     fun j => by
       by_cases h : d j ≤ i
       · simp only [if_pos h]
         exact (b j).2 (i - d j)
       · simp [h]⟩
  invFun x j :=
    ⟨PowerSeries.mk fun l => (x (l + d j)).1 j, fun l => by
      rw [coeff_mk]
      have hx := (x (l + d j)).2 j
      have hle : d j ≤ l + d j := Nat.le_add_left (d j) l
      simpa [freeMod, hle] using hx⟩
  left_inv b := by
    funext j
    apply Subtype.ext
    apply PowerSeries.ext
    intro l
    simp only [coeff_mk, Nat.le_add_left, if_true, Nat.add_sub_cancel]
  right_inv x := by
    funext i
    apply Subtype.ext
    funext j
    by_cases h : d j ≤ i
    · have hsub : i - d j + d j = i := Nat.sub_add_cancel h
      simp only [if_pos h, coeff_mk]
      exact congrArg (fun k => (x k).1 j) hsub
    · simp only [if_neg h]
      exact (show (x i).1 j = 0 by simpa [freeMod, h] using (x i).2 j).symm
  map_add' a b := by
    funext i
    apply Subtype.ext
    funext j
    change (if d j ≤ i then coeff (i - d j) ((a j : PowerSeries R) + (b j : PowerSeries R)) else 0) =
      (if d j ≤ i then coeff (i - d j) (a j : PowerSeries R) else 0) +
      (if d j ≤ i then coeff (i - d j) (b j : PowerSeries R) else 0)
    by_cases h : d j ≤ i <;> simp [h]
  map_smul' a b := by
    funext i
    apply Subtype.ext
    funext j
    change (if d j ≤ i then coeff (i - d j) ((a : PowerSeries R) * (b j : PowerSeries R)) else 0) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        coeff p.1 (a : PowerSeries R) •
          (fun k : Fin m => if d k ≤ p.2 then coeff (p.2 - d k) (b k : PowerSeries R) else 0)) j
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases h : d j ≤ i
    · rw [if_pos h, coeff_mul]
      have hsplit :
          (∑ p ∈ Finset.HasAntidiagonal.antidiagonal i,
              coeff p.1 (a : PowerSeries R) *
                (if d j ≤ p.2 then coeff (p.2 - d j) (b j : PowerSeries R) else 0)) =
          ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal i).filter (fun p => d j ≤ p.2),
              coeff p.1 (a : PowerSeries R) * coeff (p.2 - d j) (b j : PowerSeries R) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp
      rw [hsplit]
      refine Finset.sum_nbij'
        (fun q => (q.1, q.2 + d j))
        (fun p => (p.1, p.2 - d j))
        ?_ ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
        exact ⟨by omega, Nat.le_add_left (d j) q.2⟩
      · intro p hp
        rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [Finset.HasAntidiagonal.mem_antidiagonal]
        omega
      · intro q _
        exact Prod.ext rfl (Nat.add_sub_cancel q.2 (d j))
      · intro p hp
        rw [Finset.mem_filter] at hp
        exact Prod.ext rfl (Nat.sub_add_cancel hp.2)
      · intro q _
        simp
    · rw [if_neg h]
      symm
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      have hp2 : ¬ d j ≤ p.2 := by omega
      simp [hp2]

/-! Part 5: Projective dimension ascent by induction -/

private lemma projDim_le_iff (R : Type) [Ring R] (M : ModuleCat.{0} R) (n : ℕ) :
    OMA.S_mo_289562.projDim R M ≤ (n : ℕ∞) ↔ HasProjectiveDimensionLE M n := by
  let _ : HasExt.{0} (ModuleCat.{0} R) := hasExt_of_enoughProjectives.{0} (ModuleCat.{0} R)
  rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
  unfold OMA.S_mo_289562.projDim
  constructor
  · intro h i hi N e
    by_contra hne
    have hnt : Nontrivial (Ext.{0} M N i) := ⟨e, 0, hne⟩
    have hle : (i : ℕ∞) ≤ (n : ℕ∞) := by
      have h1 : (i : ℕ∞) ≤ ⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞) :=
        le_iSup (fun (_ : Nontrivial (Ext.{0} M N i)) => (i : ℕ∞)) hnt
      have h2 : (⨆ (_ : Nontrivial (Ext.{0} M N i)), (i : ℕ∞)) ≤
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun k : ℕ => ⨆ (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) i
      have h3 : (⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) ≤
          ⨆ (N : ModuleCat.{0} R) (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞) :=
        le_iSup (fun N : ModuleCat.{0} R =>
          ⨆ (k : ℕ) (_ : Nontrivial (Ext.{0} M N k)), (k : ℕ∞)) N
      exact le_trans (le_trans (le_trans h1 h2) h3) h
    have hin : i ≤ n := Nat.cast_le.mp hle
    omega
  · intro h
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => ?_
    by_contra hgt
    have hlt : n < k := by
      rw [Nat.cast_le] at hgt
      omega
    obtain ⟨a, b, hab⟩ := hnt
    have ha : a = 0 := h k hlt a
    have hb : b = 0 := h k hlt b
    exact hab (ha.trans hb.symm)

private theorem complete_hasProjectiveDimensionLE
    {R : Type} [Ring R] [IsNoetherianRing R]
    (A : ℕ → AddSubgroup R) [GradedRing A] :
    ∀ (n : ℕ) (M : GradedMod A),
      Module.Finite R M.carrier →
      HasProjectiveDimensionLE (ModuleCat.of R M.carrier) n →
      HasProjectiveDimensionLE (ModuleCat.of (completion A) (Complete A M)) n := by
  intro n
  induction n with
  | zero =>
    intro M hfin hpd
    have hprojCat : Projective (ModuleCat.of R M.carrier) :=
      projective_iff_hasProjectiveDimensionLT_one.mpr hpd
    have hprojMod : Module.Projective R M.carrier :=
      (IsProjective.iff_projective M.carrier).mpr hprojCat
    obtain ⟨m, d, p, hsurj, hdeg⟩ := gradedPresentation M
    have hprojFree : Module.Projective R (freeMod A m d).carrier :=
      Module.Projective.of_basis (Pi.basisFun R (Fin m))
    obtain ⟨s, hs⟩ := (Module.Projective.iff_split_of_projective p hsurj).mp hprojMod
    obtain ⟨s0, hs0deg, hs0sec⟩ := exists_graded_section p hdeg s hs
    have hcomp : (completeMap A p hdeg).comp (completeMap A s0 hs0deg) = LinearMap.id :=
      LinearMap.ext fun x => funext fun i => Subtype.ext (LinearMap.congr_fun hs0sec (x i).1)
    have hsurjB : Function.Surjective (completeMap A p hdeg) := fun y =>
      ⟨completeMap A s0 hs0deg y, LinearMap.congr_fun hcomp y⟩
    have hprojFreeB : Module.Projective (completion A) (Complete A (freeMod A m d)) := by
      have : Module.Projective (completion A) (Fin m → completion A) :=
        Module.Projective.of_basis (Pi.basisFun (completion A) (Fin m))
      exact Module.Projective.of_equiv' (completeFreeEquiv A m d)
    have hprojB : Module.Projective (completion A) (Complete A M) :=
      (Module.Projective.iff_split_of_projective (completeMap A p hdeg) hsurjB).mpr
        ⟨completeMap A s0 hs0deg, hcomp⟩
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (Complete A M)).mp hprojB)
  | succ k ih =>
    intro M hfin hpd
    obtain ⟨m, d, p, hsurj, hdeg⟩ := gradedPresentation M
    let K : Submodule R (freeMod A m d).carrier := LinearMap.ker p
    have hKhom : ∀ x ∈ K, ∀ i : ℕ, (freeMod A m d).proj i x ∈ K := by
      intro x hx i
      rw [LinearMap.mem_ker] at hx ⊢
      rw [← hom_comm_proj p hdeg i x, hx, map_zero]
    let Kmod : GradedMod A := subMod (freeMod A m d) K hKhom
    have hKfin : Module.Finite R Kmod.carrier := by
      have : IsNoetherian R (freeMod A m d).carrier := by
        change IsNoetherian R (Fin m → R)
        infer_instance
      have : IsNoetherian R K := isNoetherian_submodule' K
      exact Module.IsNoetherian.finite R K
    have hcompR : p.comp K.subtype = 0 := by
      ext x
      exact x.2
    let SR : ShortComplex (ModuleCat.{0} R) :=
      ModuleCat.shortComplexOfCompEqZero K.subtype p hcompR
    have hSR : SR.ShortExact := by
      refine ModuleCat.shortComplex_shortExact SR ?_ ?_ ?_
      · intro v
        constructor
        · intro hv
          exact ⟨⟨v, hv⟩, rfl⟩
        · rintro ⟨x, rfl⟩
          exact x.2
      · exact K.injective_subtype
      · exact hsurj
    have hprojF : Projective SR.X₂ := by
      have : Module.Projective R (freeMod A m d).carrier :=
        Module.Projective.of_basis (Pi.basisFun R (Fin m))
      exact (IsProjective.iff_projective (freeMod A m d).carrier).mp inferInstance
    have hpdK : HasProjectiveDimensionLE (ModuleCat.of R Kmod.carrier) k :=
      (hSR.hasProjectiveDimensionLT_X₃_iff k hprojF).mp hpd
    have hpdKB : HasProjectiveDimensionLE (ModuleCat.of (completion A) (Complete A Kmod)) k :=
      ih Kmod hKfin hpdK
    have hsubdeg : ∀ i x, x ∈ Kmod.piece i → K.subtype x ∈ (freeMod A m d).piece i :=
      fun _ _ hx => hx
    let iB : Complete A Kmod →ₗ[completion A] Complete A (freeMod A m d) :=
      completeMap A K.subtype hsubdeg
    let pB : Complete A (freeMod A m d) →ₗ[completion A] Complete A M :=
      completeMap A p hdeg
    have hcompB : pB.comp iB = 0 :=
      LinearMap.ext fun x => funext fun i => Subtype.ext (x i).1.2
    let SB : ShortComplex (ModuleCat.{0} (completion A)) :=
      ModuleCat.shortComplexOfCompEqZero iB pB hcompB
    have hSB : SB.ShortExact := by
      refine ModuleCat.shortComplex_shortExact SB ?_ ?_ ?_
      · intro x
        constructor
        · intro hx
          have hxker : ∀ i : ℕ, (x i).1 ∈ K := fun i =>
            congrArg (fun u : Complete A M => (u i).1) hx
          refine ⟨fun i => ⟨⟨(x i).1, hxker i⟩, (x i).2⟩, ?_⟩
          funext i
          apply Subtype.ext
          rfl
        · rintro ⟨y, rfl⟩
          exact LinearMap.congr_fun hcompB y
      · intro x y hxy
        funext i
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun u : Complete A (freeMod A m d) => (u i).1) hxy
      · intro y
        have hlift : ∀ i : ℕ, ∃ w : (freeMod A m d).piece i, p w.1 = (y i).1 := by
          intro i
          obtain ⟨v, hv⟩ := hsurj (y i).1
          refine ⟨⟨(freeMod A m d).proj i v, (freeMod A m d).proj_mem i v⟩, ?_⟩
          rw [← hom_comm_proj p hdeg i v, hv, M.proj_of_mem_same (y i).2]
        choose w hw using hlift
        refine ⟨w, ?_⟩
        funext i
        apply Subtype.ext
        exact hw i
    have hprojFB : Projective SB.X₂ := by
      have : Module.Projective (completion A) (Fin m → completion A) :=
        Module.Projective.of_basis (Pi.basisFun (completion A) (Fin m))
      have : Module.Projective (completion A) (Complete A (freeMod A m d)) :=
        Module.Projective.of_equiv' (completeFreeEquiv A m d)
      exact (IsProjective.iff_projective (Complete A (freeMod A m d))).mp inferInstance
    exact (hSB.hasProjectiveDimensionLT_X₃_iff k hprojFB).mpr hpdKB

/-! Part 6: Residue graded module and its completion -/

private def residueMod {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    GradedMod A where
  carrier := A 0 ⧸ Ring.jacobson (A 0)
  addCommGroup := inferInstance
  module := Module.compHom (A 0 ⧸ Ring.jacobson (A 0))
    ((Ideal.Quotient.mk (Ring.jacobson (A 0))).comp (GradedRing.projZeroRingHom' A))
  piece i := match i with
    | 0 => ⊤
    | _ + 1 => ⊥
  smul_mem := fun {i j r x} hr hx => by
    cases j with
    | zero =>
      cases i with
      | zero => trivial
      | succ i =>
        change (Ideal.Quotient.mk (Ring.jacobson (A 0)) (GradedRing.projZeroRingHom' A r)) * x = 0
        have hz : GradedRing.projZeroRingHom' A r = 0 := by
          apply Subtype.ext
          change (DirectSum.decompose A r 0 : R) = 0
          exact DirectSum.decompose_of_mem_ne A hr (Nat.zero_ne_add_one i).symm
        rw [hz, map_zero, zero_mul]
    | succ j =>
      have hx0 : x = 0 := hx
      change (Ideal.Quotient.mk (Ring.jacobson (A 0)) (GradedRing.projZeroRingHom' A r)) * x = 0
      rw [hx0, mul_zero]
  proj i := match i with
    | 0 => AddMonoidHom.id _
    | _ + 1 => 0
  proj_mem := fun i x => by
    cases i with
    | zero => trivial
    | succ i => rfl
  proj_of_mem_same := fun {i x} hx => by
    cases i with
    | zero => rfl
    | succ i =>
      have hx0 : x = 0 := hx
      rw [hx0]
      rfl
  proj_of_mem_ne := fun {i j x} hx hji => by
    cases j with
    | zero =>
      cases i with
      | zero => exact (hji rfl).elim
      | succ i => exact hx
    | succ j => rfl
  sum_proj := fun x => ⟨{0}, fun i hi => by
    cases i with
    | zero => exact (hi (Finset.mem_singleton_self 0)).elim
    | succ i => rfl, by simp⟩

private lemma finite_residueMod {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    Module.Finite R (residueMod A).carrier := by
  let oneR : (residueMod A).carrier := (1 : A 0 ⧸ Ring.jacobson (A 0))
  refine ⟨⟨{oneR}, ?_⟩⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hsmul : (a : R) • oneR = Ideal.Quotient.mk (Ring.jacobson (A 0)) a := by
    change Ideal.Quotient.mk (Ring.jacobson (A 0)) (GradedRing.projZeroRingHom' A (a : R)) * 1 = _
    rw [mul_one]
    congr 1
    apply Subtype.ext
    exact DirectSum.decompose_of_mem_same A a.2
  rw [← hsmul]
  exact Submodule.smul_mem _ (a : R)
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_singleton_self oneR)))

private def completeResidueEquiv {R : Type} [Ring R] (A : ℕ → AddSubgroup R) [GradedRing A] :
    Complete A (residueMod A) ≃ₗ[completion A] (completion A ⧸ Ring.jacobson (completion A)) :=
  { toFun := fun x => (completionResidueEquiv A).symm (x 0).1
    invFun := fun q i => match i with
      | 0 => ⟨completionResidueEquiv A q, trivial⟩
      | _ + 1 => ⟨0, rfl⟩
    left_inv := fun x => by
      funext i
      apply Subtype.ext
      cases i with
      | zero => exact (completionResidueEquiv A).apply_symm_apply (x 0).1
      | succ i => exact ((x (i + 1)).2 : (x (i + 1)).1 = 0).symm
    right_inv := fun q => (completionResidueEquiv A).symm_apply_apply q
    map_add' := fun x y => map_add (completionResidueEquiv A).symm (x 0).1 (y 0).1
    map_smul' := fun b x => by
      apply (completionResidueEquiv A).injective
      let y0 : A 0 ⧸ Ring.jacobson (A 0) := (x 0).1
      let z0 : A 0 ⧸ Ring.jacobson (A 0) := ((b • x) 0).1
      refine ((completionResidueEquiv A).apply_symm_apply z0).trans ?_
      have hlhs : z0 = completionResidue A b * y0 := by
        change (∑ p ∈ Finset.HasAntidiagonal.antidiagonal 0,
            coeff p.1 (b : PowerSeries R) • (x p.2 : (residueMod A).carrier)) = _
        rw [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton]
        change Ideal.Quotient.mk (Ring.jacobson (A 0))
            (GradedRing.projZeroRingHom' A (coeff 0 (b : PowerSeries R))) * y0 =
          Ideal.Quotient.mk (Ring.jacobson (A 0)) (constant A b) * y0
        congr 2
        apply Subtype.ext
        change (DirectSum.decompose A (coeff 0 (b : PowerSeries R)) 0 : R) =
          constantCoeff (b : PowerSeries R)
        rw [DirectSum.decompose_of_mem_same A (b.2 0), coeff_zero_eq_constantCoeff_apply]
      have hrhs : completionResidueEquiv A
          ((RingHom.id (completion A)) b • (completionResidueEquiv A).symm y0) =
          completionResidue A b * y0 := by
        change completionResidueEquiv A
            (Ideal.Quotient.mk (Ring.jacobson (completion A)) b *
              (completionResidueEquiv A).symm y0) = _
        rw [map_mul, completionResidueEquiv_mk, (completionResidueEquiv A).apply_symm_apply]
      exact hlhs.trans hrhs.symm }

end

end OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro R _ _ A _ n B hB _ hpd
  have hBeq : B = OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1.completion A :=
    Subring.ext hB
  subst hBeq
  open OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1 in
  have hpd' : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of R (residueMod A).carrier) n :=
    (projDim_le_iff R (ModuleCat.of R (residueMod A).carrier) n).mp hpd
  open OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1 in
  have : CategoryTheory.HasProjectiveDimensionLE
      (ModuleCat.of (completion A) (Complete A (residueMod A))) n :=
    complete_hasProjectiveDimensionLE A n (residueMod A) (finite_residueMod A) hpd'
  open OMA.P_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1 in
  exact (projDim_le_iff (completion A)
      (ModuleCat.of (completion A) (completion A ⧸ Ring.jacobson (completion A))) n).mpr
    (CategoryTheory.hasProjectiveDimensionLT_of_iso (completeResidueEquiv A).toModuleIso (n + 1))
