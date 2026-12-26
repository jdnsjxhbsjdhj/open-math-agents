import OMAReductions.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomologyZero
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Tactic.NormNum

-- Credit: @bigdegenenergy

open CategoryTheory Limits AlgebraicTopology Simplicial Opposite
open HomologicalComplex

namespace OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

noncomputable section

private def K3 : SSet.{0} where
  obj n :=
    { c : (⦋3⦌ ⟶ n.unop) → ℤ //
      (∀ v, ¬ Function.Injective v.toOrderHom → c v = 0) ∧
      (∀ w : ⦋4⦌ ⟶ n.unop,
        ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (SimplexCategory.δ (n := 3) i ≫ w) = 0) }
  map f := TypeCat.ofHom fun c =>
    ⟨fun v => c.1 (v ≫ f.unop),
      fun v hv => c.2.1 (v ≫ f.unop) (fun h => hv (fun a b hab => h (by
        change f.unop.toOrderHom (v.toOrderHom a) = f.unop.toOrderHom (v.toOrderHom b)
        rw [hab]))),
      fun w => by
        have h := c.2.2 (w ≫ f.unop)
        simpa [Category.assoc] using h⟩

private abbrev δ := SimplexCategory.δ (n := 3)

private lemma noninj_of_small {n : ℕ} (hn : n < 3) (f : ⦋3⦌ ⟶ ⦋n⦌) :
    ¬ Function.Injective f.toOrderHom := by
  intro hf
  have hc := Fintype.card_le_of_injective f.toOrderHom hf
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc
  omega

private def zeroSimplex (n : ℕ) : K3 _⦋n⦌ :=
  ⟨fun _ => 0, fun _ _ => rfl, by simp⟩

private lemma subsingleton_small {n : ℕ} (hn : n < 3) : Subsingleton (K3 _⦋n⦌) := by
  refine ⟨fun a b => Subtype.ext (funext fun v => ?_)⟩
  rw [a.2.1 v (noninj_of_small hn v), b.2.1 v (noninj_of_small hn v)]

private lemma endo_id_of_inj {n : SimplexCategory} (w : n ⟶ n)
    (hw : Function.Injective w.toOrderHom) : w = 𝟙 _ := by
  letI : Mono w := SimplexCategory.mono_iff_injective.mpr hw
  exact SimplexCategory.eq_id_of_mono w

private lemma other_face_noninj (j : Fin 4) (i : Fin 5)
    (hi : i ≠ j.castSucc) (hi' : i ≠ j.succ) :
    ¬ Function.Injective (δ i ≫ SimplexCategory.σ j).toOrderHom := by
  have hleft : j.castSucc ∈ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    exact Ne.symm hi
  have hright : j.succ ∈ Set.range i.succAbove := by
    rw [Fin.range_succAbove]
    exact Ne.symm hi'
  obtain ⟨a, ha⟩ := hleft
  obtain ⟨b, hb⟩ := hright
  intro hinj
  have h : a = b := hinj (by
    change j.predAbove (i.succAbove a) = j.predAbove (i.succAbove b)
    simp [ha, hb])
  rw [h, hb] at ha
  exact Fin.castSucc_lt_succ.ne ha.symm

private lemma cancel_degenerate_four {n : SimplexCategory}
    (c : (⦋3⦌ ⟶ n) → ℤ)
    (hdeg : ∀ v, ¬ Function.Injective v.toOrderHom → c v = 0)
    (w : ⦋4⦌ ⟶ n) (hw : ¬ Function.Injective w.toOrderHom) :
    ∑ i : Fin 5, (-1 : ℤ) ^ i.val * c (δ i ≫ w) = 0 := by
  obtain ⟨j, w', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective w hw
  have hj : j.castSucc ≠ j.succ := ne_of_lt (Fin.castSucc_lt_succ)
  have hs : ({j.castSucc, j.succ} : Finset (Fin 5)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hs]
  · simp [hj, pow_succ, SimplexCategory.δ_comp_σ_self_assoc, SimplexCategory.δ_comp_σ_succ_assoc]
  · intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [hdeg _ ?_, mul_zero]
    intro h
    exact other_face_noninj j i hi.1 hi.2 (by
      intro a b hab
      apply h
      change w'.toOrderHom ((δ i ≫ SimplexCategory.σ j).toOrderHom a) =
        w'.toOrderHom ((δ i ≫ SimplexCategory.σ j).toOrderHom b)
      rw [hab])

private def three (m : ℤ) : K3 _⦋3⦌ := by
  classical
  let c : (⦋3⦌ ⟶ ⦋3⦌) → ℤ := fun v => if v = 𝟙 _ then m else 0
  have hd (v : ⦋3⦌ ⟶ ⦋3⦌) (hv : ¬ Function.Injective v.toOrderHom) : c v = 0 := by
    have h : v ≠ 𝟙 _ := fun he => hv (he ▸ Function.injective_id)
    simp [c, h]
  refine ⟨c, hd, fun w => cancel_degenerate_four c hd w ?_⟩
  intro h
  have hc := Fintype.card_le_of_injective w.toOrderHom h
  simp only [Fintype.card_fin, SimplexCategory.len_mk] at hc
  omega

private def value3 (x : K3 _⦋3⦌) : ℤ := x.1 (𝟙 _)

@[simp] private lemma value3_three (m : ℤ) : value3 (three m) = m := by
  classical
  simp [value3, three]

private lemma three_value3 (x : K3 _⦋3⦌) : three (value3 x) = x := by
  classical
  apply Subtype.ext
  funext v
  change (if v = 𝟙 _ then value3 x else 0) = x.1 v
  split_ifs with hv
  · subst v
    rfl
  · exact (x.2.1 v (fun h => hv (endo_id_of_inj v h))).symm

private def four (t : Fin 5 → ℤ) (ht : ∑ i : Fin 5, (-1 : ℤ) ^ i.val * t i = 0) :
    K3 _⦋4⦌ := by
  classical
  let c : (⦋3⦌ ⟶ ⦋4⦌) → ℤ := fun v => ∑ i : Fin 5, if δ i = v then t i else 0
  have hc (i : Fin 5) : c (δ i) = t i := by
    simp [c, SimplexCategory.δ_injective.eq_iff, eq_comm (b := i)]
  have hd (v : ⦋3⦌ ⟶ ⦋4⦌) (hv : ¬ Function.Injective v.toOrderHom) : c v = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hn : δ i ≠ v := by
      intro h
      subst v
      exact hv (Fin.strictMono_succAbove i).injective
    simp [hn]
  refine ⟨c, hd, fun w => ?_⟩
  by_cases hw : Function.Injective w.toOrderHom
  · simpa only [endo_id_of_inj w hw, Category.comp_id, hc] using ht
  · exact cancel_degenerate_four c hd w hw

private lemma value3_face_four (t : Fin 5 → ℤ) (ht) (i : Fin 5) :
    value3 (K3.δ i (four t ht)) = t i := by
  classical
  change (∑ j : Fin 5, if δ j = (𝟙 ⦋3⦌) ≫ δ i then t j else 0) = t i
  simp [SimplexCategory.δ_injective.eq_iff, eq_comm (b := i)]

private abbrev Z := AddCommGrpCat.of ℤ
private abbrev C3 := K3.chainComplex Z

private def scale {G : AddCommGrpCat} (g : G) : Z ⟶ G :=
  AddCommGrpCat.ofHom
    { toFun := fun m => m • g
      map_zero' := zero_zsmul _
      map_add' := fun a b => add_zsmul g a b }

@[simp] private lemma scale_one {G : AddCommGrpCat} (g : G) : (scale g).hom 1 = g :=
  one_zsmul _

private def atOne (G : AddCommGrpCat) : (Z ⟶ G) →+ G :=
  { toFun := fun f => f.hom (1 : ℤ)
    map_zero' := rfl
    map_add' := fun _ _ => rfl }

@[simp] private lemma atOne_apply {G : AddCommGrpCat} (f : Z ⟶ G) :
    atOne G f = f.hom 1 := rfl

private def evaluate : C3.X 3 ⟶ Z :=
  Sigma.desc fun x : K3 _⦋3⦌ => scale (G := Z) (value3 x)

private lemma ι_evaluate (x : K3 _⦋3⦌) :
    K3.ιChainComplex x ≫ evaluate = scale (G := Z) (value3 x) :=
  Sigma.ι_desc _ _

private lemma d32 : C3.d 3 2 = 0 := by
  letI := subsingleton_small (n := 2) (by decide)
  apply SSet.chainComplex_hom_ext
  intro x
  rw [comp_zero, SSet.ιChainComplex_d]
  have he (i : Fin 4) : K3.δ i x = zeroSimplex 2 := Subsingleton.elim _ _
  simp only [he]
  norm_num [Fin.sum_univ_succ]

private lemma d_evaluate : C3.d 4 3 ≫ evaluate = 0 := by
  apply SSet.chainComplex_hom_ext
  intro x
  rw [comp_zero, ← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_evaluate]
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext_int
  have ha : atOne Z (∑ i : Fin 5, (-1 : ℤ) ^ i.val •
      scale (G := Z) (value3 (K3.δ i x))) = atOne Z 0 := by
    simp only [map_sum, map_zsmul, map_zero]
    have he (i : Fin 5) :
        atOne Z (scale (G := Z) (value3 (K3.δ i x))) = x.1 (δ i) := by
      rw [atOne_apply, scale_one]
      change x.1 ((𝟙 ⦋3⦌) ≫ δ i) = _
      rw [Category.id_comp]
    simp only [he]
    have hx := x.2.2 (𝟙 ⦋4⦌)
    simp only [Category.comp_id] at hx
    calc
      _ = ∑ i : Fin 5, (-1 : ℤ) ^ i.val * x.1 (δ i) := by
        apply Finset.sum_congr rfl
        intro i _
        change ((-1 : ℤ) ^ i.val) • x.1 (δ i) = _
        exact zsmul_eq_mul _ _
      _ = 0 := hx
  exact ha

private def universal {G : AddCommGrpCat} (r : C3.X 3 ⟶ G) (hr : C3.d 4 3 ≫ r = 0) :
    ℤ →+ G := by
  let f : ℤ → G := fun m => (K3.ιChainComplex (three m) ≫ r).hom 1
  have hh (x : K3 _⦋4⦌) : ∑ i : Fin 5, (-1 : ℤ) ^ i.val • f (value3 (K3.δ i x)) = 0 := by
    have h : (K3.ιChainComplex x ≫ C3.d 4 3) ≫ r = 0 := by rw [Category.assoc, hr, comp_zero]
    rw [SSet.ιChainComplex_d, Preadditive.sum_comp] at h
    simp only [Preadditive.zsmul_comp] at h
    have hm := congrArg (atOne G) h
    simp only [map_sum, map_zsmul, map_zero] at hm
    simpa only [atOne_apply, f, three_value3] using hm
  refine
    { toFun := f
      map_zero' := ?_
      map_add' := ?_ }
  · have h := hh (zeroSimplex 4)
    have he (i : Fin 5) : value3 (K3.δ i (zeroSimplex 4)) = 0 := rfl
    simp only [he, Fin.sum_univ_succ] at h
    norm_num at h
    convert h using 1
  · intro a b
    let t : Fin 5 → ℤ := ![a, a+b, b, 0, 0]
    have ht : ∑ i : Fin 5, (-1 : ℤ) ^ i.val * t i = 0 := by
      simp [Fin.sum_univ_succ, t]
    have h := hh (four t ht)
    simp only [value3_face_four] at h
    calc
      f (a+b) = f a + f b - (∑ i : Fin 5, (-1 : ℤ) ^ i.val • f (t i)) := by
        norm_num [Fin.sum_univ_succ, t]
      _ = f a + f b := by rw [h, sub_zero]

private def k3H3 : SSet.homology (C := AddCommGrpCat.{0}) K3 Z 3 ≃+ ℤ := by
  let S := C3.sc' 4 3 2
  have hg : S.g = 0 := d32
  let Q : CokernelCofork (C3.d 4 3) := CokernelCofork.ofπ evaluate d_evaluate
  have condition (s : CokernelCofork (C3.d 4 3)) : C3.d 4 3 ≫ s.π = 0 := by
    exact s.condition
  have hQ : IsColimit Q := by
    refine Cofork.IsColimit.mk Q (fun s => AddCommGrpCat.ofHom
      (universal s.π (condition s))) ?_ ?_
    · intro s
      apply SSet.chainComplex_hom_ext
      intro x
      change K3.ιChainComplex x ≫ evaluate ≫ _ = _
      rw [← Category.assoc]
      rw [ι_evaluate]
      apply AddCommGrpCat.int_hom_ext
      change (universal s.π (condition s)).toFun ((scale (G := Z) (value3 x)).hom 1) = _
      rw [scale_one]
      change (K3.ιChainComplex (three (value3 x)) ≫ s.π).hom 1 = _
      rw [three_value3]
    · intro s m hm
      apply AddCommGrpCat.int_hom_ext
      have he := congrArg (fun g => K3.ιChainComplex (three 1) ≫ g) hm
      change K3.ιChainComplex (three 1) ≫ evaluate ≫ m = _ at he
      rw [← Category.assoc] at he
      rw [ι_evaluate, value3_three] at he
      have he' := ConcreteCategory.congr_hom he (1 : ℤ)
      change m.hom ((scale (G := Z) 1).hom 1) =
        (K3.ιChainComplex (three 1) ≫ s.π).hom 1 at he'
      change m.hom (1 : ℤ) = (K3.ιChainComplex (three 1) ≫ s.π).hom 1
      rw [scale_one] at he'
      exact he'
  let iso := (ShortComplex.HomologyData.ofIsColimitCokernelCofork S hg Q hQ).left.homologyIso
  exact ((C3.homologyIsoSc' 4 3 2 (by simp) (by simp)) ≪≫ iso).addCommGroupIsoToAddEquiv

private lemma k3_low_subsingleton {n : ℕ} (hn : n = 1 ∨ n = 2) :
    Subsingleton (SSet.homology (C := AddCommGrpCat.{0}) K3 Z n) := by
  obtain _ | n := n
  · omega
  letI := subsingleton_small (n := n + 1) (by omega)
  have hd (x : K3 _⦋n + 1⦌) : x ∈ K3.degenerate (n + 1) := by
    have hx : K3.σ (n := n) 0 (zeroSimplex n) = x := Subsingleton.elim _ _
    rw [← hx]
    exact K3.σ_mem_degenerate _ _
  have hz : IsZero ((K3.normalizedChainComplex Z).X (n + 1)) := by
    rw [IsZero.iff_id_eq_zero]
    apply SSet.normalizedChainComplex_hom_ext
    intro x hx
    exact (hx (hd x)).elim
  have hExact : (K3.normalizedChainComplex Z).ExactAt (n + 1) := ExactAt.of_isZero hz
  rw [← exactAt_iff_of_quasiIsoAt (K3.toNormalizedChainComplex Z)] at hExact
  exact AddCommGrpCat.isZero_iff_subsingleton.mp hExact.isZero_homology

private def k3H0 : SSet.homology (C := AddCommGrpCat.{0}) K3 Z 0 ≃+ ℤ := by
  letI := subsingleton_small (n := 0) (by decide)
  letI : Unique (SSet.π₀ K3) :=
    { default := SSet.π₀.mk (zeroSimplex 0)
      uniq := fun x => by
        obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective x
        exact congrArg SSet.π₀.mk (Subsingleton.elim x _) }
  letI : K3.IsConnected := (SSet.isConnected_iff_nonempty_unique K3).mpr ⟨inferInstance⟩
  exact (asIso (K3.homology₀ε Z)).addCommGroupIsoToAddEquiv

-- Credit: @bigdegenenergy


private def barStep (l : List ℕ) : List ℕ →₀ ℤ :=
  ∑ i : Fin (l.length - 1),
    ((-1 : ℤ) ^ i.val * (Nat.choose (l[i.val]! + l[i.val + 1]!) l[i.val]! : ℤ)) •
      Finsupp.single (l.take i.val ++ (l[i.val]! + l[i.val + 1]!) :: l.drop (i.val + 2)) 1

private def barDiff : (List ℕ →₀ ℤ) →ₗ[ℤ] (List ℕ →₀ ℤ) :=
  Finsupp.linearCombination ℤ barStep

private def words (k : ℕ) : Set (List ℕ) :=
  { l | (∀ a ∈ l, 0 < a) ∧ l.length + 2 * l.sum = k }

private def deg (k : ℕ) : Submodule ℤ (List ℕ →₀ ℤ) := Finsupp.supported ℤ ℤ (words k)

private def cycles (k : ℕ) : Submodule ℤ (List ℕ →₀ ℤ) := LinearMap.ker barDiff ⊓ deg k

private def boundaries (k : ℕ) : Submodule ℤ ↥(cycles k) :=
  ((deg (k + 1)).map barDiff).comap (cycles k).subtype

private abbrev BarH (k : ℕ) := ↥(cycles k) ⧸ boundaries k

private lemma word_short {k : ℕ} (hk : k ≤ 4) {l : List ℕ} (hl : l ∈ words k) :
    l.length ≤ 1 := by
  obtain ⟨hp, hd⟩ := hl
  cases l with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b tail =>
      have ha := hp a (by simp)
      have hb := hp b (by simp)
      simp only [List.length_cons, List.sum_cons] at hd
      omega

private lemma barDiff_eq_zero_of_mem_deg {k : ℕ} (hk : k ≤ 4) {x : List ℕ →₀ ℤ}
    (hx : x ∈ deg k) : barDiff x = 0 := by
  classical
  rw [barDiff, Finsupp.linearCombination_apply]
  apply Finset.sum_eq_zero
  intro l hl
  have hword := (Finsupp.mem_supported ℤ x).mp hx hl
  have hlen : l.length - 1 = 0 := by have := word_short hk hword; omega
  letI : IsEmpty (Fin (l.length - 1)) := by rw [hlen]; infer_instance
  change x l • barStep l = 0
  simp [barStep]

private lemma cycles_eq_deg {k : ℕ} (hk : k ≤ 4) : cycles k = deg k := by
  apply inf_eq_right.mpr
  intro x hx
  exact LinearMap.mem_ker.mpr (barDiff_eq_zero_of_mem_deg hk hx)

private lemma low_boundaries {k : ℕ} (hk : k ≤ 3) : boundaries k = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨y, hy, he⟩ := hx
  have h := barDiff_eq_zero_of_mem_deg (by omega : k + 1 ≤ 4) hy
  exact (Submodule.mem_bot ℤ).mpr (Subtype.ext (he.symm.trans h))

private lemma low_words {k : ℕ} (hk : k ≤ 3) {l : List ℕ} (hl : l ∈ words k) :
    (k = 0 ∧ l = []) ∨ (k = 3 ∧ l = [1]) := by
  have hs := word_short (by omega) hl
  obtain ⟨hp, hd⟩ := hl
  cases l with
  | nil => exact Or.inl ⟨by simpa using hd.symm, rfl⟩
  | cons a tail =>
    have ha := hp a (by simp)
    cases tail with
    | nil =>
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil] at hd
      exact Or.inr ⟨by omega, congrArg (fun j => [j]) (show a = 1 by omega)⟩
    | cons b tail => simp at hs

private def barLowIso {k : ℕ} (hk : k = 0 ∨ k = 3) : BarH k ≃+ ℤ := by
  have hk' : k ≤ 3 := by omega
  let t : List ℕ := if k = 0 then [] else [1]
  have ht : words k = {t} := by
    ext l
    constructor
    · intro hl
      rcases low_words hk' hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [t]
    · intro hl
      have he : l = t := hl
      subst l
      rcases hk with rfl | rfl <;> simp [t, words]
  let hEq : cycles k = Finsupp.supported ℤ ℤ ({t} : Set (List ℕ)) := by
    rw [cycles_eq_deg (by omega), deg, ht]
  letI : Subsingleton ({t} : Set (List ℕ)) :=
    ⟨fun a b => Subtype.ext ((show a.val = t from a.property).trans
      (show b.val = t from b.property).symm)⟩
  exact ((boundaries k).quotEquivOfEqBot (low_boundaries hk') ≪≫ₗ
    LinearEquiv.ofEq _ _ hEq ≪≫ₗ
    Finsupp.supportedEquivFinsupp _ ≪≫ₗ
    Finsupp.uniqueLinearEquiv ℤ ℤ ⟨t, rfl⟩).toAddEquiv

private lemma barLowSubsingleton {k : ℕ} (hk : k = 1 ∨ k = 2) : Subsingleton (BarH k) := by
  have hZ : Subsingleton (cycles k) := by
    refine ⟨fun a b => Subtype.ext (Finsupp.ext fun l => ?_)⟩
    have h (x : cycles k) : x.val l = 0 := by
      by_contra hn
      have hword := (Finsupp.mem_supported ℤ x.val).mp x.property.2 (Finsupp.mem_support_iff.mpr hn)
      have := low_words (by omega : k ≤ 3) hword
      omega
    rw [h a, h b]
  exact ((boundaries k).quotEquivOfEqBot (low_boundaries (by omega))).injective.subsingleton

private lemma lowComparison (k : ℕ) (hk : k ≤ 3) :
    Nonempty (SSet.homology (C := AddCommGrpCat.{0}) K3 Z k ≃+ BarH k) := by
  by_cases he : k = 0 ∨ k = 3
  · rcases he with rfl | rfl
    · exact ⟨k3H0.trans (barLowIso (Or.inl rfl)).symm⟩
    · exact ⟨k3H3.trans (barLowIso (Or.inr rfl)).symm⟩
  · have hn : k = 1 ∨ k = 2 := by omega
    haveI := k3_low_subsingleton hn
    haveI := barLowSubsingleton hn
    exact ⟨AddEquiv.ofBijective (0 : (SSet.homology (C := AddCommGrpCat.{0}) K3 Z k) →+ BarH k)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩⟩

end

end OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mo_106971_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1.lowComparison
