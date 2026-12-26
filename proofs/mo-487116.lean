import OMAStatements.S_mo_487116
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Order.IntermediateValue

open scoped BigOperators Matrix.Norms.Frobenius Pointwise
open OMA.S_mo_487116 Set Filter Topology

namespace Mo487116

/-! ### Section 1: Singular `𝔽₂`-Homology, Excision, Mayer–Vietoris, and Local Obstruction -/

/-- Standard topological `q`-simplex in `ℝ^{q + 1}`. -/
abbrev StdSimp (q : ℕ) : Type :=
  {x : Fin (q + 1) → ℝ // (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

instance instCompactStdSimp (q : ℕ) : CompactSpace (StdSimp q) := by
  refine isCompact_iff_compactSpace.mp ?_
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have h1 : IsClosed {x : Fin (q + 1) → ℝ | ∀ i, 0 ≤ x i} := by
      have heq : {x : Fin (q + 1) → ℝ | ∀ i, 0 ≤ x i} = ⋂ i, {x | 0 ≤ x i} := by ext x; simp
      rw [heq]; exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    exact h1.inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  · refine isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 i), ← hx.2]
    exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ i)

lemma stdSimp_le_one {q : ℕ} (x : StdSimp q) (i : Fin (q + 1)) : x.1 i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => x.2.1 j) (Finset.mem_univ i)).trans x.2.2.le

def stdVertex (q : ℕ) (i : Fin (q + 1)) : StdSimp q :=
  ⟨Pi.single i 1, fun j => by
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h], by simp⟩

/-- Affine singular `q`-simplex in `ℝ^{m + 1}` with vertices `v : Fin (q + 1) → Fin (m + 1) → ℝ`,
taking values in `StdSimp m` whenever every vertex lies in `StdSimp m`. -/
def affMap {q m : ℕ} (v : Fin (q + 1) → StdSimp m) : C(StdSimp q, StdSimp m) where
  toFun x := ⟨fun j => ∑ i, x.1 i * (v i).1 j,
    fun j => Finset.sum_nonneg fun i _ => mul_nonneg (x.2.1 i) ((v i).2.1 j),
    by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, (v _).2.2, mul_one]
      exact x.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun j => continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const) _

lemma affMap_comp {p q m : ℕ} (v : Fin (q + 1) → StdSimp m) (w : Fin (p + 1) → StdSimp q) :
    (affMap v).comp (affMap w) = affMap (fun k => affMap v (w k)) := by
  ext x : 1; apply Subtype.ext; funext j
  simp only [ContinuousMap.comp_apply, affMap, ContinuousMap.coe_mk, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma affMap_id (q : ℕ) : affMap (stdVertex q) = ContinuousMap.id (StdSimp q) := by
  ext x : 1; apply Subtype.ext; funext j
  simp [affMap, stdVertex, Pi.single_apply]

/-- The `i`-th face map `StdSimp q → StdSimp (q + 1)`. -/
def faceMap {q : ℕ} (i : Fin (q + 2)) : C(StdSimp q, StdSimp (q + 1)) :=
  affMap (fun k : Fin (q + 1) => stdVertex (q + 1) (i.succAbove k))

lemma faceMap_comp_aff {q m : ℕ} (v : Fin (q + 2) → StdSimp m) (i : Fin (q + 2)) :
    (affMap v).comp (faceMap i) = affMap (v ∘ i.succAbove) := by
  rw [faceMap, affMap_comp]
  congr 1; funext k; apply Subtype.ext; funext j
  simp [affMap, stdVertex, Pi.single_apply]

lemma faceMap_comp_faceMap {q : ℕ} (i : Fin (q + 2)) (j : Fin (q + 3))
    (hij : i.castSucc < j) :
    (faceMap j).comp (faceMap i) =
      (faceMap i.castSucc).comp (faceMap (j.pred (Fin.ne_zero_of_lt hij))) := by
  have hsu : ∀ k : Fin (q + 1),
      j.succAbove (i.succAbove k) =
        i.castSucc.succAbove ((j.pred (Fin.ne_zero_of_lt hij)).succAbove k) := by
    intro k
    have hlt : i.1 < j.1 := hij
    apply Fin.ext
    by_cases h1 : k.1 < i.1
    · have ha : i.succAbove k = k.castSucc := Fin.succAbove_of_castSucc_lt i k h1
      have hb : j.succAbove k.castSucc = k.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt j k.castSucc (by change k.1 < j.1; omega)
      have hc : (j.pred (Fin.ne_zero_of_lt hij)).succAbove k = k.castSucc :=
        Fin.succAbove_of_castSucc_lt _ k (by change k.1 < j.1 - 1; omega)
      have hd : i.castSucc.succAbove k.castSucc = k.castSucc.castSucc :=
        Fin.succAbove_of_castSucc_lt i.castSucc k.castSucc h1
      rw [ha, hb, hc, hd]
    · have ha : i.succAbove k = k.succ :=
        Fin.succAbove_of_le_castSucc i k (Nat.not_lt.mp h1)
      by_cases h2 : k.1 + 1 < j.1
      · have hb : j.succAbove k.succ = k.succ.castSucc :=
          Fin.succAbove_of_castSucc_lt j k.succ h2
        have hc : (j.pred (Fin.ne_zero_of_lt hij)).succAbove k = k.castSucc :=
          Fin.succAbove_of_castSucc_lt _ k (by change k.1 < j.1 - 1; omega)
        have hd : i.castSucc.succAbove k.castSucc = k.castSucc.succ :=
          Fin.succAbove_of_le_castSucc i.castSucc k.castSucc (Nat.not_lt.mp h1)
        rw [ha, hb, hc, hd]; rfl
      · have hb : j.succAbove k.succ = k.succ.succ :=
          Fin.succAbove_of_le_castSucc j k.succ (by change j.1 ≤ k.1 + 1; omega)
        have hc : (j.pred (Fin.ne_zero_of_lt hij)).succAbove k = k.succ :=
          Fin.succAbove_of_le_castSucc _ k (by change j.1 - 1 ≤ k.1; omega)
        have hd : i.castSucc.succAbove k.succ = k.succ.succ :=
          Fin.succAbove_of_le_castSucc i.castSucc k.succ (by change i.1 ≤ k.1 + 1; omega)
        rw [ha, hb, hc, hd]
  rw [faceMap, faceMap_comp_aff, faceMap, faceMap_comp_aff]
  congr 1; funext k; exact congr_arg (stdVertex (q + 2)) (hsu k)

/-- Singular `q`-chains of `X` over `𝔽₂ = ZMod 2`. -/
abbrev SC (q : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  C(StdSimp q, X) →₀ ZMod 2

lemma zmod2_add_self {M : Type} [AddCommMonoid M] [Module (ZMod 2) M] (x : M) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]

lemma zmod2_eq_of_add_eq_zero {M : Type} [AddCommMonoid M] [Module (ZMod 2) M] {x y : M}
    (h : x + y = 0) : x = y := by
  have h2 := congr_arg (x + ·) h
  rw [← add_assoc, zmod2_add_self, zero_add, add_zero] at h2
  exact h2.symm

lemma zmod2_sub_eq_add {M : Type} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg]; congr 1
  exact zmod2_eq_of_add_eq_zero (neg_add_cancel y)

lemma sum_zmod2_of_invol {ι M : Type} [Fintype ι] [AddCommMonoid M] [Module (ZMod 2) M]
    (f : ι → M) (τ : ι → ι) (hinv : ∀ a, τ (τ a) = a) (hne : ∀ a, τ a ≠ a)
    (hfeq : ∀ a, f (τ a) = f a) : ∑ a : ι, f a = 0 := by
  classical
  have haux : ∀ s : Finset ι, (∀ a ∈ s, τ a ∈ s) → ∑ a ∈ s, f a = 0 := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hcl
      by_cases hemp : s = ∅
      · subst hemp; simp
      · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        have hta : τ a ∈ s := hcl a ha
        have hta' : τ a ∈ s.erase a := Finset.mem_erase.mpr ⟨hne a, hta⟩
        let s' := (s.erase a).erase (τ a)
        have hcard : s' ⊂ s := Finset.ssubset_iff_subset_ne.mpr
          ⟨fun x hx => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx),
           fun he => (Finset.notMem_erase a s) (Finset.mem_of_mem_erase (he ▸ ha))⟩
        have hcl' : ∀ x ∈ s', τ x ∈ s' := fun x hx => by
          have hx1 : x ≠ τ a := (Finset.mem_erase.mp hx).1
          have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hxs : x ∈ s := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)
          refine Finset.mem_erase.mpr ⟨fun h => hx2 (by rw [← hinv x, h, hinv]),
            Finset.mem_erase.mpr ⟨fun h => hx1 (by rw [← hinv x, h]), hcl x hxs⟩⟩
        rw [← Finset.add_sum_erase s f ha, ← Finset.add_sum_erase (s.erase a) f hta',
          ih s' hcard hcl', add_zero, hfeq a, zmod2_add_self]
  exact haux Finset.univ fun _ _ => Finset.mem_univ _

lemma sc_eq_on_single {α M : Type} [AddCommMonoid M] [Module (ZMod 2) M]
    (L₁ L₂ : (α →₀ ZMod 2) →ₗ[ZMod 2] M)
    (h : ∀ σ : α, L₁ (Finsupp.single σ 1) = L₂ (Finsupp.single σ 1)) (c : α →₀ ZMod 2) :
    L₁ c = L₂ c :=
  LinearMap.congr_fun (Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (h σ)) c

/-- Singular boundary `∂ : SC (q + 1) X → SC q X` over `𝔽₂`. -/
noncomputable def sbdy (q : ℕ) (X : Type) [TopologicalSpace X] :
    SC (q + 1) X →ₗ[ZMod 2] SC q X :=
  Finsupp.linearCombination (ZMod 2) fun σ =>
    ∑ i : Fin (q + 2), Finsupp.single (σ.comp (faceMap i)) (1 : ZMod 2)

lemma sbdy_single {q : ℕ} {X : Type} [TopologicalSpace X] (σ : C(StdSimp (q + 1), X)) :
    sbdy q X (Finsupp.single σ 1) =
      ∑ i : Fin (q + 2), Finsupp.single (σ.comp (faceMap i)) 1 := by
  simp [sbdy]

lemma sbdy_comp_sbdy (q : ℕ) (X : Type) [TopologicalSpace X] :
    (sbdy q X).comp (sbdy (q + 1) X) = 0 := by
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, sbdy_single,
    map_sum, ContinuousMap.comp_assoc]
  rw [← Finset.sum_product']
  let τ : Fin (q + 3) × Fin (q + 2) → Fin (q + 3) × Fin (q + 2) := fun p =>
    if h : p.2.castSucc < p.1 then
      (p.2.castSucc, p.1.pred (Fin.ne_zero_of_lt h))
    else
      (p.2.succ, ⟨p.1.1, Nat.lt_of_le_of_lt (Nat.not_lt.mp h) p.2.2⟩)
  refine sum_zmod2_of_invol (fun p : Fin (q + 3) × Fin (q + 2) =>
      Finsupp.single (σ.comp ((faceMap p.1).comp (faceMap p.2))) (1 : ZMod 2)) τ ?_ ?_ ?_
  · rintro ⟨j, i⟩
    by_cases h : i.castSucc < j
    · have hlt : i.1 < j.1 := h
      have hj1 : (j.pred (Fin.ne_zero_of_lt h)).1 = j.1 - 1 := by rw [Fin.val_pred]
      have hn : ¬ (j.pred (Fin.ne_zero_of_lt h)).castSucc < i.castSucc :=
        show ¬ (j.pred (Fin.ne_zero_of_lt h)).1 < i.1 by omega
      simp only [τ, dif_pos h, dif_neg hn]
      exact Prod.ext (Fin.ext (show (j.pred (Fin.ne_zero_of_lt h)).1 + 1 = j.1 by omega))
        (Fin.ext rfl)
    · have hle : j.1 ≤ i.1 := Nat.not_lt.mp h
      have hp : (⟨j.1, Nat.lt_of_le_of_lt hle i.2⟩ : Fin (q + 2)).castSucc < i.succ :=
        Nat.lt_succ_of_le hle
      simp only [τ, dif_neg h, dif_pos hp]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
  · rintro ⟨j, i⟩ he
    have h1 := congr_arg (fun p : Fin (q + 3) × Fin (q + 2) => p.1.1) he
    by_cases h : i.castSucc < j
    · simp only [τ, dif_pos h, Fin.val_castSucc] at h1; have : i.1 < j.1 := h; omega
    · simp only [τ, dif_neg h, Fin.val_succ] at h1; have : j.1 ≤ i.1 := Nat.not_lt.mp h; omega
  · rintro ⟨j, i⟩
    by_cases h : i.castSucc < j
    · simp only [τ, dif_pos h, faceMap_comp_faceMap i j h]
    · have hle : j.1 ≤ i.1 := Nat.not_lt.mp h
      let i' : Fin (q + 2) := ⟨j.1, Nat.lt_of_le_of_lt hle i.2⟩
      have hp : i'.castSucc < i.succ := by change j.1 < i.1 + 1; omega
      simp only [τ, dif_neg h]
      have hpre := faceMap_comp_faceMap i' i.succ hp
      have hj : i'.castSucc = j := Fin.ext rfl
      have hi : i.succ.pred (Fin.ne_zero_of_lt hp) = i := Fin.ext rfl
      rw [hpre]; congr 2

lemma sbdy_sbdy {q : ℕ} {X : Type} [TopologicalSpace X] (c : SC (q + 2) X) :
    sbdy q X (sbdy (q + 1) X c) = 0 :=
  LinearMap.congr_fun (sbdy_comp_sbdy q X) c

/-- Induced chain map `f_* : SC q X → SC q Y`. -/
noncomputable def smap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : SC q X →ₗ[ZMod 2] SC q Y :=
  Finsupp.linearCombination (ZMod 2) fun σ => Finsupp.single (f.comp σ) 1

lemma smap_single {q : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (σ : C(StdSimp q, X)) :
    smap q f (Finsupp.single σ 1) = Finsupp.single (f.comp σ) 1 := by
  simp [smap]

lemma smap_id (q : ℕ) (X : Type) [TopologicalSpace X] :
    smap q (ContinuousMap.id X) = LinearMap.id :=
  Finsupp.lhom_ext' fun _ => LinearMap.ext_ring (by simp [smap_single])

lemma smap_comp (q : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    smap q (g.comp f) = (smap q g).comp (smap q f) :=
  Finsupp.lhom_ext' fun _ => LinearMap.ext_ring (by simp [smap_single, ContinuousMap.comp_assoc])

lemma sbdy_smap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : SC (q + 1) X) :
    sbdy q Y (smap (q + 1) f c) = smap q f (sbdy q X c) := by
  have heq : (sbdy q Y).comp (smap (q + 1) f) = (smap q f).comp (sbdy q X) :=
    Finsupp.lhom_ext' fun σ => LinearMap.ext_ring
      (by simp [smap_single, sbdy_single, map_sum, ContinuousMap.comp_assoc])
  exact LinearMap.congr_fun heq c

/-! #### Chain Homotopy (Prism Operator) -/

def prismMap (q : ℕ) (k : Fin (q + 1)) : C(StdSimp (q + 1), ℝ × StdSimp q) where
  toFun x :=
    (∑ j : Fin (q + 2), if k.1 < j.1 then x.1 j else 0,
     ⟨fun i : Fin (q + 1) =>
        if i.1 < k.1 then x.1 i.castSucc
        else if i.1 = k.1 then x.1 i.castSucc + x.1 i.succ
        else x.1 i.succ,
      fun i => by
        dsimp only
        split_ifs
        · exact x.2.1 _
        · exact add_nonneg (x.2.1 _) (x.2.1 _)
        · exact x.2.1 _,
      by
        have hsplit : ∀ m : Fin (q + 1),
            (∑ i : Fin (q + 1),
              if i.1 < m.1 then x.1 i.castSucc
              else if i.1 = m.1 then x.1 i.castSucc + x.1 i.succ
              else x.1 i.succ) = ∑ j : Fin (q + 2), x.1 j := fun m => by
          rw [Fin.sum_univ_castSucc (n := q + 1)]
          have h1 : (∑ i : Fin (q + 1),
              if i.1 < m.1 then x.1 i.castSucc
              else if i.1 = m.1 then x.1 i.castSucc + x.1 i.succ
              else x.1 i.succ) =
              (∑ i : Fin (q + 1), if i.1 ≤ m.1 then x.1 i.castSucc else 0) +
              (∑ i : Fin (q + 1), if m.1 ≤ i.1 then x.1 i.succ else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hlt : i.1 < m.1
            · have hle : i.1 ≤ m.1 := hlt.le
              have hn : ¬ m.1 ≤ i.1 := by omega
              simp [hlt, hle, hn]
            · by_cases heq : i.1 = m.1
              · simp [heq]
              · have h1' : ¬ i.1 ≤ m.1 := by omega
                have h2' : m.1 ≤ i.1 := by omega
                simp [hlt, heq, h1', h2']
          rw [h1]
          have hshift : (∑ i : Fin (q + 1), if m.1 ≤ i.1 then x.1 i.succ else 0) =
              (∑ i : Fin (q + 1), if m.1 < i.1 then x.1 i.castSucc else 0) + x.1 (Fin.last (q + 1)) := by
            symm
            have h0 : ¬ m.1 < (0 : Fin (q + 1)).1 := Nat.not_lt_zero _
            have hL : m.1 ≤ (Fin.last q).1 := Nat.lt_succ_iff.mp m.2
            have hsum1 : (∑ i : Fin (q + 1), if m.1 < i.1 then x.1 i.castSucc else 0) =
                ∑ j : Fin q, if m.1 ≤ j.1 then x.1 j.succ.castSucc else 0 := by
              rw [Fin.sum_univ_succ]
              simp only [h0, ↓reduceIte, zero_add, Fin.val_succ, Nat.lt_succ_iff]
            have hsum2 : (∑ i : Fin (q + 1), if m.1 ≤ i.1 then x.1 i.succ else 0) =
                (∑ j : Fin q, if m.1 ≤ j.1 then x.1 j.castSucc.succ else 0) +
                  x.1 (Fin.last (q + 1)) := by
              rw [Fin.sum_univ_castSucc]
              simp only [Fin.val_castSucc, hL, ↓reduceIte, Fin.succ_last]
            rw [hsum1, hsum2]; congr 1
          rw [hshift, ← add_assoc, ← Finset.sum_add_distrib]
          congr 1; refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hle : i.1 ≤ m.1
          · have hn : ¬ m.1 < i.1 := by omega
            simp [hle, hn]
          · have hp : m.1 < i.1 := by omega
            simp [hle, hp]
        exact (hsplit k).trans x.2.2⟩)
  continuous_toFun := Continuous.prodMk
    (continuous_finsetSum _ fun j _ => by
      by_cases h : k.1 < j.1
      · simp only [h, ↓reduceIte]; exact (continuous_apply j).comp continuous_subtype_val
      · simp only [h, ↓reduceIte]; exact continuous_const)
    (Continuous.subtype_mk (continuous_pi fun i => by
      split_ifs
      · exact (continuous_apply _).comp continuous_subtype_val
      · exact ((continuous_apply _).comp continuous_subtype_val).add
          ((continuous_apply _).comp continuous_subtype_val)
      · exact (continuous_apply _).comp continuous_subtype_val) _)

lemma faceMap_val_eq {q : ℕ} (m : Fin (q + 2)) (x : StdSimp q) (j : Fin (q + 2)) :
    (faceMap m x).1 j =
      if hj1 : j.1 < m.1 then x.1 ⟨j.1, by omega⟩
      else if j.1 = m.1 then 0
      else x.1 ⟨j.1 - 1, by omega⟩ := by
  simp only [faceMap, affMap, ContinuousMap.coe_mk, stdVertex, Pi.single_apply,
    mul_ite, mul_one, mul_zero]
  by_cases hj1 : j.1 < m.1
  · rw [dif_pos hj1]
    let a : Fin (q + 1) := ⟨j.1, by omega⟩
    have ha : m.succAbove a = j := Fin.succAbove_of_castSucc_lt m a hj1
    rw [Finset.sum_eq_single a]
    · exact if_pos ha.symm
    · intro b _ hba
      exact if_neg fun h : j = m.succAbove b =>
        hba (Fin.succAbove_right_injective (ha.trans h)).symm
    · intro h; exact absurd (Finset.mem_univ a) h
  · rw [dif_neg hj1]
    by_cases hj2 : j.1 = m.1
    · rw [if_pos hj2]
      have hjm : j = m := Fin.ext hj2
      rw [hjm]
      exact Finset.sum_eq_zero fun b _ => if_neg (Fin.succAbove_ne m b).symm
    · rw [if_neg hj2]
      let a : Fin (q + 1) := ⟨j.1 - 1, by omega⟩
      have ha : m.succAbove a = j := by
        rw [Fin.succAbove_of_le_castSucc m a (by change m.1 ≤ j.1 - 1; omega)]
        exact Fin.ext (by change j.1 - 1 + 1 = j.1; omega)
      rw [Finset.sum_eq_single a]
      · exact if_pos ha.symm
      · intro b _ hba
        exact if_neg fun h : j = m.succAbove b =>
          hba (Fin.succAbove_right_injective (ha.trans h)).symm
      · intro h; exact absurd (Finset.mem_univ a) h

lemma prismMap_face_cancel {q : ℕ} (k : Fin (q + 1)) (hk : k.1 + 1 < q + 1) :
    (prismMap q k).comp (faceMap k.succ) =
      (prismMap q ⟨k.1 + 1, hk⟩).comp (faceMap k.succ) := by
  have hzero : ∀ x : StdSimp q, (faceMap k.succ x).1 k.succ = 0 := fun x => by
    rw [faceMap_val_eq]; simp
  ext x : 1; refine Prod.ext ?_ (Subtype.ext (funext fun i => ?_))
  · simp only [ContinuousMap.comp_apply, prismMap, ContinuousMap.coe_mk]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = k.succ
    · subst hj; simp [hzero x]
    · have hiff : k.1 < j.1 ↔ k.1 + 1 < j.1 := by
        have : j.1 ≠ k.1 + 1 := fun h => hj (Fin.ext h)
        omega
      simp [hiff]
  · simp only [ContinuousMap.comp_apply, prismMap, ContinuousMap.coe_mk]
    by_cases h1 : i.1 < k.1
    · have h2 : i.1 < k.1 + 1 := by omega
      simp [h1, h2]
    · by_cases h2 : i.1 = k.1
      · have hs : i.succ = k.succ := Fin.ext (by change i.1 + 1 = k.1 + 1; omega)
        simp [h2, hs, hzero x]
      · by_cases h3 : i.1 = k.1 + 1
        · have hc : i.castSucc = k.succ := Fin.ext h3
          simp [h3, hc, hzero x]
        · have h4 : ¬ i.1 < k.1 + 1 := by omega
          simp [h1, h2, h3, h4]

lemma prismMap_top (q : ℕ) :
    (prismMap q 0).comp (faceMap 0) =
      ContinuousMap.prodMk (ContinuousMap.const _ (1 : ℝ)) (ContinuousMap.id _) := by
  ext x : 1; refine Prod.ext ?_ (Subtype.ext (funext fun i => ?_))
  · change (∑ j : Fin (q + 2), if 0 < j.1 then (faceMap 0 x).1 j else 0) = 1
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add, Fin.val_succ,
      Nat.zero_lt_succ, faceMap_val_eq, Nat.not_lt_zero, Nat.succ_ne_zero]
    exact x.2.2
  · change (if i.1 = 0 then (faceMap 0 x).1 i.castSucc + (faceMap 0 x).1 i.succ
      else (faceMap 0 x).1 i.succ) = x.1 i
    have hs : (faceMap 0 x).1 i.succ = x.1 i := by
      rw [faceMap_val_eq]; simp
    by_cases hi : i.1 = 0
    · have h0 : (faceMap 0 x).1 i.castSucc = 0 := by rw [faceMap_val_eq]; simp [hi]
      simp [hi, h0, hs]
    · simp [hi, hs]

lemma prismMap_bot (q : ℕ) :
    (prismMap q (Fin.last q)).comp (faceMap (Fin.last (q + 1))) =
      ContinuousMap.prodMk (ContinuousMap.const _ (0 : ℝ)) (ContinuousMap.id _) := by
  ext x : 1; refine Prod.ext ?_ (Subtype.ext (funext fun i => ?_))
  · change (∑ j : Fin (q + 2), if q < j.1 then (faceMap (Fin.last (q + 1)) x).1 j else 0) = 0
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have hj : j.1 = q + 1 := by omega
      rw [faceMap_val_eq]; simp [Fin.val_last, hj]
    · rfl
  · change (if i.1 < q then (faceMap (Fin.last (q + 1)) x).1 i.castSucc
      else if i.1 = q then (faceMap (Fin.last (q + 1)) x).1 i.castSucc +
        (faceMap (Fin.last (q + 1)) x).1 i.succ
      else (faceMap (Fin.last (q + 1)) x).1 i.succ) = x.1 i
    have hc : (faceMap (Fin.last (q + 1)) x).1 i.castSucc = x.1 i := by
      rw [faceMap_val_eq]; have : i.1 < q + 1 := i.2; simp [Fin.val_last, this]
    by_cases hi : i.1 < q
    · simp [hi, hc]
    · have heq : i.1 = q := by omega
      have hs : (faceMap (Fin.last (q + 1)) x).1 i.succ = 0 := by
        rw [faceMap_val_eq]; simp [Fin.val_last, heq]
      simp [heq, hc, hs]

lemma prismMap_side_lt {q : ℕ} (k i : Fin (q + 2)) (h : i.1 < k.1) :
    (prismMap (q + 1) k).comp (faceMap i.castSucc) =
      (ContinuousMap.prodMap (ContinuousMap.id ℝ) (faceMap i)).comp
        (prismMap q ⟨k.1 - 1, by omega⟩) := by
  ext x : 1; refine Prod.ext ?_ (Subtype.ext (funext fun r => ?_))
  · change (∑ j : Fin (q + 3), if k.1 < j.1 then (faceMap i.castSucc x).1 j else 0) =
      ∑ j : Fin (q + 2), if k.1 - 1 < j.1 then x.1 j else 0
    rw [Fin.sum_univ_succ]
    have h0 : ¬ k.1 < (0 : Fin (q + 3)).1 := Nat.not_lt_zero _
    simp only [h0, ↓reduceIte, zero_add, Fin.val_succ, faceMap_val_eq, Fin.val_castSucc]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : k.1 < j.1 + 1
    · have h1 : k.1 - 1 < j.1 := by omega
      have h2 : ¬ j.1 + 1 < i.1 := by omega
      have h3 : j.1 + 1 ≠ i.1 := by omega
      simp [hkj, h1, h2, h3]
    · have h1 : ¬ k.1 - 1 < j.1 := by omega
      simp [hkj, h1]
  · let y : StdSimp q := ((prismMap q ⟨k.1 - 1, by omega⟩) x).2
    have hy : ∀ a : Fin (q + 1), y.1 a =
        if a.1 < k.1 - 1 then x.1 a.castSucc
        else if a.1 = k.1 - 1 then x.1 a.castSucc + x.1 a.succ
        else x.1 a.succ := fun _ => rfl
    change (if r.1 < k.1 then (faceMap i.castSucc x).1 r.castSucc
      else if r.1 = k.1 then (faceMap i.castSucc x).1 r.castSucc + (faceMap i.castSucc x).1 r.succ
      else (faceMap i.castSucc x).1 r.succ) = (faceMap i y).1 r
    simp only [faceMap_val_eq, Fin.val_castSucc, Fin.val_succ, hy]
    by_cases hr1 : r.1 < i.1
    · have hrk : r.1 < k.1 := by omega
      have hrk' : r.1 < k.1 - 1 := by omega
      simp only [hr1, hrk, hrk', ↓reduceIte, ↓reduceDIte]; rfl
    · by_cases hr2 : r.1 = i.1
      · have hrk : r.1 < k.1 := by omega
        rw [if_pos hrk, dif_neg hr1, if_pos hr2, dif_neg hr1, if_pos hr2]
      · by_cases hr3 : r.1 < k.1
        · have h3 : r.1 - 1 < k.1 - 1 := by omega
          rw [if_pos hr3, dif_neg hr1, if_neg hr2, dif_neg hr1, if_neg hr2, if_pos h3]; rfl
        · by_cases hr4 : r.1 = k.1
          · have h3 : ¬ r.1 - 1 < k.1 - 1 := by omega
            have h4 : r.1 - 1 = k.1 - 1 := by omega
            have h5 : ¬ r.1 + 1 < i.1 := by omega
            have h6 : r.1 + 1 ≠ i.1 := by omega
            rw [if_neg hr3, if_pos hr4, dif_neg hr1, if_neg hr2, dif_neg h5, if_neg h6,
              dif_neg hr1, if_neg hr2, if_neg h3, if_pos h4]
            exact congr_arg₂ (· + ·) rfl (congr_arg x.1 (Fin.ext (by dsimp; omega)))
          · have h3 : ¬ r.1 - 1 < k.1 - 1 := by omega
            have h4 : r.1 - 1 ≠ k.1 - 1 := by omega
            have h5 : ¬ r.1 + 1 < i.1 := by omega
            have h6 : r.1 + 1 ≠ i.1 := by omega
            rw [if_neg hr3, if_neg hr4, dif_neg h5, if_neg h6, dif_neg hr1, if_neg hr2,
              if_neg h3, if_neg h4]
            exact congr_arg x.1 (Fin.ext (by dsimp; omega))

lemma prismMap_side_gt {q : ℕ} (k i : Fin (q + 2)) (hki : k.1 < i.1) :
    (prismMap (q + 1) k).comp (faceMap i.succ) =
      (ContinuousMap.prodMap (ContinuousMap.id ℝ) (faceMap i)).comp
        (prismMap q ⟨k.1, Nat.lt_of_lt_of_le hki (Nat.le_of_lt_succ i.2)⟩) := by
  ext x : 1; refine Prod.ext ?_ (Subtype.ext (funext fun r => ?_))
  · change (∑ j : Fin (q + 3), if k.1 < j.1 then (faceMap i.succ x).1 j else 0) =
      ∑ j : Fin (q + 2), if k.1 < j.1 then x.1 j else 0
    rw [Fin.sum_univ_castSucc]
    have hlast : k.1 < q + 2 := lt_trans hki i.2
    have hnl1 : ¬ q + 2 < i.1 + 1 := not_lt.mpr (Nat.succ_le_of_lt i.2)
    by_cases htop : i.1 = q + 1
    · have heq : q + 2 = i.1 + 1 := by omega
      have hfz : (faceMap i.succ x).1 (Fin.last (q + 2)) = 0 := by
        rw [faceMap_val_eq]; simp [heq]
      rw [show (if k.1 < (Fin.last (q + 2)).1 then (faceMap i.succ x).1 (Fin.last (q + 2)) else 0) = 0 by
        rw [Fin.val_last, if_pos hlast, hfz], add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj : j.1 < i.1 + 1 := by omega
      simp only [faceMap_val_eq, Fin.val_castSucc, Fin.val_succ, hj, ↓reduceDIte]
    have hnl2 : q + 2 ≠ i.1 + 1 := by have hlt : i.1 < q + 2 := i.2; omega
    simp only [faceMap_val_eq, Fin.val_castSucc, Fin.val_succ, Fin.val_last,
      hlast, hnl1, hnl2, ↓reduceIte, ↓reduceDIte]
    have hpart : ∀ a : Fin (q + 2),
        (if k.1 < a.1 then x.1 a else 0) =
          (if k.1 < a.1 ∧ a.1 ≤ i.1 then x.1 a else 0) +
          (if i.1 < a.1 then x.1 a else 0) := fun a => by
      by_cases h1 : k.1 < a.1
      · by_cases h2 : a.1 ≤ i.1
        · have h3 : ¬ i.1 < a.1 := by omega
          simp [h1, h2, h3]
        · have h3 : i.1 < a.1 := by omega
          simp [h1, h2, h3]
      · have h3 : ¬ i.1 < a.1 := by omega
        simp [h1, h3]
    simp_rw [hpart, Finset.sum_add_distrib]
    have hpartL : ∀ j : Fin (q + 2),
        (if k.1 < j.1 then
          if hj1 : j.1 < i.1 + 1 then x.1 ⟨j.1, by omega⟩
          else if j.1 = i.1 + 1 then 0
          else x.1 ⟨j.1 - 1, by omega⟩
        else 0) =
        (if k.1 < j.1 ∧ j.1 ≤ i.1 then x.1 j else 0) +
        (if i.1 + 1 < j.1 then x.1 ⟨j.1 - 1, by omega⟩ else 0) := fun j => by
      by_cases h1 : k.1 < j.1
      · by_cases h2 : j.1 < i.1 + 1
        · have h2' : j.1 ≤ i.1 := by omega
          have h3 : ¬ i.1 + 1 < j.1 := by omega
          simp [h1, h2, h2', h3]
        · by_cases h3 : j.1 = i.1 + 1
          · simp [h3]
          · have h2' : ¬ j.1 ≤ i.1 := by omega
            have h4 : i.1 + 1 < j.1 := by omega
            simp [h1, h2, h2', h3, h4]
      · have h4 : ¬ i.1 + 1 < j.1 := by omega
        simp [h1, h4]
    simp_rw [hpartL, Finset.sum_add_distrib, add_assoc]
    congr 1
    let gL : Fin (q + 2) → ℝ := fun j => if i.1 + 1 < j.1 then x.1 ⟨j.1 - 1, by omega⟩ else 0
    change (∑ j : Fin (q + 2), gL j) + x.1 ⟨q + 1, by omega⟩ = _
    rw [Fin.sum_univ_succ (f := gL)]
    have hg0 : gL 0 = 0 := by simp [gL]
    have hgs : ∀ a : Fin (q + 1), gL a.succ = if i.1 < a.1 then x.1 a.castSucc else 0 := fun a => by
      simp only [gL, Fin.val_succ, add_lt_add_iff_right, add_tsub_cancel_right]; rfl
    simp_rw [hg0, zero_add, hgs]
    rw [Fin.sum_univ_castSucc (f := fun a : Fin (q + 2) => if i.1 < a.1 then x.1 a else 0)]
    have hl : i.1 < q + 1 := by have := i.2; omega
    have hlast_val : (Fin.last (q + 1)).1 = q + 1 := Fin.val_last _
    simp only [Fin.val_castSucc, hlast_val, hl, ↓reduceIte]
    rfl
  · let y : StdSimp q := ((prismMap q ⟨k.1, by omega⟩) x).2
    have hy : ∀ a : Fin (q + 1), y.1 a =
        if a.1 < k.1 then x.1 a.castSucc
        else if a.1 = k.1 then x.1 a.castSucc + x.1 a.succ
        else x.1 a.succ := fun _ => rfl
    change (if r.1 < k.1 then (faceMap i.succ x).1 r.castSucc
      else if r.1 = k.1 then (faceMap i.succ x).1 r.castSucc + (faceMap i.succ x).1 r.succ
      else (faceMap i.succ x).1 r.succ) = (faceMap i y).1 r
    simp only [faceMap_val_eq, Fin.val_castSucc, Fin.val_succ, hy]
    by_cases hr1 : r.1 < k.1
    · have hri : r.1 < i.1 := by omega
      have hri' : r.1 < i.1 + 1 := by omega
      simp only [hr1, hri, hri', ↓reduceIte, ↓reduceDIte]; rfl
    · by_cases hr2 : r.1 = k.1
      · have hri : r.1 < i.1 := by omega
        have hri1 : r.1 < i.1 + 1 := by omega
        have hri2 : r.1 + 1 < i.1 + 1 := by omega
        rw [if_neg hr1, if_pos hr2, dif_pos hri1, dif_pos hri2, dif_pos hri, if_neg hr1,
          if_pos hr2]; rfl
      · by_cases hr3 : r.1 < i.1
        · have hri2 : r.1 + 1 < i.1 + 1 := by omega
          rw [if_neg hr1, if_neg hr2, dif_pos hri2, dif_pos hr3, if_neg hr1, if_neg hr2]; rfl
        · by_cases hr4 : r.1 = i.1
          · have hri2 : ¬ r.1 + 1 < i.1 + 1 := by omega
            have hri3 : r.1 + 1 = i.1 + 1 := by omega
            rw [if_neg hr1, if_neg hr2, dif_neg hri2, if_pos hri3, dif_neg hr3, if_pos hr4]
          · have hri2 : ¬ r.1 + 1 < i.1 + 1 := by omega
            have hri3 : r.1 + 1 ≠ i.1 + 1 := by omega
            have h1 : ¬ r.1 - 1 < k.1 := by omega
            have h2 : r.1 - 1 ≠ k.1 := by omega
            rw [if_neg hr1, if_neg hr2, dif_neg hri2, if_neg hri3, dif_neg hr3, if_neg hr4,
              if_neg h1, if_neg h2]
            exact congr_arg x.1 (Fin.ext (by dsimp; omega))

/-- Prism chain homotopy `P : SC q X → SC (q + 1) Y` for `H : C(ℝ × X, Y)`. -/
noncomputable def prism {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(ℝ × X, Y)) (q : ℕ) : SC q X →ₗ[ZMod 2] SC (q + 1) Y :=
  Finsupp.linearCombination (ZMod 2) fun σ =>
    ∑ k : Fin (q + 1), Finsupp.single
      (H.comp ((ContinuousMap.prodMap (ContinuousMap.id ℝ) σ).comp (prismMap q k))) 1

lemma sbdy_prism_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(ℝ × X, Y)) (c : SC 0 X) :
    sbdy 0 Y (prism H 0 c) =
      smap 0 (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 0) (ContinuousMap.id X))) c +
      smap 0 (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 1) (ContinuousMap.id X))) c := by
  refine sc_eq_on_single ((sbdy 0 Y).comp (prism H 0))
    (smap 0 (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 0) (ContinuousMap.id X))) +
     smap 0 (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 1) (ContinuousMap.id X))))
    (fun σ => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.add_apply, prism, Finsupp.linearCombination_single,
    one_smul, smap_single]
  rw [Fin.sum_univ_one, sbdy_single, Fin.sum_univ_two]
  simp only [Fin.isValue, ContinuousMap.comp_assoc]
  conv_rhs => rw [← ContinuousMap.comp_assoc, ← ContinuousMap.comp_assoc]
  have h0 : H.comp ((ContinuousMap.prodMap (ContinuousMap.id ℝ) σ).comp
      ((prismMap 0 0).comp (faceMap 0))) =
      (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 1) (ContinuousMap.id X))).comp σ := by
    rw [prismMap_top 0]; rfl
  have h1 : H.comp ((ContinuousMap.prodMap (ContinuousMap.id ℝ) σ).comp
      ((prismMap 0 0).comp (faceMap 1))) =
      (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 0) (ContinuousMap.id X))).comp σ := by
    have hb : (prismMap 0 0).comp (faceMap 1) =
        ContinuousMap.prodMk (ContinuousMap.const _ (0 : ℝ)) (ContinuousMap.id _) := prismMap_bot 0
    rw [hb]; rfl
  rw [h0, h1, add_comm]

lemma sbdy_prism_succ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (H : C(ℝ × X, Y)) (q : ℕ) (c : SC (q + 1) X) :
    sbdy (q + 1) Y (prism H (q + 1) c) + prism H q (sbdy q X c) =
      smap (q + 1) (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 0) (ContinuousMap.id X))) c +
      smap (q + 1) (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 1) (ContinuousMap.id X))) c := by
  refine sc_eq_on_single ((sbdy (q + 1) Y).comp (prism H (q + 1)) + (prism H q).comp (sbdy q X))
    (smap (q + 1) (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 0) (ContinuousMap.id X))) +
     smap (q + 1) (H.comp (ContinuousMap.prodMk (ContinuousMap.const X 1) (ContinuousMap.id X))))
    (fun σ => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.add_apply, prism, Finsupp.linearCombination_single,
    one_smul, map_sum, sbdy_single, smap_single, ContinuousMap.comp_assoc]
  let term : Fin (q + 2) → Fin (q + 3) → SC (q + 1) Y := fun k j =>
    Finsupp.single (H.comp ((ContinuousMap.prodMap (ContinuousMap.id ℝ) σ).comp
      ((prismMap (q + 1) k).comp (faceMap j)))) 1
  change (∑ k : Fin (q + 2), ∑ j : Fin (q + 3), term k j) + _ = _
  -- Split j into j = k.castSucc, j = k.succ, and the rest (j < k.castSucc or k.succ < j)
  have hdiag : (∑ k : Fin (q + 2), (term k k.castSucc + term k k.succ)) =
      term 0 0 + term (Fin.last (q + 1)) (Fin.last (q + 2)) := by
    rw [Finset.sum_add_distrib]
    rw [Fin.sum_univ_succ (f := fun k : Fin (q + 2) => term k k.castSucc)]
    rw [Fin.sum_univ_castSucc (f := fun k : Fin (q + 2) => term k k.succ)]
    have hmid : ∀ m : Fin (q + 1), term m.castSucc m.castSucc.succ = term m.succ m.succ.castSucc :=
      fun m => by
        have hm : m.castSucc.1 + 1 < q + 2 := m.succ.2
        have hpr := prismMap_face_cancel m.castSucc hm
        have heq1 : (⟨m.castSucc.1 + 1, hm⟩ : Fin (q + 2)) = m.succ := Fin.ext rfl
        have heq2 : m.succ.castSucc = m.castSucc.succ := Fin.ext rfl
        rw [heq1] at hpr
        simp only [term, heq2, hpr]
    have hsum_eq : (∑ m : Fin (q + 1), term m.succ m.succ.castSucc) =
        ∑ m : Fin (q + 1), term m.castSucc m.castSucc.succ :=
      Finset.sum_congr rfl fun m _ => (hmid m).symm
    rw [hsum_eq]
    have hcancel : ∀ a b c : SC (q + 1) Y, (a + b) + (b + c) = a + c := fun a b c => by
      rw [add_assoc, ← add_assoc b b c, zmod2_add_self, zero_add]
    exact hcancel _ _ _
  have hoff : (∑ k : Fin (q + 2), ∑ j ∈ Finset.univ.filter
        (fun j : Fin (q + 3) => j ≠ k.castSucc ∧ j ≠ k.succ), term k j) =
      ∑ i : Fin (q + 2), ∑ m : Fin (q + 1),
        Finsupp.single (H.comp ((ContinuousMap.prodMap (ContinuousMap.id ℝ)
          (σ.comp (faceMap i))).comp (prismMap q m))) 1 := by
    have hrow : ∀ k : Fin (q + 2),
        (∑ j ∈ Finset.univ.filter (fun j : Fin (q + 3) => j ≠ k.castSucc ∧ j ≠ k.succ), term k j) =
        ∑ i : Fin (q + 2),
          if i.1 < k.1 then term k i.castSucc
          else if k.1 < i.1 then term k i.succ
          else 0 := fun k => by
      symm; classical
      rw [← Finset.sum_filter_ne_zero]
      refine Finset.sum_bij (fun i _ => if i.1 < k.1 then i.castSucc else i.succ) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_cases h1 : i.1 < k.1
        · rw [if_pos h1]
          exact ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
        · by_cases h2 : k.1 < i.1
          · rw [if_neg h1]
            exact ⟨Fin.ne_of_val_ne (by simp; omega), Fin.ne_of_val_ne (by simp; omega)⟩
          · simp [h1, h2] at hi
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
        have hne1 : i₁.1 ≠ k.1 := fun e => by simp [e] at hi₁
        have hne2 : i₂.1 ≠ k.1 := fun e => by simp [e] at hi₂
        have hv := congr_arg Fin.val heq
        by_cases a1 : i₁.1 < k.1 <;> by_cases a2 : i₂.1 < k.1 <;>
          simp only [a1, a2, ↓reduceIte, Fin.val_castSucc, Fin.val_succ] at hv <;>
          exact Fin.ext (by omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        have hj1 : j.1 ≠ k.1 := fun e => hj.1 (Fin.ext e)
        have hj2 : j.1 ≠ k.1 + 1 := fun e => hj.2 (Fin.ext e)
        have hsingle_ne : ∀ a : C(StdSimp (q + 1), Y),
            Finsupp.single a (1 : ZMod 2) ≠ 0 := fun a =>
          Finsupp.single_ne_zero.mpr one_ne_zero
        by_cases hlt : j.1 < k.1
        · refine ⟨⟨j.1, by omega⟩, ?_, by rw [if_pos hlt]; rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_pos hlt]
          exact hsingle_ne _
        · have hgt : k.1 + 1 < j.1 := by omega
          have hnl : ¬ j.1 - 1 < k.1 := by omega
          have hgl : k.1 < j.1 - 1 := by omega
          refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, if_neg hnl, if_pos hgl]
            exact hsingle_ne _
          · rw [if_neg hnl]; exact Fin.ext (by simp; omega)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases h1 : i.1 < k.1
        · simp [h1]
        · by_cases h2 : k.1 < i.1
          · simp [h1, h2]
          · simp [h1, h2] at hi
    simp_rw [hrow]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcol : ∀ m : Fin (q + 1),
        (let k : Fin (q + 2) := i.succAbove m
         if i.1 < k.1 then term k i.castSucc
         else if k.1 < i.1 then term k i.succ
         else 0) =
        Finsupp.single (H.comp ((ContinuousMap.prodMap (ContinuousMap.id ℝ)
          (σ.comp (faceMap i))).comp (prismMap q m))) 1 := fun m => by
      by_cases hm : m.1 < i.1
      · have hsu : i.succAbove m = m.castSucc :=
          Fin.succAbove_of_castSucc_lt i m hm
        have h1 : ¬ i.1 < m.1 := by omega
        simp only [hsu, Fin.val_castSucc, h1, hm, ↓reduceIte, term]
        rw [prismMap_side_gt m.castSucc i hm]; rfl
      · have hsu : i.succAbove m = m.succ :=
          Fin.succAbove_of_le_castSucc i m (show i ≤ m.castSucc from Nat.not_lt.mp hm)
        have h1 : i.1 < m.1 + 1 := by omega
        simp only [hsu, Fin.val_succ, h1, ↓reduceIte, term]
        rw [prismMap_side_lt m.succ i h1]; rfl
    rw [← Finset.sum_congr rfl fun m _ => hcol m]
    have hsplit_i : (∑ k : Fin (q + 2),
        if i.1 < k.1 then term k i.castSucc
        else if k.1 < i.1 then term k i.succ
        else 0) =
        ∑ m : Fin (q + 1),
          (if i.1 < (i.succAbove m).1 then term (i.succAbove m) i.castSucc
           else if (i.succAbove m).1 < i.1 then term (i.succAbove m) i.succ
           else 0) := by
      rw [Fin.sum_univ_succAbove _ i]
      simp only [lt_self_iff_false, ↓reduceIte, zero_add]
    exact hsplit_i
  have htotal : (∑ k : Fin (q + 2), ∑ j : Fin (q + 3), term k j) =
      (∑ k : Fin (q + 2), (term k k.castSucc + term k k.succ)) +
      (∑ k : Fin (q + 2), ∑ j ∈ Finset.univ.filter
        (fun j : Fin (q + 3) => j ≠ k.castSucc ∧ j ≠ k.succ), term k j) := by
    classical
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : k.castSucc ≠ k.succ := Fin.ne_of_val_ne (by simp)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ k.succ⟩),
      ← add_assoc]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [and_comm]
  rw [htotal, hdiag, hoff]
  have hbot : term (Fin.last (q + 1)) (Fin.last (q + 2)) =
      Finsupp.single (H.comp ((ContinuousMap.prodMk (ContinuousMap.const X 0)
        (ContinuousMap.id X)).comp σ)) 1 := by
    dsimp only [term]; rw [prismMap_bot]; rfl
  have htop : term 0 0 =
      Finsupp.single (H.comp ((ContinuousMap.prodMk (ContinuousMap.const X 1)
        (ContinuousMap.id X)).comp σ)) 1 := by
    dsimp only [term]; rw [prismMap_top]; rfl
  rw [htop, hbot, add_assoc, zmod2_add_self, add_zero]; exact add_comm _ _

/-! #### Barycentric Subdivision and Small Chains -/

noncomputable def barycenter (m : ℕ) : StdSimp m :=
  ⟨fun _ => 1 / ((m : ℝ) + 1), fun _ => by positivity, by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one]
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    field_simp⟩

/-- Single-simplex cone map `StdSimp (q + 1) → StdSimp m` with apex `b : StdSimp m`. -/
noncomputable def coneSimp {m q : ℕ} (b : StdSimp m)
    (τ : C(StdSimp q, StdSimp m)) : C(StdSimp (q + 1), StdSimp m) where
  toFun x :=
    ⟨fun j => x.1 0 * b.1 j + (1 - x.1 0) *
        (if h : x.1 0 = 1 then b.1 j
         else (τ ⟨fun i => x.1 i.succ / (1 - x.1 0),
           fun i => div_nonneg (x.2.1 i.succ) (sub_nonneg.mpr (stdSimp_le_one x 0)),
           by
             have hne : 1 - x.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
             rw [← Finset.sum_div, div_eq_one_iff_eq hne]
             have hs := x.2.2; rw [Fin.sum_univ_succ] at hs; linarith⟩).1 j),
     fun j => by
       have h0 : 0 ≤ 1 - x.1 0 := sub_nonneg.mpr (stdSimp_le_one x 0)
       refine add_nonneg (mul_nonneg (x.2.1 0) (b.2.1 j)) (mul_nonneg h0 ?_)
       split_ifs with h
       · exact b.2.1 j
       · exact (τ _).2.1 j,
     by
       simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.2.2, mul_one]
       split_ifs with h
       · rw [b.2.2, mul_one]; ring
       · rw [(τ _).2.2, mul_one]; ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    refine Continuous.add (((continuous_apply 0).comp continuous_subtype_val).mul continuous_const) ?_
    rw [Metric.continuous_iff]
    intro x ε hε
    by_cases hx1 : x.1 0 = 1
    · refine ⟨ε / 2, half_pos hε, fun y hy => ?_⟩
      have hdist0 : |y.1 0 - 1| < ε / 2 := by
        have h0 := dist_le_pi_dist y.1 x.1 0
        rw [Real.dist_eq, hx1] at h0
        exact lt_of_le_of_lt h0 hy
      have h1my : 0 ≤ 1 - y.1 0 := sub_nonneg.mpr (stdSimp_le_one y 0)
      have hlt : 1 - y.1 0 < ε / 2 := by rw [abs_lt] at hdist0; linarith
      have hval_le : (if h : y.1 0 = 1 then b.1 j else (τ ⟨fun i => y.1 i.succ / (1 - y.1 0),
          fun i => div_nonneg (y.2.1 i.succ) h1my, by
            have hne : 1 - y.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            rw [← Finset.sum_div, div_eq_one_iff_eq hne]
            have hs := y.2.2; rw [Fin.sum_univ_succ] at hs; linarith⟩).1 j) ∈ Icc (0 : ℝ) 1 := by
        split_ifs with h
        · exact ⟨b.2.1 j, stdSimp_le_one b j⟩
        · exact ⟨(τ _).2.1 j, stdSimp_le_one (τ _) j⟩
      simp only [hx1, sub_self, zero_mul, Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg h1my hval_le.1)]
      nlinarith [hval_le.2]
    · let U : Set (StdSimp (q + 1)) := {y | y.1 0 < 1}
      have hUo : IsOpen U := isOpen_lt ((continuous_apply 0).comp continuous_subtype_val)
        continuous_const
      have hxU : x ∈ U := lt_of_le_of_ne (stdSimp_le_one x 0) hx1
      have hcontU : ContinuousOn (fun y : StdSimp (q + 1) =>
          (1 - y.1 0) * (if h : y.1 0 = 1 then b.1 j
            else (τ ⟨fun i => y.1 i.succ / (1 - y.1 0),
              fun i => div_nonneg (y.2.1 i.succ) (sub_nonneg.mpr (stdSimp_le_one y 0)),
              by
                have hne : 1 - y.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
                rw [← Finset.sum_div, div_eq_one_iff_eq hne]
                have hs := y.2.2; rw [Fin.sum_univ_succ] at hs; linarith⟩).1 j)) U := by
        have hc0 : Continuous (fun y : U => y.1.1 0) :=
          (continuous_apply 0).comp (continuous_subtype_val.comp continuous_subtype_val)
        have hc1m : Continuous (fun y : U => 1 - y.1.1 0) := continuous_const.sub hc0
        have hcdiv : ∀ i : Fin (q + 1), Continuous (fun y : U => y.1.1 i.succ / (1 - y.1.1 0)) :=
          fun i => ((continuous_apply i.succ).comp
            (continuous_subtype_val.comp continuous_subtype_val)).div hc1m
            (fun y => ne_of_gt (sub_pos.mpr y.2))
        have harg : Continuous (fun y : U => (⟨fun i => y.1.1 i.succ / (1 - y.1.1 0),
            fun i => div_nonneg (y.1.2.1 i.succ) (sub_nonneg.mpr (le_of_lt y.2)),
            by
              have hne : 1 - y.1.1 0 ≠ 0 := ne_of_gt (sub_pos.mpr y.2)
              rw [← Finset.sum_div, div_eq_one_iff_eq hne]
              have hs := y.1.2.2; rw [Fin.sum_univ_succ] at hs; linarith⟩ : StdSimp q)) :=
          Continuous.subtype_mk (continuous_pi hcdiv) _
        have hbase : Continuous (fun y : U => (1 - y.1.1 0) * (τ _).1 j) :=
          hc1m.mul (((continuous_apply j).comp continuous_subtype_val).comp
            (τ.continuous.comp harg))
        rw [continuousOn_iff_continuous_domRestrict]
        exact hbase.congr fun y => by have : y.1.1 0 ≠ 1 := ne_of_lt y.2; simp [this]
      exact Metric.continuousAt_iff.mp (hcontU.continuousAt (hUo.mem_nhds hxU)) ε hε

/-- Cone operator on `SC q (StdSimp m)` with apex `b : StdSimp m`. -/
noncomputable def coneOp {m : ℕ} (b : StdSimp m) (q : ℕ) :
    SC q (StdSimp m) →ₗ[ZMod 2] SC (q + 1) (StdSimp m) :=
  Finsupp.linearCombination (ZMod 2) fun τ => Finsupp.single (coneSimp b τ) 1

lemma coneOp_single {m q : ℕ} (b : StdSimp m) (τ : C(StdSimp q, StdSimp m)) :
    coneOp b q (Finsupp.single τ 1) = Finsupp.single (coneSimp b τ) 1 := by
  simp [coneOp]

lemma coneOp_aff {m q : ℕ} (b : StdSimp m) (v : Fin (q + 1) → StdSimp m) :
    coneOp b q (Finsupp.single (affMap v) 1) =
      Finsupp.single (affMap (Fin.cons b v)) 1 := by
  simp only [coneOp, Finsupp.linearCombination_single, one_smul]
  congr 1; ext x : 1; apply Subtype.ext; funext j
  let w : Fin (q + 2) → StdSimp m := Fin.cons b v
  change x.1 0 * b.1 j + (1 - x.1 0) * (if h : x.1 0 = 1 then b.1 j else _) =
    ∑ i : Fin (q + 2), x.1 i * (w i).1 j
  rw [Fin.sum_univ_succ]
  simp only [w, Fin.cons_zero, Fin.cons_succ]
  congr 1
  by_cases h : x.1 0 = 1
  · have hrest : ∀ i : Fin (q + 1), x.1 i.succ = 0 := fun i => by
      have hs := x.2.2; rw [Fin.sum_univ_succ, h] at hs
      have hsum0 : ∑ k : Fin (q + 1), x.1 k.succ = 0 := by linarith
      exact le_antisymm ((Finset.single_le_sum (fun k _ => x.2.1 k.succ)
        (Finset.mem_univ i)).trans hsum0.le) (x.2.1 i.succ)
    simp [h, hrest]
  · have hne : 1 - x.1 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    rw [dif_neg h]
    change (1 - x.1 0) * (∑ i : Fin (q + 1), x.1 i.succ / (1 - x.1 0) * (v i).1 j) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ hne]

/-- Augmentation `ε : SC 0 X → ZMod 2`. -/
noncomputable def aug (X : Type) [TopologicalSpace X] : SC 0 X →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.linearCombination (ZMod 2) fun _ => 1

lemma aug_sbdy {X : Type} [TopologicalSpace X] (c : SC 1 X) : aug X (sbdy 0 X c) = 0 :=
  sc_eq_on_single ((aug X).comp (sbdy 0 X)) 0
    (fun _ => by simp [sbdy_single, Fin.sum_univ_two, aug, zmod2_add_self]) c

lemma sbdy_coneOp_zero {m : ℕ} (b : StdSimp m) (c : SC 0 (StdSimp m)) :
    sbdy 0 (StdSimp m) (coneOp b 0 c) =
      c + aug (StdSimp m) c • Finsupp.single (ContinuousMap.const (StdSimp 0) b) 1 := by
  refine sc_eq_on_single ((sbdy 0 (StdSimp m)).comp (coneOp b 0))
    (LinearMap.id + (LinearMap.toSpanSingleton (ZMod 2) _ (Finsupp.single
      (ContinuousMap.const (StdSimp 0) b) 1)).comp (aug (StdSimp m))) (fun τ => ?_) c
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.toSpanSingleton_apply, coneOp, coneSimp, Finsupp.linearCombination_single, one_smul,
    sbdy_single, aug]
  rw [Fin.sum_univ_two]
  have huniq0 : ∀ x : StdSimp 0, x = stdVertex 0 0 := fun x => Subtype.ext (funext fun i => by
    rw [Fin.eq_zero i]; have := x.2.2; simpa [stdVertex] using this)
  congr 1
  · congr 1; ext x : 1; apply Subtype.ext; funext j
    rw [huniq0 x]
    have hf0 : (faceMap (0 : Fin 2) (stdVertex 0 0)).1 0 = 0 := by rw [faceMap_val_eq]; simp
    have hf1 : (faceMap (0 : Fin 2) (stdVertex 0 0)).1 1 = 1 := by
      rw [faceMap_val_eq]; simp [stdVertex]
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hf0, zero_mul, zero_add,
      sub_zero, one_mul, zero_ne_one, ↓reduceDIte]
    refine congr_fun (congr_arg Subtype.val (congr_arg τ (Subtype.ext (funext fun i => ?_)))) j
    rw [Fin.eq_zero i]; simpa [stdVertex] using hf1
  · congr 1; ext x : 1; apply Subtype.ext; funext j
    rw [huniq0 x]
    have hf0 : (faceMap (1 : Fin 2) (stdVertex 0 0)).1 0 = 1 := by
      rw [faceMap_val_eq]; simp [stdVertex]
    simp [hf0]

lemma sbdy_coneOp_succ {m : ℕ} (b : StdSimp m) (q : ℕ) (c : SC (q + 1) (StdSimp m)) :
    sbdy (q + 1) (StdSimp m) (coneOp b (q + 1) c) + coneOp b q (sbdy q (StdSimp m) c) = c := by
  refine sc_eq_on_single
    ((sbdy (q + 1) (StdSimp m)).comp (coneOp b (q + 1)) + (coneOp b q).comp (sbdy q (StdSimp m)))
    LinearMap.id (fun τ => ?_) c
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, sbdy_single, map_sum]
  have hadd_eq : ∀ g0 : C(StdSimp (q + 2), StdSimp m),
      coneOp b (q + 1) (Finsupp.single τ 1) = Finsupp.single g0 1 →
      g0.comp (faceMap 0) = τ →
      (∀ i : Fin (q + 2), g0.comp (faceMap i.succ) = coneSimp b (τ.comp (faceMap i))) →
      sbdy (q + 1) (StdSimp m) (coneOp b (q + 1) (Finsupp.single τ 1)) +
        ∑ i : Fin (q + 2), coneOp b q (Finsupp.single (τ.comp (faceMap i)) 1) =
        Finsupp.single τ 1 := fun g0 hg0 hf0 hfs => by
    rw [hg0, sbdy_single, Fin.sum_univ_succ, hf0, add_assoc]
    have hsum : (∑ i : Fin (q + 2), Finsupp.single (g0.comp (faceMap i.succ)) (1 : ZMod 2)) =
        ∑ i : Fin (q + 2), coneOp b q (Finsupp.single (τ.comp (faceMap i)) 1) :=
      Finset.sum_congr rfl fun i _ => by rw [hfs i, coneOp_single]
    rw [hsum, zmod2_add_self, add_zero]
  refine hadd_eq (coneSimp b τ) (coneOp_single b τ) ?_ (fun i => ?_)
  · ext x : 1; apply Subtype.ext; funext j
    have hf0 : (faceMap 0 x).1 0 = 0 := by rw [faceMap_val_eq]; simp
    have hfs : ∀ k : Fin (q + 2), (faceMap 0 x).1 k.succ = x.1 k := fun k => by
      rw [faceMap_val_eq]; simp
    simp only [ContinuousMap.comp_apply, coneSimp, ContinuousMap.coe_mk, hf0, zero_mul, zero_add,
      sub_zero, one_mul, zero_ne_one, ↓reduceDIte]
    refine congr_fun (congr_arg Subtype.val (congr_arg τ (Subtype.ext (funext fun k => ?_)))) j
    simp [hfs k]
  · ext x : 1; apply Subtype.ext; funext j
    have hf0 : (faceMap i.succ x).1 0 = x.1 0 := by rw [faceMap_val_eq]; simp
    simp only [ContinuousMap.comp_apply, coneSimp, ContinuousMap.coe_mk, hf0]
    congr 1; congr 1
    by_cases hx : x.1 0 = 1
    · simp [hx]
    · rw [dif_neg hx, dif_neg hx]
      refine congr_fun (congr_arg Subtype.val (congr_arg τ (Subtype.ext (funext fun k => ?_)))) j
      dsimp only
      rw [faceMap_val_eq i.succ x k.succ, faceMap_val_eq i _ k]
      by_cases h1 : k.1 < i.1
      · have h1' : k.succ.1 < i.succ.1 := Nat.succ_lt_succ h1
        rw [dif_pos h1', dif_pos h1]; rfl
      · have h1' : ¬ k.succ.1 < i.succ.1 := fun h => h1 (Nat.lt_of_succ_lt_succ h)
        rw [dif_neg h1', dif_neg h1]
        by_cases h2 : k.1 = i.1
        · have h2' : k.succ.1 = i.succ.1 := by simp [h2]
          rw [if_pos h2', if_pos h2, zero_div]
        · have h2' : ¬ k.succ.1 = i.succ.1 := by simp [h2]
          rw [if_neg h2', if_neg h2]
          exact congr_arg (fun a => x.1 a / (1 - x.1 0)) (Fin.ext (by simp; omega))

/-- Barycentric subdivision `sd q X : SC q X → SC q X` via universal model chain `sdId q`. -/
noncomputable def sdId : ∀ q : ℕ, SC q (StdSimp q)
  | 0 => Finsupp.single (ContinuousMap.id (StdSimp 0)) 1
  | q + 1 =>
      coneOp (barycenter (q + 1)) q
        (∑ i : Fin (q + 2), smap q (faceMap i) (sdId q))

noncomputable def sd (q : ℕ) (X : Type) [TopologicalSpace X] : SC q X →ₗ[ZMod 2] SC q X :=
  Finsupp.linearCombination (ZMod 2) fun σ => smap q σ (sdId q)

lemma sd_smap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : SC q X) :
    sd q Y (smap q f c) = smap q f (sd q X c) :=
  sc_eq_on_single ((sd q Y).comp (smap q f)) ((smap q f).comp (sd q X))
    (fun _ => by simp [sd, smap_single, smap_comp]) c

lemma sbdy_sd (q : ℕ) : ∀ {X : Type} [TopologicalSpace X] (c : SC (q + 1) X),
    sbdy q X (sd (q + 1) X c) = sd q X (sbdy q X c) := by
  induction q with
  | zero =>
      intro X _ c
      refine sc_eq_on_single ((sbdy 0 X).comp (sd 1 X)) ((sd 0 X).comp (sbdy 0 X)) (fun σ => ?_) c
      simp only [LinearMap.comp_apply, sd, Finsupp.linearCombination_single, one_smul]
      have hsd1 : sbdy 0 (StdSimp 1) (sdId 1) =
          ∑ i : Fin 2, smap 0 (faceMap i) (sdId 0) +
            (Finsupp.single (ContinuousMap.const (StdSimp 0) (barycenter 1)) 1 +
             Finsupp.single (ContinuousMap.const (StdSimp 0) (barycenter 1)) 1) := by
        simp only [sdId, map_sum, sbdy_coneOp_zero, smap_single, ContinuousMap.comp_id,
          aug, Finsupp.linearCombination_single, one_smul]
        rw [Fin.sum_univ_two, Fin.sum_univ_two]; abel
      have hcb0 : Finsupp.single (ContinuousMap.const (StdSimp 0) (barycenter 1)) (1 : ZMod 2) +
          Finsupp.single (ContinuousMap.const (StdSimp 0) (barycenter 1)) 1 = 0 :=
        zmod2_add_self _
      rw [hcb0, add_zero] at hsd1
      rw [sbdy_smap, hsd1, map_sum, sbdy_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← LinearMap.comp_apply, ← smap_comp]
      change _ = (Finsupp.linearCombination (ZMod 2) fun τ => smap 0 τ (sdId 0)) (Finsupp.single _ 1)
      rw [Finsupp.linearCombination_single, one_smul]
  | succ q ih =>
      intro X _ c
      have hbd : sbdy (q + 1) (StdSimp (q + 2)) (sdId (q + 2)) =
          ∑ i : Fin (q + 3), smap (q + 1) (faceMap i) (sdId (q + 1)) := by
        simp only [sdId]
        have hc := sbdy_coneOp_succ (barycenter (q + 2)) q
          (∑ i : Fin (q + 3), smap (q + 1) (faceMap i) (sdId (q + 1)))
        have hzero : sbdy q (StdSimp (q + 2))
            (∑ i : Fin (q + 3), smap (q + 1) (faceMap i) (sdId (q + 1))) = 0 := by
          have h1 : (∑ i : Fin (q + 3), smap (q + 1) (faceMap i) (sdId (q + 1))) =
              sd (q + 1) (StdSimp (q + 2))
                (sbdy (q + 1) (StdSimp (q + 2)) (Finsupp.single (ContinuousMap.id _) 1)) := by
            simp [sbdy_single, sd, map_sum]
          rw [h1, ih, sbdy_sbdy, map_zero]
        rwa [hzero, map_zero, add_zero] at hc
      refine sc_eq_on_single ((sbdy (q + 1) X).comp (sd (q + 2) X))
        ((sd (q + 1) X).comp (sbdy (q + 1) X)) (fun σ => ?_) c
      simp only [LinearMap.comp_apply]
      conv_lhs => rw [sd, Finsupp.linearCombination_single, one_smul]
      rw [sbdy_smap, hbd, map_sum, sbdy_single, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sd, Finsupp.linearCombination_single, one_smul]
      rw [← LinearMap.comp_apply, ← smap_comp]

/-- Universal chain homotopy `sdHId q : SC (q + 1) (StdSimp q)` between `id` and `sd`. -/
noncomputable def sdHId : ∀ q : ℕ, SC (q + 1) (StdSimp q)
  | 0 => 0
  | q + 1 =>
      coneOp (barycenter (q + 1)) (q + 1)
        (Finsupp.single (ContinuousMap.id (StdSimp (q + 1))) 1 + sdId (q + 1) +
          ∑ i : Fin (q + 2), smap (q + 1) (faceMap i) (sdHId q))

noncomputable def sdH (q : ℕ) (X : Type) [TopologicalSpace X] :
    SC q X →ₗ[ZMod 2] SC (q + 1) X :=
  Finsupp.linearCombination (ZMod 2) fun σ => smap (q + 1) σ (sdHId q)

lemma sdH_smap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : SC q X) :
    sdH q Y (smap q f c) = smap (q + 1) f (sdH q X c) :=
  sc_eq_on_single ((sdH q Y).comp (smap q f)) ((smap (q + 1) f).comp (sdH q X))
    (fun _ => by simp [sdH, smap_single, smap_comp]) c

lemma sbdy_sdH_zero {X : Type} [TopologicalSpace X] (c : SC 0 X) :
    sbdy 0 X (sdH 0 X c) = c + sd 0 X c :=
  sc_eq_on_single ((sbdy 0 X).comp (sdH 0 X)) (LinearMap.id + sd 0 X)
    (fun _ => by simp [sdH, sdHId, sd, sdId, smap_single, zmod2_add_self]) c

lemma sbdy_sdH_succ (q : ℕ) : ∀ {X : Type} [TopologicalSpace X] (c : SC (q + 1) X),
    sbdy (q + 1) X (sdH (q + 1) X c) + sdH q X (sbdy q X c) = c + sd (q + 1) X c := by
  induction q with
  | zero =>
      intro X _ c
      have hid : sbdy 1 (StdSimp 1) (sdHId 1) +
          (∑ i : Fin 2, smap 1 (faceMap i) (sdHId 0)) =
          Finsupp.single (ContinuousMap.id (StdSimp 1)) 1 + sdId 1 := by
        let W := Finsupp.single (ContinuousMap.id (StdSimp 1)) (1 : ZMod 2) +
          sdId 1 + ∑ i : Fin 2, smap 1 (faceMap i) (sdHId 0)
        have hc := sbdy_coneOp_succ (barycenter 1) 0 W
        have hW0 : sbdy 0 (StdSimp 1) W = 0 := by
          have hb_sd : sbdy 0 (StdSimp 1) (sdId 1) =
              sd 0 (StdSimp 1) (sbdy 0 (StdSimp 1) (Finsupp.single (ContinuousMap.id _) 1)) := by
            simpa [sd, smap_id] using sbdy_sd 0 (Finsupp.single (ContinuousMap.id (StdSimp 1)) 1)
          have hsd0 : ∀ u : SC 0 (StdSimp 1), sd 0 (StdSimp 1) u = u := fun u =>
            sc_eq_on_single (sd 0 (StdSimp 1)) LinearMap.id
              (fun _ => by simp [sd, sdId, smap_single]) u
          simp only [W, sdHId, map_zero, Finset.sum_const_zero, add_zero, map_add, hb_sd, hsd0,
            zmod2_add_self]
        change sbdy 1 (StdSimp 1) (coneOp (barycenter 1) 1 W) + _ = _
        rw [hW0, map_zero, add_zero] at hc
        rw [hc]; simp only [W, add_assoc, zmod2_add_self, add_zero]
      refine sc_eq_on_single ((sbdy 1 X).comp (sdH 1 X) + (sdH 0 X).comp (sbdy 0 X))
        (LinearMap.id + sd 1 X) (fun σ => ?_) c
      have happ := congr_arg (smap 1 σ) hid
      simp only [map_add, ← sbdy_smap, map_sum, smap_single, ContinuousMap.comp_id] at happ
      have hsum_eq : (∑ i : Fin 2, smap 1 σ (smap 1 (faceMap i) (sdHId 0))) =
          sdH 0 X (sbdy 0 X (Finsupp.single σ 1)) := by
        simp only [sbdy_single, map_sum, sdH, Finsupp.linearCombination_single, one_smul,
          ← LinearMap.comp_apply, ← smap_comp]
      rw [hsum_eq] at happ
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, sdH, sd,
        Finsupp.linearCombination_single, one_smul] using happ
  | succ q' ih =>
      intro X _ c
      let q := q' + 1
      have hid : sbdy (q + 1) (StdSimp (q + 1)) (sdHId (q + 1)) +
          (∑ i : Fin (q + 2), smap (q + 1) (faceMap i) (sdHId q)) =
          Finsupp.single (ContinuousMap.id (StdSimp (q + 1))) 1 + sdId (q + 1) := by
        let W := Finsupp.single (ContinuousMap.id (StdSimp (q + 1))) (1 : ZMod 2) +
          sdId (q + 1) + ∑ i : Fin (q + 2), smap (q + 1) (faceMap i) (sdHId q)
        have hc := sbdy_coneOp_succ (barycenter (q + 1)) q W
        have hW0 : sbdy q (StdSimp (q + 1)) W = 0 := by
          have hb_sd : sbdy q (StdSimp (q + 1)) (sdId (q + 1)) =
              sd q (StdSimp (q + 1)) (sbdy q (StdSimp (q + 1))
                (Finsupp.single (ContinuousMap.id _) 1)) := by
            simpa [sd, smap_id] using
              sbdy_sd q (Finsupp.single (ContinuousMap.id (StdSimp (q + 1))) 1)
          have hb_h : sbdy q (StdSimp (q + 1))
              (∑ i : Fin (q + 2), smap (q + 1) (faceMap i) (sdHId q)) =
              sbdy q (StdSimp (q + 1)) (Finsupp.single (ContinuousMap.id _) 1) +
              sd q (StdSimp (q + 1)) (sbdy q (StdSimp (q + 1))
                (Finsupp.single (ContinuousMap.id _) 1)) := by
            have hrec := ih (sbdy q (StdSimp (q + 1)) (Finsupp.single (ContinuousMap.id _) 1))
            have hterm1 : sdH q (StdSimp (q + 1))
                (sbdy q (StdSimp (q + 1)) (Finsupp.single (ContinuousMap.id _) 1)) =
                ∑ i : Fin (q + 2), smap (q + 1) (faceMap i) (sdHId q) := by
              simp [sbdy_single, sdH, map_sum]
            rw [sbdy_sbdy, map_zero, add_zero, hterm1] at hrec
            exact hrec
          simp only [W, map_add, hb_sd, hb_h, zmod2_add_self]
        change sbdy (q + 1) (StdSimp (q + 1)) (coneOp (barycenter (q + 1)) (q + 1) W) + _ = _
        rw [hW0, map_zero, add_zero] at hc
        rw [hc]; simp only [W, add_assoc, zmod2_add_self, add_zero]
      refine sc_eq_on_single
        ((sbdy (q + 1) X).comp (sdH (q + 1) X) + (sdH q X).comp (sbdy q X))
        (LinearMap.id + sd (q + 1) X) (fun σ => ?_) c
      have happ := congr_arg (smap (q + 1) σ) hid
      simp only [map_add, ← sbdy_smap, map_sum, smap_single, ContinuousMap.comp_id] at happ
      have hsum_eq : (∑ i : Fin (q + 2), smap (q + 1) σ (smap (q + 1) (faceMap i) (sdHId q))) =
          sdH q X (sbdy q X (Finsupp.single σ 1)) := by
        simp only [sbdy_single, map_sum, sdH, Finsupp.linearCombination_single, one_smul,
          ← LinearMap.comp_apply, ← smap_comp]
      rw [hsum_eq] at happ
      simpa only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, sdH, sd,
        Finsupp.linearCombination_single, one_smul] using happ

/-- Iterated subdivision mesh bound: every simplex in the support of `(sd q (StdSimp m))^[N] (affMap v)`
is affine with vertex pairwise distances `≤ ((q + 1) / (q + 2)) ^ N * M`. -/
lemma aff_mesh_bary {q m : ℕ} (v : Fin (q + 2) → StdSimp m) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ a b, dist (v a) (v b) ≤ M) (i : Fin (q + 2)) (a : Fin (q + 1)) :
    dist (affMap v (barycenter (q + 1))) (v (i.succAbove a)) ≤
      ((q : ℝ) + 1) / ((q : ℝ) + 2) * M := by
  let b0 := i.succAbove a
  rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]
  intro j
  simp only [affMap, ContinuousMap.coe_mk, barycenter, Real.dist_eq]
  have hsum1 : ∑ _k : Fin (q + 2), (1 / (((q : ℝ) + 1) + 1)) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_ofNat]
    have : (0 : ℝ) < (q : ℝ) + 2 := by positivity
    field_simp; ring
  have hrewrite : (∑ k : Fin (q + 2), 1 / ((↑(q + 1) : ℝ) + 1) * (v k).1 j) - (v b0).1 j =
      ∑ k : Fin (q + 2), (1 / (((q : ℝ) + 1) + 1)) * ((v k).1 j - (v b0).1 j) := by
    simp_rw [Nat.cast_add, Nat.cast_one, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsum1, one_mul]
  rw [hrewrite]
  calc |∑ k : Fin (q + 2), 1 / ((q : ℝ) + 1 + 1) * ((v k).1 j - (v b0).1 j)|
      ≤ ∑ k ∈ Finset.univ.erase b0, |1 / ((q : ℝ) + 1 + 1) * ((v k).1 j - (v b0).1 j)| := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b0)]
        simp only [sub_self, mul_zero, zero_add]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.univ.erase b0, (1 / ((q : ℝ) + 1 + 1)) * M := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left
          ((dist_le_pi_dist (v k).1 (v b0).1 j).trans (hv k b0)) (by positivity)
    _ = ((q : ℝ) + 1) / ((q : ℝ) + 2) * M := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ b0),
          Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one]
        ring

lemma affMap_diam {q m : ℕ} (v : Fin (q + 1) → StdSimp m) {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ a b, dist (v a) (v b) ≤ M) (x y : StdSimp q) :
    dist (affMap v x) (affMap v y) ≤ M := by
  have hpt : ∀ (z : StdSimp q) (w : StdSimp m),
      (∀ a, dist (v a) w ≤ M) → dist (affMap v z) w ≤ M := fun z w hw => by
    rw [Subtype.dist_eq, dist_pi_le_iff hM]; intro j
    simp only [affMap, ContinuousMap.coe_mk, Real.dist_eq]
    have hrw : (∑ a, z.1 a * (v a).1 j) - w.1 j = ∑ a, z.1 a * ((v a).1 j - w.1 j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, z.2.2, one_mul]
    rw [hrw]
    calc |∑ a, z.1 a * ((v a).1 j - w.1 j)|
        ≤ ∑ a, z.1 a * |(v a).1 j - w.1 j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => by
            rw [abs_mul, abs_of_nonneg (z.2.1 a)])
      _ ≤ ∑ a, z.1 a * M := Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left ((dist_le_pi_dist (v a).1 w.1 j).trans (hw a)) (z.2.1 a)
      _ = M := by rw [← Finset.sum_mul, z.2.2, one_mul]
  exact hpt x (affMap v y) fun a => by
    rw [dist_comm]; exact hpt y (v a) fun b => hv b a

lemma mem_support_of_sum {α ι : Type} {s : Finset ι} {f : ι → (α →₀ ZMod 2)} {a : α}
    (ha : a ∈ (∑ i ∈ s, f i).support) : ∃ i ∈ s, a ∈ (f i).support := by
  by_contra hno
  have hall : ∀ i ∈ s, f i a = 0 := fun i hi =>
    Finsupp.notMem_support_iff.mp fun h => hno ⟨i, hi, h⟩
  have h0 : (∑ i ∈ s, f i) a = 0 := by
    rw [Finsupp.finsetSum_apply]; exact Finset.sum_eq_zero hall
  exact Finsupp.mem_support_iff.mp ha h0

lemma finsupp_expand {α : Type} (d : α →₀ ZMod 2) :
    d = ∑ ρ ∈ d.support, d ρ • Finsupp.single ρ 1 := by
  classical
  ext a
  rw [Finsupp.finsetSum_apply]
  by_cases ha : a ∈ d.support
  · rw [Finset.sum_eq_single a
      (fun b _ hb => by simp [Finsupp.single_eq_of_ne (Ne.symm hb)])
      (fun h => absurd ha h)]
    simp
  · rw [Finset.sum_eq_zero fun b hb => by
      have hne : b ≠ a := fun e => ha (e ▸ hb)
      simp [Finsupp.single_eq_of_ne (Ne.symm hne)]]
    exact Finsupp.notMem_support_iff.mp ha

lemma sd_aff_supp : ∀ (q m : ℕ) (v : Fin (q + 1) → StdSimp m) {M : ℝ}, 0 ≤ M →
    (∀ a b, dist (v a) (v b) ≤ M) →
    ∀ τ ∈ (sdId q).support,
      ∃ u : Fin (q + 1) → StdSimp q, τ = affMap u ∧
        ∀ a b, dist (affMap v (u a)) (affMap v (u b)) ≤
          (((q : ℝ) / ((q : ℝ) + 1)) * M)
  | 0, _, _, _, _, _, τ, hτ => by
      simp only [sdId] at hτ
      have hτeq := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      refine ⟨stdVertex 0, hτeq.trans (affMap_id 0).symm, fun a b => ?_⟩
      rw [Fin.eq_zero a, Fin.eq_zero b, dist_self]; simp
  | q + 1, m, v, M, hM, hv, τ, hτ => by
      simp only [sdId, map_sum] at hτ
      obtain ⟨i, _, hi⟩ := mem_support_of_sum hτ
      rw [finsupp_expand (sdId q), map_sum, map_sum] at hi
      obtain ⟨ρ, hρ, hρi⟩ := mem_support_of_sum hi
      rw [map_smul, map_smul, smap_single] at hρi
      have hρi' := Finsupp.support_smul hρi
      obtain ⟨u, rfl, hdu⟩ := sd_aff_supp q m (v ∘ i.succAbove) hM
        (fun a b => hv _ _) ρ hρ
      have hcomp_eq : (faceMap i).comp (affMap u) = affMap (fun k => faceMap i (u k)) :=
        affMap_comp _ u
      rw [hcomp_eq, coneOp_aff] at hρi'
      have hτeq := Finset.mem_singleton.mp (Finsupp.support_single_subset hρi')
      let u' : Fin (q + 2) → StdSimp (q + 1) :=
        Fin.cons (barycenter (q + 1)) (fun k => faceMap i (u k))
      refine ⟨u', hτeq, fun a b => ?_⟩
      have hrat : (q : ℝ) / ((q : ℝ) + 1) ≤ ((q : ℝ) + 1) / ((q : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hface_eq : ∀ k : Fin (q + 1),
          affMap v (faceMap i (u k)) = affMap (v ∘ i.succAbove) (u k) := fun k => by
        rw [← ContinuousMap.comp_apply, faceMap_comp_aff]
      have hbary_le : ∀ k : Fin (q + 1),
          dist (affMap v (barycenter (q + 1))) (affMap v (faceMap i (u k))) ≤
            ((q : ℝ) + 1) / ((q : ℝ) + 2) * M := fun k => by
        rw [hface_eq k, dist_comm]
        have hstep : ∀ c : Fin (q + 1),
            dist ((v ∘ i.succAbove) c) (affMap v (barycenter (q + 1))) ≤
              ((q : ℝ) + 1) / ((q : ℝ) + 2) * M := fun c => by
          rw [dist_comm]; exact aff_mesh_bary v hM hv i c
        -- Convex combination of points in closedBall(bary, R) stays in closedBall(bary, R):
        rw [Subtype.dist_eq, dist_pi_le_iff (by positivity)]; intro j
        simp only [affMap, ContinuousMap.coe_mk, Real.dist_eq]
        have hrw : (∑ c, (u k).1 c * (v (i.succAbove c)).1 j) -
            (∑ r, (barycenter (q + 1)).1 r * (v r).1 j) =
            ∑ c, (u k).1 c * ((v (i.succAbove c)).1 j -
              (affMap v (barycenter (q + 1))).1 j) := by
          simp only [affMap, ContinuousMap.coe_mk, mul_sub, Finset.sum_sub_distrib,
            ← Finset.sum_mul, (u k).2.2, one_mul]
        dsimp only [Function.comp_def]
        rw [hrw]
        calc |∑ c, (u k).1 c * ((v (i.succAbove c)).1 j - (affMap v (barycenter (q + 1))).1 j)|
            ≤ ∑ c, (u k).1 c * ((q : ℝ) + 1) / ((q : ℝ) + 2) * M :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => by
                rw [abs_mul, abs_of_nonneg ((u k).2.1 c), mul_div_assoc, mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  ((dist_le_pi_dist _ _ j).trans (hstep c)) ((u k).2.1 c))
          _ = ((q : ℝ) + 1) / ((q : ℝ) + 2) * M := by
              simp_rw [mul_div_assoc, mul_assoc, ← Finset.sum_mul, (u k).2.2, one_mul]
      simp only [Nat.cast_add, Nat.cast_one, show (q : ℝ) + 1 + 1 = (q : ℝ) + 2 by ring]
      refine Fin.cases ?_ (fun a' => ?_) a <;> refine Fin.cases ?_ (fun b' => ?_) b
      · simp [u']; positivity
      · exact hbary_le b'
      · rw [dist_comm]; exact hbary_le a'
      · simp only [u', Fin.cons_succ, hface_eq]
        exact (hdu a' b').trans (mul_le_mul_of_nonneg_right hrat hM)

lemma sd_iter_supp (q : ℕ) : ∀ (N : ℕ) (τ : C(StdSimp q, StdSimp q)),
    τ ∈ ((sd q (StdSimp q))^[N] (Finsupp.single (ContinuousMap.id (StdSimp q)) 1)).support →
    ∃ v : Fin (q + 1) → StdSimp q, τ = affMap v ∧
      ∀ a b, dist (v a) (v b) ≤ (((q : ℝ) / ((q : ℝ) + 1)) ^ N)
  | 0, τ, hτ => by
      simp only [Function.iterate_zero, id_eq] at hτ
      have hτeq := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
      refine ⟨stdVertex q, hτeq.trans (affMap_id q).symm, fun a b => ?_⟩
      simp only [pow_zero]
      rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]; intro j
      rw [Real.dist_eq, abs_le]
      have h1 := (stdVertex q a).2.1 j; have h2 := stdSimp_le_one (stdVertex q a) j
      have h3 := (stdVertex q b).2.1 j; have h4 := stdSimp_le_one (stdVertex q b) j
      constructor <;> linarith
  | N + 1, τ, hτ => by
      rw [Function.iterate_succ_apply'] at hτ
      set c := (sd q (StdSimp q))^[N] (Finsupp.single (ContinuousMap.id (StdSimp q)) 1)
      rw [finsupp_expand c, map_sum] at hτ
      obtain ⟨ρ, hρ, hρi⟩ := mem_support_of_sum hτ
      rw [map_smul] at hρi
      have hρi' := Finsupp.support_smul hρi
      obtain ⟨v, rfl, hv⟩ := sd_iter_supp q N ρ hρ
      simp only [sd, Finsupp.linearCombination_single, one_smul] at hρi'
      rw [finsupp_expand (sdId q), map_sum] at hρi'
      obtain ⟨η, hη, hηi⟩ := mem_support_of_sum hρi'
      rw [map_smul, smap_single] at hηi
      obtain ⟨u, rfl, hu⟩ := sd_aff_supp q q v (by positivity) hv η hη
      rw [affMap_comp] at hηi
      have hτeq := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hηi))
      exact ⟨fun k => affMap v (u k), hτeq, fun a b => by
        rw [pow_succ']; exact (hu a b)⟩

lemma sd_iter_small {q : ℕ} {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) (c : SC q X) :
    ∃ N : ℕ, ∀ τ ∈ ((sd q X)^[N] c).support, range τ ⊆ U₁ ∨ range τ ⊆ U₂ := by
  have hsingle : ∀ σ : C(StdSimp q, X), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ τ ∈ ((sd q X)^[N] (Finsupp.single σ 1)).support, range τ ⊆ U₁ ∨ range τ ⊆ U₂ := fun σ => by
    have hV₁ : IsOpen (σ ⁻¹' U₁) := hU₁.preimage σ.continuous
    have hV₂ : IsOpen (σ ⁻¹' U₂) := hU₂.preimage σ.continuous
    have hdelta : ∃ δ > (0 : ℝ), ∀ x : StdSimp q,
        Metric.ball x δ ⊆ σ ⁻¹' U₁ ∨ Metric.ball x δ ⊆ σ ⁻¹' U₂ := by
      by_contra hno; push Not at hno
      choose xn hxn using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨x₀, _, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (xn n)
      have hx₀ : x₀ ∈ σ ⁻¹' U₁ ∪ σ ⁻¹' U₂ := by
        change σ x₀ ∈ U₁ ∪ U₂; rw [hcov]; trivial
      have hcase : ∀ V : Set (StdSimp q), IsOpen V → x₀ ∈ V →
          (∀ n, ¬ Metric.ball (xn n) (1 / ((n : ℝ) + 1)) ⊆ V) → False := fun V hVo hxV hall => by
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hVo x₀ hxV
        obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hlim (r / 2) (half_pos hr)
        obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 / r)
        let K := max K₁ K₂
        have hd1 : dist (xn (φ K)) x₀ < r / 2 := hK₁ K (le_max_left _ _)
        have hφK : K ≤ φ K := hφ.id_le K
        have hd2 : 1 / ((φ K : ℝ) + 1) < r / 2 := by
          rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
          have h1 : (2 : ℝ) / r < (K : ℝ) :=
            lt_of_lt_of_le hK₂ (Nat.cast_le.mpr (le_max_right K₁ K₂))
          have h2 : 2 < (K : ℝ) * r := (div_lt_iff₀ hr).mp h1
          have h3 : (K : ℝ) ≤ (φ K : ℝ) := Nat.cast_le.mpr hφK
          nlinarith
        exact hall (φ K) fun y hy => hball (calc
          dist y x₀ ≤ dist y (xn (φ K)) + dist (xn (φ K)) x₀ := dist_triangle _ _ _
          _ < 1 / ((φ K : ℝ) + 1) + r / 2 := add_lt_add hy hd1
          _ < r / 2 + r / 2 := add_lt_add_left hd2 _
          _ = r := add_halves r)
      rcases hx₀ with h1 | h2
      · exact hcase _ hV₁ h1 fun n => (hxn n).1
      · exact hcase _ hV₂ h2 fun n => (hxn n).2
    obtain ⟨δ, hδ, hleb⟩ := hdelta
    have hrlt : (q : ℝ) / ((q : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith)
    have hrnn : 0 ≤ (q : ℝ) / ((q : ℝ) + 1) := by positivity
    obtain ⟨N₀, hN₀⟩ := exists_pow_lt_of_lt_one hδ hrlt
    refine ⟨N₀, fun N hN τ hτ => ?_⟩
    have hnat : ∀ k, (sd q X)^[k] (Finsupp.single σ 1) =
        smap q σ ((sd q (StdSimp q))^[k] (Finsupp.single (ContinuousMap.id _) 1)) := fun k => by
      induction k with
      | zero => simp [smap_single]
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sd_smap]
    rw [hnat N] at hτ
    set e := (sd q (StdSimp q))^[N] (Finsupp.single (ContinuousMap.id _) 1)
    rw [finsupp_expand e, map_sum] at hτ
    obtain ⟨ρ, hρ, hρi⟩ := mem_support_of_sum hτ
    rw [map_smul, smap_single] at hρi
    have hτeq := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hρi))
    subst hτeq
    obtain ⟨v, rfl, hv⟩ := sd_iter_supp q N ρ hρ
    have hltδ : ((q : ℝ) / ((q : ℝ) + 1)) ^ N < δ :=
      lt_of_le_of_lt (pow_le_pow_of_le_one hrnn hrlt.le hN) hN₀
    have hsub : range (affMap v) ⊆ Metric.ball (v 0) δ := by
      rintro _ ⟨x, rfl⟩
      rw [Metric.mem_ball]
      have hdx : dist (affMap v x) (affMap v (stdVertex q 0)) ≤ ((q : ℝ) / ((q : ℝ) + 1)) ^ N :=
        affMap_diam v (pow_nonneg hrnn N) hv x (stdVertex q 0)
      have hv0 : affMap v (stdVertex q 0) = v 0 := by
        apply Subtype.ext; funext j; simp [affMap, stdVertex, Pi.single_apply]
      rw [hv0] at hdx
      exact lt_of_le_of_lt hdx hltδ
    rcases hleb (v 0) with h1 | h2
    · left; rintro _ ⟨x, rfl⟩; exact h1 (hsub ⟨x, rfl⟩)
    · right; rintro _ ⟨x, rfl⟩; exact h2 (hsub ⟨x, rfl⟩)
  choose Nσ hNσ using hsingle
  refine ⟨c.support.sup Nσ, fun τ hτ => ?_⟩
  have hlin : ∀ k, (sd q X)^[k] c = ∑ σ ∈ c.support, c σ • (sd q X)^[k] (Finsupp.single σ 1) :=
    fun k => by
      induction k with
      | zero => exact finsupp_expand c
      | succ k ih =>
          rw [Function.iterate_succ_apply', ih, map_sum]
          refine Finset.sum_congr rfl fun σ _ => by
            rw [map_smul, Function.iterate_succ_apply']
  rw [hlin] at hτ
  obtain ⟨σ, hσ, hστ⟩ := mem_support_of_sum hτ
  exact hNσ σ _ (Finset.le_sup hσ) τ (Finsupp.support_smul hστ)

/-! #### Singular `𝔽₂`-Homology, Mayer–Vietoris, Relative Excision, and Local Obstruction -/

noncomputable def sbdy' (q : ℕ) (X : Type) [TopologicalSpace X] :
    SC q X →ₗ[ZMod 2] SC (q - 1) X :=
  match q with
  | 0 => 0
  | q + 1 => sbdy q X

lemma sbdy'_comp_sbdy (q : ℕ) (X : Type) [TopologicalSpace X] :
    (sbdy' q X).comp (sbdy q X) = 0 := by
  cases q with
  | zero => rfl
  | succ q => exact sbdy_comp_sbdy q X

lemma sbdy'_smap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : SC q X) :
    sbdy' q Y (smap q f c) = smap (q - 1) f (sbdy' q X c) := by
  cases q with
  | zero => simp [sbdy']
  | succ q => exact sbdy_smap q f c

lemma sbdy'_sd (q : ℕ) (X : Type) [TopologicalSpace X] (c : SC q X) :
    sbdy' q X (sd q X c) = sd (q - 1) X (sbdy' q X c) := by
  cases q with
  | zero => simp [sbdy']
  | succ q => exact sbdy_sd q c

lemma sbdy'_sd_iter (q : ℕ) (X : Type) [TopologicalSpace X] (N : ℕ) (c : SC q X) :
    sbdy' q X ((sd q X)^[N] c) = (sd (q - 1) X)^[N] (sbdy' q X c) := by
  induction N with
  | zero => rfl
  | succ N ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', sbdy'_sd, ih]

lemma sbdy_sd_iter (q : ℕ) (X : Type) [TopologicalSpace X] (N : ℕ) (c : SC (q + 1) X) :
    sbdy q X ((sd (q + 1) X)^[N] c) = (sd q X)^[N] (sbdy q X c) :=
  sbdy'_sd_iter (q + 1) X N c

lemma sd_iter_smap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (N : ℕ) (c : SC q X) :
    (sd q Y)^[N] (smap q f c) = smap q f ((sd q X)^[N] c) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, sd_smap]

lemma sd_iter_add (q : ℕ) (X : Type) [TopologicalSpace X] (N : ℕ) (a b : SC q X) :
    (sd q X)^[N] (a + b) = (sd q X)^[N] a + (sd q X)^[N] b := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [Function.iterate_succ_apply', ih, map_add]

noncomputable def sdHIter (q : ℕ) (X : Type) [TopologicalSpace X] :
    ℕ → (SC q X →ₗ[ZMod 2] SC (q + 1) X)
  | 0 => 0
  | N + 1 => sdHIter q X N + (sdH q X).comp ((sd q X) ^ N)

lemma sdHIter_smap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (N : ℕ) (c : SC q X) :
    sdHIter q Y N (smap q f c) = smap (q + 1) f (sdHIter q X N c) := by
  induction N with
  | zero => simp [sdHIter]
  | succ N ih =>
      simp only [sdHIter, LinearMap.add_apply, LinearMap.comp_apply, Module.End.pow_apply,
        ih, sd_iter_smap, sdH_smap, map_add]

lemma sbdy_sdHIter_zero {X : Type} [TopologicalSpace X] (N : ℕ) (c : SC 0 X) :
    sbdy 0 X (sdHIter 0 X N c) = c + (sd 0 X)^[N] c := by
  induction N with
  | zero => simp [sdHIter, zmod2_add_self]
  | succ N ih =>
      simp only [sdHIter, LinearMap.add_apply, LinearMap.comp_apply, Module.End.pow_apply,
        map_add, ih, sbdy_sdH_zero]
      rw [Function.iterate_succ_apply']
      set u : SC 0 X := (sd 0 X)^[N] c
      set v : SC 0 X := sd 0 X u
      calc (c + u) + (u + v) = c + (u + u) + v := by abel
        _ = c + v := by rw [zmod2_add_self, add_zero]

lemma sbdy_sdHIter_succ (q : ℕ) {X : Type} [TopologicalSpace X] (N : ℕ) (c : SC (q + 1) X) :
    sbdy (q + 1) X (sdHIter (q + 1) X N c) + sdHIter q X N (sbdy q X c) =
      c + (sd (q + 1) X)^[N] c := by
  induction N with
  | zero => simp [sdHIter, zmod2_add_self]
  | succ N ih =>
      simp only [sdHIter, LinearMap.add_apply, LinearMap.comp_apply, Module.End.pow_apply,
        map_add, ← sbdy_sd_iter]
      have hstep := sbdy_sdH_succ q ((sd (q + 1) X)^[N] c)
      set u : SC (q + 1) X := (sd (q + 1) X)^[N] c
      set v : SC (q + 1) X := sd (q + 1) X u
      calc (sbdy (q + 1) X (sdHIter (q + 1) X N c) + sbdy (q + 1) X (sdH (q + 1) X u)) +
            (sdHIter q X N (sbdy q X c) + sdH q X (sbdy q X u))
          = (sbdy (q + 1) X (sdHIter (q + 1) X N c) + sdHIter q X N (sbdy q X c)) +
            (sbdy (q + 1) X (sdH (q + 1) X u) + sdH q X (sbdy q X u)) := by abel
        _ = (c + u) + (u + v) := by rw [ih, hstep]
        _ = c + (u + u) + v := by abel
        _ = c + (sd (q + 1) X)^[N + 1] c := by
            rw [zmod2_add_self, add_zero, Function.iterate_succ_apply']

lemma sbdy_sdHIter_cycle (q : ℕ) {X : Type} [TopologicalSpace X] (N : ℕ)
    {c : SC q X} (hc : sbdy' q X c = 0) :
    sbdy q X (sdHIter q X N c) = c + (sd q X)^[N] c := by
  cases q with
  | zero => exact sbdy_sdHIter_zero N c
  | succ q =>
      have h := sbdy_sdHIter_succ q N c
      simp only [sbdy'] at hc
      rwa [hc, map_zero, add_zero] at h

/-- Singular `q`-cycles, `q`-boundaries, and `q`-th singular `𝔽₂`-homology `SH q X`. -/
noncomputable def SCyc (q : ℕ) (X : Type) [TopologicalSpace X] : Submodule (ZMod 2) (SC q X) :=
  LinearMap.ker (sbdy' q X)

noncomputable def SBdy (q : ℕ) (X : Type) [TopologicalSpace X] : Submodule (ZMod 2) (SC q X) :=
  LinearMap.range (sbdy q X)

lemma sbdy_mem_sCyc {q : ℕ} {X : Type} [TopologicalSpace X] (d : SC (q + 1) X) :
    sbdy q X d ∈ SCyc q X :=
  LinearMap.congr_fun (sbdy'_comp_sbdy q X) d

noncomputable def SBdyIn (q : ℕ) (X : Type) [TopologicalSpace X] :
    Submodule (ZMod 2) ↥(SCyc q X) where
  carrier := {z | z.1 ∈ SBdy q X}
  add_mem' ha hb := (SBdy q X).add_mem ha hb
  zero_mem' := (SBdy q X).zero_mem
  smul_mem' r z hz := by
    fin_cases r
    · change ((0 : ZMod 2) • z).1 ∈ SBdy q X; rw [zero_smul]; exact (SBdy q X).zero_mem
    · change ((1 : ZMod 2) • z).1 ∈ SBdy q X; rw [one_smul]; exact hz

noncomputable abbrev SH (q : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  ↥(SCyc q X) ⧸ SBdyIn q X

noncomputable def shMk {q : ℕ} {X : Type} [TopologicalSpace X]
    (c : SC q X) (hc : sbdy' q X c = 0) : SH q X :=
  Submodule.Quotient.mk ⟨c, hc⟩

lemma shMk_eq_zero_iff {q : ℕ} {X : Type} [TopologicalSpace X]
    (c : SC q X) (hc : sbdy' q X c = 0) :
    shMk c hc = 0 ↔ ∃ d : SC (q + 1) X, sbdy q X d = c := by
  exact Submodule.Quotient.mk_eq_zero (SBdyIn q X)

lemma shMk_add {q : ℕ} {X : Type} [TopologicalSpace X]
    (c₁ : SC q X) (h₁ : sbdy' q X c₁ = 0) (c₂ : SC q X) (h₂ : sbdy' q X c₂ = 0) :
    shMk c₁ h₁ + shMk c₂ h₂ = shMk (c₁ + c₂) (by simp [h₁, h₂]) :=
  rfl

lemma shMk_eq_iff {q : ℕ} {X : Type} [TopologicalSpace X]
    (c₁ : SC q X) (h₁ : sbdy' q X c₁ = 0) (c₂ : SC q X) (h₂ : sbdy' q X c₂ = 0) :
    shMk c₁ h₁ = shMk c₂ h₂ ↔ ∃ d : SC (q + 1) X, sbdy q X d = c₁ + c₂ := by
  rw [← sub_eq_zero, zmod2_sub_eq_add, shMk_add, shMk_eq_zero_iff]

noncomputable def shMap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) : SH q X →ₗ[ZMod 2] SH q Y :=
  Submodule.mapQ _ _
    ((smap q f).restrict fun c (hc : sbdy' q X c = 0) => by
      change sbdy' q Y (smap q f c) = 0; rw [sbdy'_smap, hc, map_zero])
    (by
      rintro ⟨c, hc⟩ ⟨d, rfl⟩
      exact ⟨smap (q + 1) f d, sbdy_smap q f d⟩)

lemma shMap_mk (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (c : SC q X) (hc : sbdy' q X c = 0) :
    shMap q f (shMk c hc) = shMk (smap q f c) (by rw [sbdy'_smap, hc, map_zero]) :=
  rfl

lemma shMap_id (q : ℕ) (X : Type) [TopologicalSpace X] :
    shMap q (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext; rintro ⟨⟨c, hc⟩⟩
  refine (shMap_mk q (ContinuousMap.id X) c hc).trans ?_
  congr 1; exact LinearMap.congr_fun (smap_id q X) c

lemma shMap_comp (q : ℕ) {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (g : C(Y, Z)) (f : C(X, Y)) :
    shMap q (g.comp f) = (shMap q g).comp (shMap q f) := by
  apply LinearMap.ext; rintro ⟨⟨c, hc⟩⟩
  change shMap q (g.comp f) (shMk c hc) = shMap q g (shMap q f (shMk c hc))
  rw [shMap_mk q (g.comp f) c hc, shMap_mk q f c hc, shMap_mk q g (smap q f c)]
  congr 1; exact LinearMap.congr_fun (smap_comp q g f) c

lemma shMap_eq_of_homotopy (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : C(ℝ × X, Y))
    (h0 : ∀ x, H (0, x) = f x) (h1 : ∀ x, H (1, x) = g x) :
    shMap q f = shMap q g := by
  have hf : H.comp (ContinuousMap.prodMk (ContinuousMap.const X 0) (ContinuousMap.id X)) = f := by
    ext x; exact h0 x
  have hg : H.comp (ContinuousMap.prodMk (ContinuousMap.const X 1) (ContinuousMap.id X)) = g := by
    ext x; exact h1 x
  apply LinearMap.ext; rintro ⟨⟨c, hc⟩⟩
  change shMap q f (shMk c hc) = shMap q g (shMk c hc)
  rw [shMap_mk q f c hc, shMap_mk q g c hc]
  refine (shMk_eq_iff _ _ _ _).mpr ⟨prism H q c, ?_⟩
  cases q with
  | zero => rw [sbdy_prism_zero, hf, hg]
  | succ q =>
      have hp := sbdy_prism_succ H q c
      have hc' : sbdy q X c = 0 := hc
      rwa [hc', map_zero, add_zero, hf, hg] at hp

noncomputable def shEquivOfHE (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X))
    (H₁ : C(ℝ × X, X)) (h10 : ∀ x, H₁ (0, x) = g (f x)) (h11 : ∀ x, H₁ (1, x) = x)
    (H₂ : C(ℝ × Y, Y)) (h20 : ∀ y, H₂ (0, y) = f (g y)) (h21 : ∀ y, H₂ (1, y) = y) :
    SH q X ≃ₗ[ZMod 2] SH q Y :=
  LinearEquiv.ofLinearMap (shMap q f) (shMap q g)
    (by rw [← shMap_comp, shMap_eq_of_homotopy q H₂ (g := ContinuousMap.id Y) h20 h21, shMap_id])
    (by rw [← shMap_comp, shMap_eq_of_homotopy q H₁ (g := ContinuousMap.id X) h10 h11, shMap_id])

lemma isContr_punit_sh_succ (q : ℕ) : Subsingleton (SH (q + 1) PUnit) := by
  refine Subsingleton.intro fun a b => ?_
  suffices ∀ u : SH (q + 1) PUnit, u = 0 by rw [this a, this b]
  rintro ⟨⟨c, hc⟩⟩
  let σ0 : ∀ k, C(StdSimp k, PUnit) := fun k => ContinuousMap.const _ PUnit.unit
  have huniq : ∀ (k : ℕ) (σ : C(StdSimp k, PUnit)), σ = σ0 k := fun k σ => by ext x
  have hc_eq : c = c (σ0 (q + 1)) • Finsupp.single (σ0 (q + 1)) 1 := by
    ext σ; rw [huniq _ σ]; simp
  have hbd_single : ∀ k : ℕ, sbdy k PUnit (Finsupp.single (σ0 (k + 1)) 1) =
      ((k + 2 : ℕ) : ZMod 2) • Finsupp.single (σ0 k) 1 := fun k => by
    rw [sbdy_single]
    have : ∀ i : Fin (k + 2), (σ0 (k + 1)).comp (faceMap i) = σ0 k := fun _ => huniq _ _
    simp [this]
  refine (shMk_eq_zero_iff (q := q + 1) c hc).mpr ?_
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨c (σ0 (m + m + 1)) • Finsupp.single (σ0 (m + m + 2)) 1, ?_⟩
    have hmod : ((m + m + 1 + 2 : ℕ) : ZMod 2) = 1 := by
      rw [show m + m + 1 + 2 = 2 * (m + 1) + 1 by omega]
      simp [show (2 : ZMod 2) = 0 from rfl]
    rw [map_smul, hbd_single, hmod, one_smul, ← hc_eq]
  · have hc' : sbdy (2 * m + 1) PUnit c = 0 := hc
    rw [hc_eq, map_smul, hbd_single] at hc'
    have hmod : ((2 * m + 1 + 2 : ℕ) : ZMod 2) = 1 := by
      rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega]
      simp [show (2 : ZMod 2) = 0 from rfl]
    rw [hmod, one_smul] at hc'
    have hcoeff : c (σ0 (2 * m + 1 + 1)) = 0 := by
      have hbd0 : sbdy (2 * m + 1) PUnit c = 0 := hc
      rw [hc_eq, map_smul, hbd_single, hmod, one_smul] at hbd0
      simpa using Finsupp.ext_iff.mp hbd0 (σ0 (2 * m + 1)) -- REPLc' (σ0 (2 * m + 1))
    exact ⟨0, by rw [map_zero, hc_eq, hcoeff, zero_smul]⟩

noncomputable def punit_sh_zero_equiv : SH 0 PUnit ≃ₗ[ZMod 2] ZMod 2 := by
  let σ0 : C(StdSimp 0, PUnit) := ContinuousMap.const _ PUnit.unit
  have huniq : ∀ σ : C(StdSimp 0, PUnit), σ = σ0 := fun σ => by ext x
  refine LinearEquiv.ofLinearMap
    (Submodule.liftQ _ ((aug PUnit).comp (SCyc 0 PUnit).subtype) (by
      rintro ⟨c, _⟩ ⟨d, rfl⟩; exact aug_sbdy d))
    (LinearMap.toSpanSingleton (ZMod 2) (SH 0 PUnit) (shMk (Finsupp.single σ0 1) rfl))
    (LinearMap.ext_ring (by simp [shMk, aug]))
    (by
      apply LinearMap.ext; rintro ⟨⟨c, hc⟩⟩
      have hc_eq : c = aug PUnit c • Finsupp.single σ0 1 := by
        have h1 : c = c σ0 • Finsupp.single σ0 1 := by ext σ; rw [huniq σ]; simp
        have h2 : aug PUnit c = c σ0 := by conv_lhs => rw [h1]; simp [aug]
        rw [h2, ← h1]
      change aug PUnit c • shMk (Finsupp.single σ0 1) rfl = shMk c hc
      apply (Submodule.Quotient.eq _).mpr
      change aug PUnit c • Finsupp.single σ0 1 - c ∈ SBdy 0 PUnit
      rw [sub_eq_zero.mpr hc_eq.symm]; exact Submodule.zero_mem _)

def IsContr (X : Type) [TopologicalSpace X] : Prop :=
  ∃ (x₀ : X) (H : C(ℝ × X, X)), (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = x₀)

noncomputable def shContrEquivPUnit (q : ℕ) {X : Type} [TopologicalSpace X] (hX : IsContr X) :
    SH q X ≃ₗ[ZMod 2] SH q PUnit := by
  let x₀ := Classical.choose hX
  let H := Classical.choose (Classical.choose_spec hX)
  have h0 : ∀ x, H (0, x) = x := (Classical.choose_spec (Classical.choose_spec hX)).1
  have h1 : ∀ x, H (1, x) = x₀ := (Classical.choose_spec (Classical.choose_spec hX)).2
  exact shEquivOfHE q (ContinuousMap.const X PUnit.unit) (ContinuousMap.const PUnit x₀)
    (H.comp (ContinuousMap.prodMap (ContinuousMap.mk (fun t : ℝ => 1 - t)
      (continuous_const.sub continuous_id)) (ContinuousMap.id X)))
    (fun x => by simp [h1 x]) (fun x => by simp [h0 x])
    (ContinuousMap.const _ PUnit.unit) (fun _ => rfl) (fun _ => rfl)

lemma sh_contr_succ (q : ℕ) {X : Type} [TopologicalSpace X] (hX : IsContr X) :
    Subsingleton (SH (q + 1) X) :=
  (shContrEquivPUnit (q + 1) hX).toEquiv.subsingleton_congr.mpr (isContr_punit_sh_succ q)

lemma sh_contr_zero_equiv {X : Type} [TopologicalSpace X] (hX : IsContr X) :
    Nonempty (SH 0 X ≃ₗ[ZMod 2] ZMod 2) :=
  ⟨(shContrEquivPUnit 0 hX).trans punit_sh_zero_equiv⟩

/-! #### Subspace Chains, Mayer–Vietoris, and Relative Homology with Excision -/

def inclMap {X : Type} [TopologicalSpace X] (A : Set X) : C(A, X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

def subInclMap {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) : C(A, B) :=
  ⟨fun x => ⟨x.1, h x.2⟩, Continuous.subtype_mk continuous_subtype_val _⟩

lemma smap_injective (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : Function.Injective f) :
    Function.Injective (smap q f) := by
  have hcomp_inj : Function.Injective (fun σ : C(StdSimp q, X) => f.comp σ) :=
    fun σ₁ σ₂ h => ContinuousMap.ext fun x => hf (congr_arg (fun g : C(StdSimp q, Y) => g x) h)
  intro c₁ c₂ heq
  ext σ
  have hval : ∀ c : SC q X, (smap q f c) (f.comp σ) = c σ := fun c => by
    refine Finsupp.induction_linear c (by simp) (fun a b ha hb => by simp [ha, hb]) fun τ r => ?_
    rw [show Finsupp.single τ r = r • Finsupp.single τ 1 by simp, map_smul, smap_single]
    by_cases h : τ = σ
    · subst h; simp
    · have hne : f.comp τ ≠ f.comp σ := fun e => h (hcomp_inj e)
      simp [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm hne)]
  rw [← hval c₁, ← hval c₂, heq]

noncomputable def subChain (q : ℕ) {X : Type} [TopologicalSpace X] (A : Set X) :
    Submodule (ZMod 2) (SC q X) :=
  LinearMap.range (smap q (inclMap A))

lemma mem_subChain_iff {q : ℕ} {X : Type} [TopologicalSpace X] {A : Set X} {c : SC q X} :
    c ∈ subChain q A ↔ ∀ σ ∈ c.support, range σ ⊆ A := by
  constructor
  · rintro ⟨d, rfl⟩ σ hσ
    rw [finsupp_expand d, map_sum] at hσ
    obtain ⟨τ, _, hτσ⟩ := mem_support_of_sum (hσ)
    rw [map_smul, smap_single] at hτσ
    have hσeq := Finset.mem_singleton.mp (Finsupp.support_single_subset (Finsupp.support_smul hτσ))
    subst hσeq; rintro _ ⟨x, rfl⟩; exact (τ x).2
  · intro h
    classical
    let lift : ∀ σ : C(StdSimp q, X), range σ ⊆ A → C(StdSimp q, A) := fun σ hσ =>
      ⟨fun x => ⟨σ x, hσ ⟨x, rfl⟩⟩, Continuous.subtype_mk σ.continuous _⟩
    refine ⟨∑ σ ∈ c.support.attach, c σ.1 • Finsupp.single (lift σ.1 (h σ.1 σ.2)) 1, ?_⟩
    rw [map_sum]
    simp only [map_smul, smap_single]
    have hcomp : ∀ σ : {σ // σ ∈ c.support},
        (inclMap A).comp (lift σ.1 (h σ.1 σ.2)) = σ.1 := fun _ => by ext x; rfl
    simp_rw [hcomp, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finset.sum_attach c.support fun σ => Finsupp.single σ (c σ)]
    exact Finsupp.sum_single c

lemma sbdy_mem_subChain {q : ℕ} {X : Type} [TopologicalSpace X] {A : Set X}
    {c : SC (q + 1) X} (hc : c ∈ subChain (q + 1) A) :
    sbdy q X c ∈ subChain q A := by
  rcases hc with ⟨d, rfl⟩
  exact ⟨sbdy q A d, (sbdy_smap q (inclMap A) d).symm⟩

lemma sd_iter_mem_subChain {q : ℕ} {X : Type} [TopologicalSpace X] {A : Set X}
    (N : ℕ) {c : SC q X} (hc : c ∈ subChain q A) :
    (sd q X)^[N] c ∈ subChain q A := by
  rcases hc with ⟨d, rfl⟩
  exact ⟨(sd q A)^[N] d, (sd_iter_smap q (inclMap A) N d).symm⟩

lemma sdHIter_mem_subChain {q : ℕ} {X : Type} [TopologicalSpace X] {A : Set X}
    (N : ℕ) {c : SC q X} (hc : c ∈ subChain q A) :
    sdHIter q X N c ∈ subChain (q + 1) A := by
  rcases hc with ⟨d, rfl⟩
  exact ⟨sdHIter q A N d, (sdHIter_smap q (inclMap A) N d).symm⟩

lemma small_decomp {q : ℕ} {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) (c : SC q X) :
    ∃ (N : ℕ) (c₁ : SC q U₁) (c₂ : SC q U₂),
      (sd q X)^[N] c = smap q (inclMap U₁) c₁ + smap q (inclMap U₂) c₂ := by
  classical
  obtain ⟨N, hN⟩ := sd_iter_small hU₁ hU₂ hcov c
  set e := (sd q X)^[N] c
  let p1 : C(StdSimp q, X) → Prop := fun σ => range σ ⊆ U₁
  let e₁ : SC q X := Finset.sum (e.support.filter p1) fun σ => Finsupp.single σ (e σ)
  let e₂ : SC q X := Finset.sum (e.support.filter fun σ => ¬ p1 σ) fun σ => Finsupp.single σ (e σ)
  have heq : e = e₁ + e₂ := by
    rw [Finset.sum_filter_add_sum_filter_not e.support (fun σ => range σ ⊆ U₁)]
    exact (Finsupp.sum_single e).symm
  have h1 : e₁ ∈ subChain q U₁ := mem_subChain_iff.mpr fun σ hσ => by
    obtain ⟨τ, hτ, hτσ⟩ := mem_support_of_sum (hσ)
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hτσ)]
    exact (Finset.mem_filter.mp hτ).2
  have h2 : e₂ ∈ subChain q U₂ := mem_subChain_iff.mpr fun σ hσ => by
    obtain ⟨τ, hτ, hτσ⟩ := mem_support_of_sum (hσ)
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hτσ)]
    obtain ⟨hτs, hτn⟩ := Finset.mem_filter.mp hτ
    exact (hN τ hτs).resolve_left hτn
  obtain ⟨c₁, hc₁⟩ := h1
  obtain ⟨c₂, hc₂⟩ := h2
  exact ⟨N, c₁, c₂, heq.trans (congr_arg₂ (· + ·) hc₁.symm hc₂.symm)⟩

lemma smap_incl_eq_inter {q : ℕ} {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    {c₁ : SC q U₁} {c₂ : SC q U₂}
    (heq : smap q (inclMap U₁) c₁ = smap q (inclMap U₂) c₂) :
    ∃ w : SC q (U₁ ∩ U₂ : Set X),
      smap q (subInclMap inter_subset_left) w = c₁ ∧
      smap q (subInclMap inter_subset_right) w = c₂ := by
  have hmem : smap q (inclMap U₁) c₁ ∈ subChain q (U₁ ∩ U₂) := by
    refine mem_subChain_iff.mpr fun σ hσ => ?_
    have h1 : range σ ⊆ U₁ := mem_subChain_iff.mp ⟨c₁, rfl⟩ σ hσ
    have h2 : range σ ⊆ U₂ := mem_subChain_iff.mp ⟨c₂, heq.symm⟩ σ hσ
    exact subset_inter h1 h2
  obtain ⟨w, hw⟩ := hmem
  have hcomp1 : (inclMap U₁).comp (subInclMap (inter_subset_left (s := U₁) (t := U₂))) =
      inclMap (U₁ ∩ U₂) := rfl
  have hcomp2 : (inclMap U₂).comp (subInclMap (inter_subset_right (s := U₁) (t := U₂))) =
      inclMap (U₁ ∩ U₂) := rfl
  refine ⟨w, smap_injective q (f := inclMap U₁) Subtype.val_injective ?_,
    smap_injective q (f := inclMap U₂) Subtype.val_injective ?_⟩
  · rw [← LinearMap.comp_apply, ← smap_comp, hcomp1, hw]
  · rw [← LinearMap.comp_apply, ← smap_comp, hcomp2, hw, heq]

/-! #### Mayer–Vietoris Exact Sequence for Two Open Sets Covering `X` -/

noncomputable def mvInc (q : ℕ) {X : Type} [TopologicalSpace X] (U₁ U₂ : Set X) :
    SH q (U₁ ∩ U₂ : Set X) →ₗ[ZMod 2] SH q U₁ × SH q U₂ :=
  (shMap q (subInclMap inter_subset_left)).prod (shMap q (subInclMap inter_subset_right))

noncomputable def mvSum (q : ℕ) {X : Type} [TopologicalSpace X] (U₁ U₂ : Set X) :
    SH q U₁ × SH q U₂ →ₗ[ZMod 2] SH q X :=
  (shMap q (inclMap U₁)).coprod (shMap q (inclMap U₂))

lemma mv_conn_rel {q : ℕ} {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    {z : SC (q + 1) X} (hz : sbdy q X z = 0)
    {N : ℕ} {c₁ : SC (q + 1) U₁} {c₂ : SC (q + 1) U₂}
    (hdec : (sd (q + 1) X)^[N] z = smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂) :
    ∃ w : SC q (U₁ ∩ U₂ : Set X),
      smap q (subInclMap inter_subset_left) w = sbdy q U₁ c₁ ∧
      smap q (subInclMap inter_subset_right) w = sbdy q U₂ c₂ ∧
      sbdy' q (U₁ ∩ U₂ : Set X) w = 0 := by
  have hbd := congr_arg (sbdy q X) hdec
  have hsd0 : ∀ k : ℕ, (sd q X)^[k] 0 = 0 := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
  rw [sbdy_sd_iter, hz, hsd0 N, map_add, sbdy_smap, sbdy_smap] at hbd
  have heq := zmod2_eq_of_add_eq_zero hbd.symm
  obtain ⟨w, hw1, hw2⟩ := smap_incl_eq_inter heq
  refine ⟨w, hw1, hw2, ?_⟩
  refine smap_injective (q - 1) (f := subInclMap (inter_subset_left (s := U₁) (t := U₂)))
    (fun a b h => Subtype.ext (show a.1 = b.1 from congr_arg (fun u : _ => u.1) h)) ?_
  rw [map_zero, ← sbdy'_smap, hw1]
  exact sbdy_mem_sCyc c₁

lemma mv_conn_indep {q : ℕ} {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    {z z' : SC (q + 1) X} (hb : ∃ b : SC (q + 2) X, sbdy (q + 1) X b = z + z')
    {N : ℕ} {c₁ : SC (q + 1) U₁} {c₂ : SC (q + 1) U₂}
    (hd : (sd (q + 1) X)^[N] z = smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂)
    {w : SC q (U₁ ∩ U₂ : Set X)} (hw1 : smap q (subInclMap inter_subset_left) w = sbdy q U₁ c₁)
    (hwz : sbdy' q (U₁ ∩ U₂ : Set X) w = 0)
    {N' : ℕ} {c₁' : SC (q + 1) U₁} {c₂' : SC (q + 1) U₂}
    (hd' : (sd (q + 1) X)^[N'] z' = smap (q + 1) (inclMap U₁) c₁' + smap (q + 1) (inclMap U₂) c₂')
    {w' : SC q (U₁ ∩ U₂ : Set X)} (hw1' : smap q (subInclMap inter_subset_left) w' = sbdy q U₁ c₁')
    (hwz' : sbdy' q (U₁ ∩ U₂ : Set X) w' = 0) :
    shMk w hwz = shMk w' hwz' := by
  obtain ⟨b, hbeq⟩ := hb
  obtain ⟨Nb, b₁, b₂, hdb⟩ := small_decomp hU₁ hU₂ hcov b
  let M := max (max N N') Nb
  have hN : N ≤ M := (le_max_left N N').trans (le_max_left _ _)
  have hN' : N' ≤ M := (le_max_right N N').trans (le_max_left _ _)
  have hNb : Nb ≤ M := le_max_right _ _
  let C₁ : SC (q + 1) U₁ := (sd (q + 1) U₁)^[M - N] c₁ +
    (sd (q + 1) U₁)^[M - N'] c₁' + sbdy (q + 1) U₁ ((sd (q + 2) U₁)^[M - Nb] b₁)
  let C₂ : SC (q + 1) U₂ := (sd (q + 1) U₂)^[M - N] c₂ +
    (sd (q + 1) U₂)^[M - N'] c₂' + sbdy (q + 1) U₂ ((sd (q + 2) U₂)^[M - Nb] b₂)
  have hiter_split : ∀ {r : ℕ} {Y : Type} [TopologicalSpace Y] (a k : ℕ) (h : k ≤ a)
      (x : SC r Y), (sd r Y)^[a - k] ((sd r Y)^[k] x) = (sd r Y)^[a] x := fun a k h x => by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]
  have hsum0 : smap (q + 1) (inclMap U₁) C₁ + smap (q + 1) (inclMap U₂) C₂ = 0 := by
    have h1 := congr_arg ((sd (q + 1) X)^[M - N]) hd
    rw [hiter_split M N hN, sd_iter_add, sd_iter_smap, sd_iter_smap] at h1
    have h2 := congr_arg ((sd (q + 1) X)^[M - N']) hd'
    rw [hiter_split M N' hN', sd_iter_add, sd_iter_smap, sd_iter_smap] at h2
    have h3 := congr_arg (fun u => sbdy (q + 1) X ((sd (q + 2) X)^[M - Nb] u)) hdb
    rw [hiter_split M Nb hNb, sd_iter_add, sd_iter_smap, sd_iter_smap, map_add,
      sbdy_smap, sbdy_smap, sbdy_sd_iter, hbeq, sd_iter_add] at h3
    simp only [C₁, C₂, map_add]
    calc (smap (q + 1) (inclMap U₁) ((sd (q + 1) U₁)^[M - N] c₁) +
            smap (q + 1) (inclMap U₁) ((sd (q + 1) U₁)^[M - N'] c₁') +
            smap (q + 1) (inclMap U₁) (sbdy (q + 1) U₁ ((sd (q + 2) U₁)^[M - Nb] b₁))) +
          (smap (q + 1) (inclMap U₂) ((sd (q + 1) U₂)^[M - N] c₂) +
            smap (q + 1) (inclMap U₂) ((sd (q + 1) U₂)^[M - N'] c₂') +
            smap (q + 1) (inclMap U₂) (sbdy (q + 1) U₂ ((sd (q + 2) U₂)^[M - Nb] b₂)))
        = ((smap (q + 1) (inclMap U₁) ((sd (q + 1) U₁)^[M - N] c₁) +
            smap (q + 1) (inclMap U₂) ((sd (q + 1) U₂)^[M - N] c₂)) +
           (smap (q + 1) (inclMap U₁) ((sd (q + 1) U₁)^[M - N'] c₁') +
            smap (q + 1) (inclMap U₂) ((sd (q + 1) U₂)^[M - N'] c₂'))) +
          (smap (q + 1) (inclMap U₁) (sbdy (q + 1) U₁ ((sd (q + 2) U₁)^[M - Nb] b₁)) +
           smap (q + 1) (inclMap U₂) (sbdy (q + 1) U₂ ((sd (q + 2) U₂)^[M - Nb] b₂))) := by abel
      _ = ((sd (q + 1) X)^[M] z + (sd (q + 1) X)^[M] z') +
          ((sd (q + 1) X)^[M] z + (sd (q + 1) X)^[M] z') := by rw [← h1, ← h2, ← h3]
      _ = 0 := zmod2_add_self _
  obtain ⟨u, hu1, _⟩ := smap_incl_eq_inter (zmod2_eq_of_add_eq_zero hsum0)
  have hbu : sbdy q (U₁ ∩ U₂ : Set X) u =
      (sd q (U₁ ∩ U₂ : Set X))^[M - N] w + (sd q (U₁ ∩ U₂ : Set X))^[M - N'] w' := by
    refine smap_injective q (f := subInclMap (inter_subset_left (s := U₁) (t := U₂)))
      (fun a b h => Subtype.ext (show a.1 = b.1 from congr_arg (fun u : _ => u.1) h)) ?_
    rw [← sbdy_smap, hu1]
    dsimp only [C₁]
    rw [map_add, map_add, sbdy_sbdy, add_zero, sbdy_sd_iter, sbdy_sd_iter,
      ← hw1, ← hw1', sd_iter_smap, sd_iter_smap, ← map_add]
  refine (shMk_eq_iff _ _ _ _).mpr ⟨sdHIter q _ (M - N) w + sdHIter q _ (M - N') w' + u, ?_⟩
  rw [map_add, map_add, sbdy_sdHIter_cycle q (M - N) hwz, sbdy_sdHIter_cycle q (M - N') hwz', hbu]
  set A1 := (sd q (U₁ ∩ U₂ : Set X))^[M - N] w
  set A2 := (sd q (U₁ ∩ U₂ : Set X))^[M - N'] w'
  calc (w + A1 + (w' + A2)) + (A1 + A2)
      = (w + w') + ((A1 + A2) + (A1 + A2)) := by abel
    _ = w + w' := by rw [zmod2_add_self, add_zero]

noncomputable def mvConn (q : ℕ) {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) :
    SH (q + 1) X →ₗ[ZMod 2] SH q (U₁ ∩ U₂ : Set X) :=
  let raw : SCyc (q + 1) X → SH q (U₁ ∩ U₂ : Set X) := fun z =>
    let d := small_decomp hU₁ hU₂ hcov z.1
    let N := Classical.choose d
    let c₁ := Classical.choose (Classical.choose_spec d)
    let c₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec d))
    let hd := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec d))
    let r := mv_conn_rel z.2 hd
    shMk (Classical.choose r) (Classical.choose_spec r).2.2
  have hspec : ∀ (z : SCyc (q + 1) X) (N : ℕ) (c₁ : SC (q + 1) U₁) (c₂ : SC (q + 1) U₂)
      (hd : (sd (q + 1) X)^[N] z.1 = smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂)
      (w : SC q (U₁ ∩ U₂ : Set X)) (hw1 : smap q (subInclMap inter_subset_left) w = sbdy q U₁ c₁)
      (hwz : sbdy' q (U₁ ∩ U₂ : Set X) w = 0),
      raw z = shMk w hwz := fun z N c₁ c₂ hd w hw1 hwz => by
    let d0 := small_decomp hU₁ hU₂ hcov z.1
    let hd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec d0))
    let r0 := mv_conn_rel z.2 hd0
    exact mv_conn_indep hU₁ hU₂ hcov ⟨0, by rw [map_zero, zmod2_add_self]⟩
      hd0 (Classical.choose_spec r0).1 (Classical.choose_spec r0).2.2 hd hw1 hwz
  have hadd : ∀ z₁ z₂ : SCyc (q + 1) X, raw (z₁ + z₂) = raw z₁ + raw z₂ := fun z₁ z₂ => by
    obtain ⟨N₁, a₁, a₂, ha⟩ := small_decomp hU₁ hU₂ hcov z₁.1
    obtain ⟨w₁, hw₁, _, hz₁⟩ := mv_conn_rel z₁.2 ha
    obtain ⟨N₂, b₁, b₂, hb⟩ := small_decomp hU₁ hU₂ hcov z₂.1
    obtain ⟨w₂, hw₂, _, hz₂⟩ := mv_conn_rel z₂.2 hb
    let M := max N₁ N₂
    have h1 : N₁ ≤ M := le_max_left _ _; have h2 : N₂ ≤ M := le_max_right _ _
    let c₁ := (sd (q + 1) U₁)^[M - N₁] a₁ + (sd (q + 1) U₁)^[M - N₂] b₁
    let c₂ := (sd (q + 1) U₂)^[M - N₁] a₂ + (sd (q + 1) U₂)^[M - N₂] b₂
    have hc : (sd (q + 1) X)^[M] (z₁ + z₂).1 =
        smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂ := by
      change (sd (q + 1) X)^[M] (z₁.1 + z₂.1) = _
      rw [sd_iter_add]
      have ha' := congr_arg ((sd (q + 1) X)^[M - N₁]) ha
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h1, sd_iter_add,
        sd_iter_smap, sd_iter_smap] at ha'
      have hb' := congr_arg ((sd (q + 1) X)^[M - N₂]) hb
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel h2, sd_iter_add,
        sd_iter_smap, sd_iter_smap] at hb'
      rw [ha', hb']; simp only [c₁, c₂, map_add]; abel
    let w := (sd q (U₁ ∩ U₂ : Set X))^[M - N₁] w₁ + (sd q (U₁ ∩ U₂ : Set X))^[M - N₂] w₂
    have hw : smap q (subInclMap inter_subset_left) w = sbdy q U₁ c₁ := by
      dsimp only [w, c₁]
      rw [map_add, map_add, ← sd_iter_smap, ← sd_iter_smap, hw₁, hw₂, sbdy_sd_iter, sbdy_sd_iter]
    have hwz : sbdy' q (U₁ ∩ U₂ : Set X) w = 0 := by
      have h0 : ∀ (k : ℕ) (x : SC (q - 1) (U₁ ∩ U₂ : Set X)), x = 0 →
          (sd (q - 1) (U₁ ∩ U₂ : Set X))^[k] x = 0 := fun k x hx => by
        subst hx; induction k with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
      simp only [w, map_add, sbdy'_sd_iter, h0 _ _ hz₁, h0 _ _ hz₂, add_zero]
    have h1' : raw z₁ = shMk ((sd q _)^[M - N₁] w₁) (by
        rw [sbdy'_sd_iter, hz₁]
        induction (M - N₁) with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]) := by
      rw [hspec z₁ N₁ a₁ a₂ ha w₁ hw₁ hz₁, shMk_eq_iff]
      exact ⟨sdHIter q _ (M - N₁) w₁, sbdy_sdHIter_cycle q (M - N₁) hz₁⟩
    have h2' : raw z₂ = shMk ((sd q _)^[M - N₂] w₂) (by
        rw [sbdy'_sd_iter, hz₂]
        induction (M - N₂) with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]) := by
      rw [hspec z₂ N₂ b₁ b₂ hb w₂ hw₂ hz₂, shMk_eq_iff]
      exact ⟨sdHIter q _ (M - N₂) w₂, sbdy_sdHIter_cycle q (M - N₂) hz₂⟩
    rw [hspec (z₁ + z₂) M c₁ c₂ hc w hw hwz, h1', h2', shMk_add]
  let rawL : SCyc (q + 1) X →ₗ[ZMod 2] SH q (U₁ ∩ U₂ : Set X) :=
    { toFun := raw
      map_add' := hadd
      map_smul' := fun r z => by
        fin_cases r
        · change raw ((0 : ZMod 2) • z) = (0 : ZMod 2) • raw z
          rw [zero_smul, zero_smul]
          exact (hspec 0 0 0 0 (by simp) 0 (by simp) (by simp)).trans
            ((shMk_eq_zero_iff 0 _).mpr ⟨0, map_zero _⟩)
        · change raw ((1 : ZMod 2) • z) = (1 : ZMod 2) • raw z
          rw [one_smul, one_smul] }
  Submodule.liftQ _ rawL (by
    rintro ⟨z, hz⟩ ⟨b, rfl⟩
    change raw ⟨sbdy (q + 1) X b, hz⟩ = 0
    have h0 : raw 0 = 0 := map_zero rawL
    rw [← h0]
    let d0 := small_decomp hU₁ hU₂ hcov (sbdy (q + 1) X b)
    let hd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec d0))
    let r0 := mv_conn_rel hz hd0
    refine (mv_conn_indep hU₁ hU₂ hcov ⟨b, by rw [add_zero]⟩
      hd0 (Classical.choose_spec r0).1 (Classical.choose_spec r0).2.2
      (N' := 0) (c₁' := 0) (c₂' := 0) (by simp)
      (w' := 0) (by simp) (by simp)).trans ?_
    exact (hspec 0 0 0 0 (by simp) 0 (by simp) (by simp)).symm)

lemma mvConn_spec (q : ℕ) {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ)
    (z : SC (q + 1) X) (hz : sbdy q X z = 0)
    {N : ℕ} {c₁ : SC (q + 1) U₁} {c₂ : SC (q + 1) U₂}
    (hd : (sd (q + 1) X)^[N] z = smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂)
    {w : SC q (U₁ ∩ U₂ : Set X)} (hw1 : smap q (subInclMap inter_subset_left) w = sbdy q U₁ c₁)
    (hwz : sbdy' q (U₁ ∩ U₂ : Set X) w = 0) :
    mvConn q hU₁ hU₂ hcov (shMk z hz) = shMk w hwz :=
  by
    let d0 := small_decomp hU₁ hU₂ hcov z
    let hd0 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec d0))
    let r0 := mv_conn_rel hz hd0
    exact mv_conn_indep hU₁ hU₂ hcov ⟨0, by rw [map_zero, zmod2_add_self]⟩
      hd0 (Classical.choose_spec r0).1 (Classical.choose_spec r0).2.2 hd hw1 hwz

lemma mv_exact_sum (q : ℕ) {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) :
    LinearMap.ker (mvSum q U₁ U₂) = LinearMap.range (mvInc q U₁ U₂) := by
  ext ⟨u₁, u₂⟩; constructor
  · rcases u₁ with ⟨⟨c₁, hc₁⟩⟩; rcases u₂ with ⟨⟨c₂, hc₂⟩⟩
    intro hker
    change shMap q (inclMap U₁) (shMk c₁ hc₁) + shMap q (inclMap U₂) (shMk c₂ hc₂) = 0 at hker
    rw [shMap_mk q _ c₁ hc₁, shMap_mk q _ c₂ hc₂, shMk_add, shMk_eq_zero_iff] at hker
    obtain ⟨b, hb⟩ := hker
    obtain ⟨N, b₁, b₂, hdb⟩ := small_decomp hU₁ hU₂ hcov b
    have hbd := congr_arg (sbdy q X) hdb
    rw [sbdy_sd_iter, hb, sd_iter_add, sd_iter_smap, sd_iter_smap,
      map_add, sbdy_smap, sbdy_smap] at hbd
    have hbal : smap q (inclMap U₁) ((sd q U₁)^[N] c₁ + sbdy q U₁ b₁) =
        smap q (inclMap U₂) ((sd q U₂)^[N] c₂ + sbdy q U₂ b₂) := by
      apply zmod2_eq_of_add_eq_zero
      simp only [map_add]
      have h0 : (smap q (inclMap U₁) ((sd q U₁)^[N] c₁) + smap q (inclMap U₂) ((sd q U₂)^[N] c₂)) +
          (smap q (inclMap U₁) (sbdy q U₁ b₁) + smap q (inclMap U₂) (sbdy q U₂ b₂)) = 0 := by
        rw [← hbd, zmod2_add_self]
      calc (smap q (inclMap U₁) ((sd q U₁)^[N] c₁) + smap q (inclMap U₁) (sbdy q U₁ b₁)) +
            (smap q (inclMap U₂) ((sd q U₂)^[N] c₂) + smap q (inclMap U₂) (sbdy q U₂ b₂))
          = (smap q (inclMap U₁) ((sd q U₁)^[N] c₁) + smap q (inclMap U₂) ((sd q U₂)^[N] c₂)) +
            (smap q (inclMap U₁) (sbdy q U₁ b₁) + smap q (inclMap U₂) (sbdy q U₂ b₂)) := by abel
        _ = 0 := h0
    obtain ⟨w, hw1, hw2⟩ := smap_incl_eq_inter hbal
    have h0iter : ∀ (k : ℕ) {Y : Type} [TopologicalSpace Y] {x : SC (q - 1) Y}, x = 0 →
        (sd (q - 1) Y)^[k] x = 0 := fun k {Y _ x} hx => by
      subst hx; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]
    have hwz : sbdy' q (U₁ ∩ U₂ : Set X) w = 0 := by
      refine smap_injective (q - 1) (f := subInclMap (inter_subset_left (s := U₁) (t := U₂)))
        (fun a b h => Subtype.ext (show a.1 = b.1 from congr_arg (fun u : _ => u.1) h)) ?_
      rw [map_zero, ← sbdy'_smap, hw1, map_add, sbdy'_sd_iter, h0iter N hc₁,
        zero_add, show sbdy' q U₁ (sbdy q U₁ b₁) = 0 from sbdy_mem_sCyc b₁]
    refine ⟨shMk w hwz, Prod.ext ?_ ?_⟩
    · change shMap q (subInclMap inter_subset_left) (shMk w hwz) = shMk c₁ hc₁
      rw [shMap_mk q]; apply (shMk_eq_iff _ _ _ _).mpr
      refine ⟨b₁ + sdHIter q U₁ N c₁, ?_⟩
      rw [map_add, sbdy_sdHIter_cycle q N hc₁, hw1]
      have hrew : sbdy q U₁ b₁ + (c₁ + (sd q U₁)^[N] c₁) =
          ((sd q U₁)^[N] c₁ + sbdy q U₁ b₁) + c₁ := by abel
      exact hrew
    · change shMap q (subInclMap inter_subset_right) (shMk w hwz) = shMk c₂ hc₂
      rw [shMap_mk q]; apply (shMk_eq_iff _ _ _ _).mpr
      refine ⟨b₂ + sdHIter q U₂ N c₂, ?_⟩
      rw [map_add, sbdy_sdHIter_cycle q N hc₂, hw2]
      have hrew2 : sbdy q U₂ b₂ + (c₂ + (sd q U₂)^[N] c₂) =
          ((sd q U₂)^[N] c₂ + sbdy q U₂ b₂) + c₂ := by abel
      exact hrew2
  · rintro ⟨v, heq⟩
    rcases v with ⟨⟨w, hw⟩⟩
    change mvSum q U₁ U₂ (u₁, u₂) = 0; rw [← heq]
    change shMap q (inclMap U₁) (shMap q (subInclMap inter_subset_left) (shMk w hw)) +
      shMap q (inclMap U₂) (shMap q (subInclMap inter_subset_right) (shMk w hw)) = 0
    have hcomp : (inclMap U₁).comp (subInclMap (inter_subset_left (s := U₁) (t := U₂))) =
        (inclMap U₂).comp (subInclMap inter_subset_right) := rfl
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← shMap_comp, ← shMap_comp, hcomp,
      zmod2_add_self]

lemma mv_exact_X (q : ℕ) {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) :
    LinearMap.ker (mvConn q hU₁ hU₂ hcov) = LinearMap.range (mvSum (q + 1) U₁ U₂) := by
  ext u; rcases u with ⟨⟨z, hz⟩⟩; constructor
  · intro hker
    obtain ⟨N, c₁, c₂, hd⟩ := small_decomp hU₁ hU₂ hcov z
    obtain ⟨w, hw1, hw2, hwz⟩ := mv_conn_rel hz hd
    change mvConn q hU₁ hU₂ hcov (shMk z hz) = 0 at hker
    rw [mvConn_spec q hU₁ hU₂ hcov z hz hd hw1 hwz, shMk_eq_zero_iff] at hker
    obtain ⟨d, rfl⟩ := hker
    let c₁' := c₁ + smap (q + 1) (subInclMap inter_subset_left) d
    let c₂' := c₂ + smap (q + 1) (subInclMap inter_subset_right) d
    have hz₁ : sbdy q U₁ c₁' = 0 := by
      simp only [c₁', map_add, sbdy_smap, ← hw1, zmod2_add_self]
    have hz₂ : sbdy q U₂ c₂' = 0 := by
      simp only [c₂', map_add, sbdy_smap, ← hw2, zmod2_add_self]
    refine ⟨(shMk c₁' hz₁, shMk c₂' hz₂), ?_⟩
    change shMap (q + 1) (inclMap U₁) (shMk c₁' hz₁) +
      shMap (q + 1) (inclMap U₂) (shMk c₂' hz₂) = shMk z hz
    have hmv : shMap (q + 1) (inclMap U₁) (shMk c₁' hz₁) +
        shMap (q + 1) (inclMap U₂) (shMk c₂' hz₂) =
        shMk (smap (q + 1) (inclMap U₁) c₁' + smap (q + 1) (inclMap U₂) c₂')
          (by rw [map_add]; change sbdy q X _ + sbdy q X _ = 0;
              rw [sbdy_smap, sbdy_smap, hz₁, hz₂, map_zero, map_zero, add_zero]) := rfl
    rw [hmv]
    apply (shMk_eq_iff (q := q + 1) _ _ _ _).mpr
    have hsum : smap (q + 1) (inclMap U₁) c₁' + smap (q + 1) (inclMap U₂) c₂' =
        (sd (q + 1) X)^[N] z := by
      have heq : smap (q + 1) (inclMap U₁) (smap (q + 1) (subInclMap inter_subset_left) d) =
          smap (q + 1) (inclMap U₂) (smap (q + 1) (subInclMap inter_subset_right) d) := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← smap_comp, ← smap_comp]; rfl
      simp only [c₁', c₂', map_add, heq]
      set t := smap (q + 1) (inclMap U₂) (smap (q + 1) (subInclMap inter_subset_right) d)
      have htt : t + t = 0 := zmod2_add_self t
      have hab : (smap (q + 1) (inclMap U₁) c₁ + t) + (smap (q + 1) (inclMap U₂) c₂ + t) =
          (smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂) + (t + t) := by abel
      exact hab.trans ((congr_arg _ htt).trans ((add_zero _).trans hd.symm))
    exact ⟨sdHIter (q + 1) X N z,
      (sbdy_sdHIter_cycle (q + 1) N hz).trans ((add_comm _ _).trans (congr_arg (· + z) hsum.symm))⟩
  · rintro ⟨⟨⟨⟨c₁, hc₁⟩⟩, ⟨⟨c₂, hc₂⟩⟩⟩, heq⟩
    rw [← heq]
    have hmv : mvSum (q + 1) U₁ U₂ (shMk c₁ hc₁, shMk c₂ hc₂) =
        shMk (smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂)
          (by rw [map_add]; change sbdy q X _ + sbdy q X _ = 0;
              have h1 : sbdy q U₁ c₁ = 0 := hc₁; have h2 : sbdy q U₂ c₂ = 0 := hc₂
              rw [sbdy_smap, sbdy_smap, h1, h2, map_zero, map_zero, add_zero]) := rfl
    change mvConn q hU₁ hU₂ hcov (mvSum (q + 1) U₁ U₂ (shMk c₁ hc₁, shMk c₂ hc₂)) = 0
    rw [hmv]
    refine (mvConn_spec q hU₁ hU₂ hcov (smap (q + 1) (inclMap U₁) c₁ +
      smap (q + 1) (inclMap U₂) c₂) _ (N := 0) (c₁ := c₁) (c₂ := c₂) rfl (w := 0)
      (by have h1 : sbdy q U₁ c₁ = 0 := hc₁; rw [map_zero, h1]) (map_zero _)).trans ?_
    exact (shMk_eq_zero_iff (q := q) 0 (map_zero _)).mpr ⟨0, map_zero _⟩

lemma mv_exact_inter (q : ℕ) {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : U₁ ∪ U₂ = univ) :
    LinearMap.ker (mvInc q U₁ U₂) = LinearMap.range (mvConn q hU₁ hU₂ hcov) := by
  ext u; rcases u with ⟨⟨w, hw⟩⟩; constructor
  · intro hker
    have h1 : shMap q (subInclMap inter_subset_left) (shMk w hw) = 0 := (Prod.ext_iff.mp hker).1
    have h2 : shMap q (subInclMap inter_subset_right) (shMk w hw) = 0 := (Prod.ext_iff.mp hker).2
    rw [shMap_mk q (subInclMap inter_subset_left) w hw] at h1
    rw [shMap_mk q (subInclMap inter_subset_right) w hw] at h2
    obtain ⟨c₁, hc₁⟩ := (shMk_eq_zero_iff (q := q) _ _).mp h1
    obtain ⟨c₂, hc₂⟩ := (shMk_eq_zero_iff (q := q) _ _).mp h2
    let z : SC (q + 1) X := smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂
    have hz : sbdy q X z = 0 := by
      change sbdy q X (smap (q + 1) (inclMap U₁) c₁ + smap (q + 1) (inclMap U₂) c₂) = 0
      rw [map_add, sbdy_smap, sbdy_smap, hc₁, hc₂]
      have hcc : smap q (inclMap U₁) (smap q (subInclMap inter_subset_left) w) =
          smap q (inclMap U₂) (smap q (subInclMap inter_subset_right) w) := by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← smap_comp, ← smap_comp]; rfl
      rw [hcc]; exact zmod2_add_self _
    exact ⟨shMk z hz, mvConn_spec q hU₁ hU₂ hcov z hz (N := 0) rfl hc₁.symm hw⟩
  · rintro ⟨⟨⟨z, hz⟩⟩, heq⟩
    rw [← heq]
    obtain ⟨N, c₁, c₂, hd⟩ := small_decomp hU₁ hU₂ hcov z
    obtain ⟨w', hw1, hw2, hwz⟩ := mv_conn_rel hz hd
    change mvInc q U₁ U₂ (mvConn q hU₁ hU₂ hcov (shMk z hz)) = 0
    rw [mvConn_spec q hU₁ hU₂ hcov z hz hd hw1 hwz]
    refine Prod.ext ?_ ?_
    · change shMap q (subInclMap inter_subset_left) (shMk w' hwz) = 0
      rw [shMap_mk q]; exact (shMk_eq_zero_iff (q := q) _ _).mpr ⟨c₁, hw1.symm⟩
    · change shMap q (subInclMap inter_subset_right) (shMk w' hwz) = 0
      rw [shMap_mk q]; exact (shMk_eq_zero_iff (q := q) _ _).mpr ⟨c₂, hw2.symm⟩

lemma mvSum_zero_surjective {X : Type} [TopologicalSpace X] {U₁ U₂ : Set X}
    (hcov : U₁ ∪ U₂ = univ) :
    Function.Surjective (mvSum 0 U₁ U₂) := by
  rintro ⟨⟨c, hc⟩⟩
  have hsingle : ∀ σ : C(StdSimp 0, X), shMk (Finsupp.single σ 1) rfl ∈
      LinearMap.range (mvSum 0 U₁ U₂) := fun σ => by
    have hmem : σ (stdVertex 0 0) ∈ U₁ ∪ U₂ := by rw [hcov]; trivial
    have huniq : ∀ x : StdSimp 0, x = stdVertex 0 0 := fun x => Subtype.ext (funext fun i => by
      rw [Fin.eq_zero i]; have := x.2.2; simpa [stdVertex] using this)
    rcases hmem with h1 | h2
    · let τ : C(StdSimp 0, U₁) := ⟨fun x => ⟨σ x, (huniq x).symm ▸ h1⟩,
        Continuous.subtype_mk σ.continuous fun x => (huniq x).symm ▸ h1⟩
      refine ⟨(shMk (Finsupp.single τ 1) rfl, 0), ?_⟩
      change shMap 0 (inclMap U₁) (shMk (Finsupp.single τ 1) rfl) + 0 = _
      rw [add_zero, shMap_mk 0 _ _ rfl, smap_single]; rfl
    · let τ : C(StdSimp 0, U₂) := ⟨fun x => ⟨σ x, (huniq x).symm ▸ h2⟩,
        Continuous.subtype_mk σ.continuous fun x => (huniq x).symm ▸ h2⟩
      refine ⟨(0, shMk (Finsupp.single τ 1) rfl), ?_⟩
      change 0 + shMap 0 (inclMap U₂) (shMk (Finsupp.single τ 1) rfl) = _
      rw [zero_add, shMap_mk 0 _ _ rfl, smap_single]; rfl
  change shMk c hc ∈ LinearMap.range (mvSum 0 U₁ U₂)
  refine Finsupp.induction_linear c (by
      have : shMk (0 : SC 0 X) rfl = 0 := (shMk_eq_zero_iff 0 rfl).mpr ⟨0, map_zero _⟩
      rw [this]; exact Submodule.zero_mem _)
    (fun a b ha hb => by rw [← shMk_add a rfl b rfl]; exact Submodule.add_mem _ ha hb)
    fun σ r => ?_
  have : shMk (Finsupp.single σ r) rfl = r • shMk (Finsupp.single σ 1) rfl := by
    fin_cases r
    · change shMk (Finsupp.single σ 0) rfl = (0 : ZMod 2) • _
      rw [zero_smul]; simp only [Finsupp.single_zero]
      exact (shMk_eq_zero_iff 0 rfl).mpr ⟨0, map_zero _⟩
    · change shMk (Finsupp.single σ 1) rfl = (1 : ZMod 2) • _
      rw [one_smul]
  rw [this]; exact Submodule.smul_mem _ r (hsingle σ)

/-! #### Relative Homology `RH (q + 1) X A`, Excision at a Point, and Contractible-Pair Iso -/

noncomputable def RCyc (q : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) :
    Submodule (ZMod 2) (SC (q + 1) X) :=
  (subChain q A).comap (sbdy q X)

noncomputable def RBdy (q : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) :
    Submodule (ZMod 2) (SC (q + 1) X) :=
  LinearMap.range (sbdy (q + 1) X) ⊔ subChain (q + 1) A

noncomputable def RBdyIn (q : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) :
    Submodule (ZMod 2) ↥(RCyc q X A) where
  carrier := {z | z.1 ∈ RBdy q X A}
  add_mem' ha hb := (RBdy q X A).add_mem ha hb
  zero_mem' := (RBdy q X A).zero_mem
  smul_mem' r z hz := by
    fin_cases r
    · change ((0 : ZMod 2) • z).1 ∈ RBdy q X A; rw [zero_smul]; exact (RBdy q X A).zero_mem
    · change ((1 : ZMod 2) • z).1 ∈ RBdy q X A; rw [one_smul]; exact hz

noncomputable abbrev RH (q : ℕ) (X : Type) [TopologicalSpace X] (A : Set X) : Type :=
  ↥(RCyc q X A) ⧸ RBdyIn q X A

noncomputable def rhPairMap (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : ∀ x ∈ A, f x ∈ B) :
    RH q X A →ₗ[ZMod 2] RH q Y B :=
  have hsub : ∀ (r : ℕ) {c : SC r X}, c ∈ subChain r A → smap r f c ∈ subChain r B :=
    fun r {c} hc => by
      rcases hc with ⟨d, rfl⟩
      let fAB : C(A, B) := ⟨fun x => ⟨f x.1, hf x.1 x.2⟩,
        Continuous.subtype_mk (f.continuous.comp continuous_subtype_val) _⟩
      refine ⟨smap r fAB d, ?_⟩
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← smap_comp, ← smap_comp]; rfl
  Submodule.mapQ _ _
    ((smap (q + 1) f).restrict fun c (hc : sbdy q X c ∈ subChain q A) => by
      change sbdy q Y (smap (q + 1) f c) ∈ subChain q B
      rw [sbdy_smap]; exact hsub q hc)
    (by
      rintro ⟨c, hc⟩ hmem
      change c ∈ RBdy q X A at hmem
      change smap (q + 1) f c ∈ RBdy q Y B
      rcases Submodule.mem_sup.mp hmem with ⟨u, ⟨b, rfl⟩, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.add_mem_sup ⟨smap (q + 2) f b, sbdy_smap (q + 1) f b⟩ (hsub (q + 1) hv))

noncomputable def rhEquivOfHomeo (q : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (hAB : ∀ x, e x ∈ B ↔ x ∈ A) :
    RH q X A ≃ₗ[ZMod 2] RH q Y B :=
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let g : C(Y, X) := ⟨e.symm, e.continuous_symm⟩
  have hf : ∀ x ∈ A, f x ∈ B := fun x hx => (hAB x).mpr hx
  have hg : ∀ y ∈ B, g y ∈ A := fun y hy => (hAB (e.symm y)).mp (by simpa [f, g] using hy)
  LinearEquiv.ofLinearMap (rhPairMap q f hf) (rhPairMap q g hg)
    (by
      apply LinearMap.ext; rintro ⟨⟨c, hc⟩⟩
      apply (Submodule.Quotient.eq _).mpr
      have hfg : smap (q + 1) f (smap (q + 1) g c) = c := by
        rw [← LinearMap.comp_apply, ← smap_comp]
        have : f.comp g = ContinuousMap.id Y := by ext y; exact e.apply_symm_apply y
        rw [this, smap_id]; rfl
      change smap (q + 1) f (smap (q + 1) g c) - c ∈ RBdy q Y B
      rw [hfg, sub_self]; exact Submodule.zero_mem _)
    (by
      apply LinearMap.ext; rintro ⟨⟨c, hc⟩⟩
      apply (Submodule.Quotient.eq _).mpr
      have hgf : smap (q + 1) g (smap (q + 1) f c) = c := by
        rw [← LinearMap.comp_apply, ← smap_comp]
        have : g.comp f = ContinuousMap.id X := by ext x; exact e.symm_apply_apply x
        rw [this, smap_id]; rfl
      change smap (q + 1) g (smap (q + 1) f c) - c ∈ RBdy q X A
      rw [hgf, sub_self]; exact Submodule.zero_mem _)

/-- Excision at a point `x₀ ∈ U` for an open neighborhood `U` in a `T₁` space `X`. -/
lemma inclMap_mem_subChain_iff (r : ℕ) {X : Type} [TopologicalSpace X]
    (U : Set X) (x₀ : X) (d : SC r U) :
    smap r (inclMap U) d ∈ subChain r {x : X | x ≠ x₀} ↔ d ∈ subChain r {u : U | u.1 ≠ x₀} := by
  let A : Set X := {x : X | x ≠ x₀}
  let UA : Set U := {u : U | u.1 ≠ x₀}
  constructor
  · intro hd
    rw [mem_subChain_iff] at hd ⊢
    rintro τ hτ _ ⟨s, rfl⟩
    have hts : (inclMap U).comp τ ∈ (smap r (inclMap U) d).support := by
      have hinj : Function.Injective (fun η : C(StdSimp r, U) => (inclMap U).comp η) :=
        fun η₁ η₂ h => ContinuousMap.ext fun p =>
          Subtype.ext (congr_arg (fun g : C(StdSimp r, X) => g p) h)
      have hval : ∀ e : SC r U, (smap r (inclMap U) e) ((inclMap U).comp τ) = e τ := fun e => by
        refine Finsupp.induction_linear e (by simp) (fun a b ha hb => by simp [ha, hb])
          fun η k => ?_
        rw [show Finsupp.single η k = k • Finsupp.single η 1 by simp, map_smul, smap_single]
        by_cases h : η = τ
        · subst h; simp
        · have hne : (inclMap U).comp η ≠ (inclMap U).comp τ := fun e => h (hinj e)
          simp [Finsupp.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne (Ne.symm hne)]
      rw [Finsupp.mem_support_iff, hval]; exact Finsupp.mem_support_iff.mp hτ
    exact hd _ hts ⟨s, rfl⟩
  · rintro ⟨e, rfl⟩
    refine ⟨smap r (⟨fun u : UA => ⟨u.1.1, u.2⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩ : C(UA, A)) e,
      ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← smap_comp, ← smap_comp]; rfl

noncomputable def rhExciseMap (q : ℕ) {X : Type} [TopologicalSpace X]
    (U : Set X) (x₀ : X) :
    RH q U {u : U | u.1 ≠ x₀} →ₗ[ZMod 2] RH q X {x : X | x ≠ x₀} :=
  rhPairMap q (inclMap U) fun _ hu => hu

lemma rhExciseMap_injective (q : ℕ) {X : Type} [TopologicalSpace X] [T1Space X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    Function.Injective (rhExciseMap q U x₀) := by
  let A : Set X := {x : X | x ≠ x₀}
  let UA : Set U := {u : U | u.1 ≠ x₀}
  have hA : IsOpen A := isClosed_singleton.isOpen_compl
  have hcov : U ∪ A = univ := eq_univ_iff_forall.mpr fun x => by
    by_cases h : x = x₀
    · exact Or.inl (h ▸ hx₀)
    · exact Or.inr h
  rintro ⟨⟨c₁, hc₁⟩⟩ ⟨⟨c₂, hc₂⟩⟩ heq
  have h0 := (Submodule.Quotient.eq _).mp heq
  change smap (q + 1) (inclMap U) c₁ - smap (q + 1) (inclMap U) c₂ ∈ RBdy q X A at h0
  rw [zmod2_sub_eq_add, ← map_add] at h0
  apply (Submodule.Quotient.eq _).mpr
  change c₁ - c₂ ∈ RBdy q U UA
  rw [zmod2_sub_eq_add]
  set c : SC (q + 1) U := c₁ + c₂
  rcases Submodule.mem_sup.mp h0 with ⟨_, ⟨b, rfl⟩, a, ha, hba⟩
  obtain ⟨N, bU, bA, hdb⟩ := small_decomp hU hA hcov b
  have hsd_eq := congr_arg (fun u => (sd (q + 1) X)^[N] u) hba
  rw [sd_iter_add, ← sbdy_sd_iter, hdb, map_add,
    show (sd (q + 1) X)^[N] (smap (q + 1) (inclMap U) c) =
      smap (q + 1) (inclMap U) ((sd (q + 1) U)^[N] c) from sd_iter_smap _ _ N c] at hsd_eq
  have hU_mem : smap (q + 1) (inclMap U) ((sd (q + 1) U)^[N] c + sbdy (q + 1) U bU) ∈
      subChain (q + 1) A := by
    have heq2 : smap (q + 1) (inclMap U) ((sd (q + 1) U)^[N] c + sbdy (q + 1) U bU) =
        sbdy (q + 1) X (smap (q + 2) (inclMap A) bA) + (sd (q + 1) X)^[N] a := by
      rw [map_add, ← sbdy_smap, ← hsd_eq]
      set u1 := sbdy (q + 1) X (smap (q + 2) (inclMap U) bU)
      set u2 := sbdy (q + 1) X (smap (q + 2) (inclMap A) bA)
      set u3 := (sd (q + 1) X)^[N] a
      calc (u1 + u2 + u3) + u1 = (u1 + u1) + (u2 + u3) := by abel
        _ = u2 + u3 := by rw [zmod2_add_self, zero_add]
    rw [heq2]
    refine Submodule.add_mem _ ?_ ?_
    · rw [sbdy_smap]; exact ⟨sbdy (q + 1) A bA, rfl⟩
    · rcases ha with ⟨a0, rfl⟩; rw [sd_iter_smap]; exact ⟨(sd (q + 1) A)^[N] a0, rfl⟩
  have hUA : (sd (q + 1) U)^[N] c + sbdy (q + 1) U bU ∈ subChain (q + 1) UA :=
    (inclMap_mem_subChain_iff (q + 1) U x₀ _).mp hU_mem
  have hhc : sbdy q U c ∈ subChain q UA := by
    have : c = c₁ + c₂ := rfl
    rw [this, map_add]; exact Submodule.add_mem _ hc₁ hc₂
  rcases hhc with ⟨e, he⟩
  have hhom := sbdy_sdHIter_succ q N c
  have hsdh : sdHIter q U N (sbdy q U c) ∈ subChain (q + 1) UA := by
    rw [← he, sdHIter_smap]; exact ⟨sdHIter q UA N e, rfl⟩
  have hc_decomp : c = sbdy (q + 1) U (sdHIter (q + 1) U N c + bU) +
      (sdHIter q U N (sbdy q U c) + ((sd (q + 1) U)^[N] c + sbdy (q + 1) U bU)) := by
    rw [map_add]
    set v1 := sbdy (q + 1) U (sdHIter (q + 1) U N c)
    set v2 := sdHIter q U N (sbdy q U c)
    set v3 := (sd (q + 1) U)^[N] c
    set v4 := sbdy (q + 1) U bU
    calc c = (c + v3) + v3 := by rw [add_assoc, zmod2_add_self, add_zero]
      _ = (v1 + v2) + v3 := by rw [hhom]
      _ = (v1 + v4) + (v2 + (v3 + v4)) := by
          have : (v1 + v4) + (v2 + (v3 + v4)) = (v1 + v2) + v3 + (v4 + v4) := by abel
          rw [this, zmod2_add_self, add_zero]
  rw [hc_decomp]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.add_mem _ hsdh hUA)

lemma rhExciseMap_surjective (q : ℕ) {X : Type} [TopologicalSpace X] [T1Space X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    Function.Surjective (rhExciseMap q U x₀) := by
  let A : Set X := {x : X | x ≠ x₀}
  let UA : Set U := {u : U | u.1 ≠ x₀}
  have hA : IsOpen A := isClosed_singleton.isOpen_compl
  have hcov : U ∪ A = univ := eq_univ_iff_forall.mpr fun x => by
    by_cases h : x = x₀
    · exact Or.inl (h ▸ hx₀)
    · exact Or.inr h
  rintro ⟨⟨c, hc⟩⟩
  obtain ⟨N, cU, cA, hdc⟩ := small_decomp hU hA hcov c
  have hcU_cyc : cU ∈ RCyc q U UA := by
    apply (inclMap_mem_subChain_iff q U x₀ (sbdy q U cU)).mp
    have hbd := congr_arg (sbdy q X) hdc
    rw [sbdy_sd_iter, map_add, sbdy_smap, sbdy_smap] at hbd
    have heq2 : smap q (inclMap U) (sbdy q U cU) =
        (sd q X)^[N] (sbdy q X c) + smap q (inclMap A) (sbdy q A cA) := by
      rw [hbd]
      set w1 := smap q (inclMap U) (sbdy q U cU)
      set w2 := smap q (inclMap A) (sbdy q A cA)
      symm
      calc (w1 + w2) + w2 = w1 + (w2 + w2) := by abel
        _ = w1 := by rw [zmod2_add_self, add_zero]
    rw [heq2]
    refine Submodule.add_mem _ ?_ ⟨sbdy q A cA, rfl⟩
    rcases hc with ⟨a0, ha0⟩; rw [← ha0, sd_iter_smap]; exact ⟨(sd q A)^[N] a0, rfl⟩
  refine ⟨Submodule.Quotient.mk ⟨cU, hcU_cyc⟩, (Submodule.Quotient.eq _).mpr ?_⟩
  change smap (q + 1) (inclMap U) cU - c ∈ RBdy q X A
  rw [zmod2_sub_eq_add]
  have hhom := sbdy_sdHIter_succ q N c
  rcases hc with ⟨a0, ha0⟩
  have hsdh : sdHIter q X N (sbdy q X c) ∈ subChain (q + 1) A := by
    rw [← ha0, sdHIter_smap]; exact ⟨sdHIter q A N a0, rfl⟩
  have hdecomp : smap (q + 1) (inclMap U) cU + c =
      sbdy (q + 1) X (sdHIter (q + 1) X N c) +
        (sdHIter q X N (sbdy q X c) + smap (q + 1) (inclMap A) cA) := by
    have hc_eq : c = sbdy (q + 1) X (sdHIter (q + 1) X N c) +
        sdHIter q X N (sbdy q X c) + (smap (q + 1) (inclMap U) cU +
          smap (q + 1) (inclMap A) cA) := by
      rw [← hdc]
      set t1 := (sd (q + 1) X)^[N] c
      calc c = (c + t1) + t1 := by rw [add_assoc, zmod2_add_self, add_zero]
        _ = (sbdy (q + 1) X (sdHIter (q + 1) X N c) + sdHIter q X N (sbdy q X c)) + t1 := by
            rw [hhom]
    set sU := smap (q + 1) (inclMap U) cU
    calc sU + c
        = sU + (sbdy (q + 1) X (sdHIter (q + 1) X N c) + sdHIter q X N (sbdy q X c) +
            (sU + smap (q + 1) (inclMap A) cA)) := by conv_lhs => arg 2; rw [hc_eq]
      _ = sbdy (q + 1) X (sdHIter (q + 1) X N c) +
            (sdHIter q X N (sbdy q X c) + smap (q + 1) (inclMap A) cA) + (sU + sU) := by abel
      _ = _ := by rw [zmod2_add_self, add_zero]
  rw [hdecomp]
  exact Submodule.add_mem_sup ⟨_, rfl⟩ (Submodule.add_mem _ hsdh ⟨cA, rfl⟩)

/-- Excision at a point `x₀ ∈ U` for an open neighborhood `U` in a `T₁` space `X`. -/
noncomputable def rhExcisePoint (q : ℕ) {X : Type} [TopologicalSpace X] [T1Space X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    RH q U {u : U | u.1 ≠ x₀} ≃ₗ[ZMod 2] RH q X {x : X | x ≠ x₀} :=
  LinearEquiv.ofBijective (rhExciseMap q U x₀)
    ⟨rhExciseMap_injective q hU hx₀, rhExciseMap_surjective q hU hx₀⟩

noncomputable def rhContrEquiv (q : ℕ) {X : Type} [TopologicalSpace X] (hX : IsContr X)
    (A : Set X) :
    RH (q + 1) X A ≃ₗ[ZMod 2] SH (q + 1) A := by
  have hinj := smap_injective (q + 1) (f := inclMap A) Subtype.val_injective
  let liftA : RCyc (q + 1) X A → SC (q + 1) A := fun c => Classical.choose c.2
  have hlift : ∀ c : RCyc (q + 1) X A, smap (q + 1) (inclMap A) (liftA c) = sbdy (q + 1) X c.1 :=
    fun c => Classical.choose_spec c.2
  have hcyc : ∀ c : RCyc (q + 1) X A, sbdy q A (liftA c) = 0 := fun c =>
    smap_injective q (f := inclMap A) Subtype.val_injective
      (by rw [map_zero, ← sbdy_smap, hlift c, sbdy_sbdy])
  let connL : RCyc (q + 1) X A →ₗ[ZMod 2] SH (q + 1) A :=
    { toFun := fun c => shMk (liftA c) (hcyc c)
      map_add' := fun c₁ c₂ => by
        refine Eq.trans ?_ (shMk_add (q := q + 1) (liftA c₁) (hcyc c₁) (liftA c₂) (hcyc c₂)).symm
        congr 1
        exact hinj (by rw [map_add, hlift, hlift, hlift]; exact map_add (sbdy (q + 1) X) c₁.1 c₂.1)
      map_smul' := fun r c => by
        fin_cases r
        · dsimp only [RingHom.id_apply]
          set c0 : RCyc (q + 1) X A := (0 : ZMod 2) • c
          have hz0 : c0 = 0 := zero_smul _ c
          have hl0 : liftA c0 = 0 := by
            rw [hz0]; exact hinj (by rw [hlift, map_zero]; exact map_zero _)
          refine ((shMk_eq_zero_iff (q := q + 1) (liftA c0) (hcyc c0)).mpr
            ⟨0, by rw [map_zero, hl0]⟩).trans ?_
          exact (zero_smul (ZMod 2) (shMk (liftA c) (hcyc c))).symm
        · dsimp only [RingHom.id_apply]
          set c1 : RCyc (q + 1) X A := (1 : ZMod 2) • c
          have h1 : c1 = c := one_smul _ c
          have hle : liftA c1 = liftA c := congr_arg liftA h1
          refine Eq.trans ?_ (one_smul (ZMod 2) (shMk (liftA c) (hcyc c))).symm
          congr 1 }
  refine LinearEquiv.ofBijective (Submodule.liftQ _ connL (by
    rintro ⟨c, hc⟩ hmem
    change c ∈ RBdy (q + 1) X A at hmem
    rcases Submodule.mem_sup.mp hmem with ⟨_, ⟨b, rfl⟩, _, ⟨d, rfl⟩, hbd⟩
    refine (shMk_eq_zero_iff (q := q + 1) (liftA ⟨c, hc⟩) _).mpr ?_
    refine ⟨d, hinj ?_⟩
    have hl : smap (q + 1) (inclMap A) (liftA ⟨c, hc⟩) = sbdy (q + 1) X c := hlift ⟨c, hc⟩
    rw [← sbdy_smap, hl, ← hbd, map_add, sbdy_sbdy, zero_add])) ⟨?_, ?_⟩
  · rintro ⟨c₁⟩ ⟨c₂⟩ heq
    have h0 : connL (c₁ + c₂) = 0 := by
      rw [map_add]
      have : connL c₁ = connL c₂ := heq
      rw [this, zmod2_add_self]
    obtain ⟨d, hd⟩ := (shMk_eq_zero_iff (q := q + 1) (liftA (c₁ + c₂)) _).mp h0
    have hz : sbdy (q + 1) X ((c₁ + c₂).1 + smap (q + 2) (inclMap A) d) = 0 := by
      rw [map_add, ← hlift (c₁ + c₂), sbdy_smap, hd, zmod2_add_self]
    have htriv : shMk ((c₁ + c₂).1 + smap (q + 2) (inclMap A) d) hz = 0 :=
      @Subsingleton.elim _ (sh_contr_succ (q + 1) hX) _ _
    obtain ⟨b, hb⟩ := (shMk_eq_zero_iff _ _).mp htriv
    apply (Submodule.Quotient.eq _).mpr
    change c₁.1 - c₂.1 ∈ RBdy (q + 1) X A
    rw [zmod2_sub_eq_add]
    have hceq : c₁.1 + c₂.1 = sbdy (q + 2) X b + smap (q + 2) (inclMap A) d := by
      have hca : (c₁ + c₂).1 = c₁.1 + c₂.1 := rfl
      set u : SC (q + 2) X := smap (q + 2) (inclMap A) d
      have huu : u + u = 0 := zmod2_add_self u
      have h1 : c₁.1 + c₂.1 = ((c₁ + c₂).1 + u) + u := by
        calc c₁.1 + c₂.1 = (c₁.1 + c₂.1) + (u + u) := by rw [huu, add_zero]
          _ = ((c₁.1 + c₂.1) + u) + u := (add_assoc _ _ _).symm
          _ = ((c₁ + c₂).1 + u) + u := rfl
      exact h1.trans (congr_arg (· + u) hb.symm)
    rw [hceq]
    exact Submodule.add_mem_sup ⟨b, rfl⟩ ⟨d, rfl⟩
  · rintro ⟨⟨a, ha⟩⟩
    have hz : sbdy q X (smap (q + 1) (inclMap A) a) = 0 := by
      have ha' : sbdy q A a = 0 := ha
      rw [sbdy_smap, ha', map_zero]
    have htriv : shMk (smap (q + 1) (inclMap A) a) hz = 0 :=
      @Subsingleton.elim _ (sh_contr_succ q hX) _ _
    obtain ⟨c, hc⟩ := (shMk_eq_zero_iff _ _).mp htriv
    have hrc : c ∈ RCyc (q + 1) X A := ⟨a, hc.symm⟩
    refine ⟨Submodule.Quotient.mk ⟨c, hrc⟩, ?_⟩
    change shMk (liftA ⟨c, hrc⟩) _ = shMk a ha
    have heq : liftA ⟨c, hrc⟩ = a := hinj (by rw [hlift, hc])
    subst heq; rfl

lemma shMk_congr {q : ℕ} {X : Type} [TopologicalSpace X]
    {u v : SC q X} (hu : sbdy' q X u = 0) (hv : sbdy' q X v = 0) (h : u = v) :
    shMk u hu = shMk v hv := by
  subst h; rfl

lemma finrank_zero_of_ss {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (h : Subsingleton M) : Module.finrank (ZMod 2) M = 0 :=
  @Module.finrank_zero_of_subsingleton (ZMod 2) M _ _ _ _ h

lemma zmod2_dichotomy (r : ZMod 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma zmod2_pair_cover {v p : ZMod 2 × ZMod 2} (hv : v ≠ 0) (hp0 : p ≠ 0) (hpv : p ≠ v)
    (q : ZMod 2 × ZMod 2) : q = 0 ∨ q = v ∨ q = p ∨ q = p + v := by
  have hz2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := fun r => by
    fin_cases r; exact Or.inl rfl; exact Or.inr rfl
  have hne2 : ∀ {a b : ZMod 2}, a ≠ b → ∀ c : ZMod 2, c = a ∨ c = b := fun {a b} h c => by
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
    · exact absurd rfl h
    · exact hz2 c
    · exact (hz2 c).symm
    · exact absurd rfl h
  by_cases hv1 : v.1 = 0
  · have hv2 : v.2 = 1 := (hz2 v.2).resolve_left fun h => hv (Prod.ext hv1 h)
    have hp1 : p.1 = 1 := (hz2 p.1).resolve_left fun h =>
      (hz2 p.2).elim (fun h2 => hp0 (Prod.ext h h2))
        (fun h2 => hpv (Prod.ext (h.trans hv1.symm) (h2.trans hv2.symm)))
    rcases hz2 q.1 with hq1 | hq1
    · rcases hz2 q.2 with hq2 | hq2
      · exact Or.inl (Prod.ext hq1 hq2)
      · exact Or.inr (Or.inl (Prod.ext (hq1.trans hv1.symm) (hq2.trans hv2.symm)))
    · have hd : p.2 ≠ p.2 + v.2 := fun h => one_ne_zero (hv2.symm.trans (by
        have := congr_arg (p.2 + ·) h; simpa [← add_assoc, zmod2_add_self] using this.symm))
      rcases hne2 hd q.2 with hq2 | hq2
      · exact Or.inr (Or.inr (Or.inl (Prod.ext (hq1.trans hp1.symm) hq2)))
      · exact Or.inr (Or.inr (Or.inr (Prod.ext
          (by change q.1 = p.1 + v.1; rw [hq1, hp1, hv1, add_zero]) hq2)))
  · have hv1' : v.1 = 1 := (hz2 v.1).resolve_left hv1
    rcases hz2 p.1 with hp1 | hp1
    · have hp2 : p.2 = 1 := (hz2 p.2).resolve_left fun h => hp0 (Prod.ext hp1 h)
      rcases hz2 q.1 with hq1 | hq1
      · rcases hz2 q.2 with hq2 | hq2
        · exact Or.inl (Prod.ext hq1 hq2)
        · exact Or.inr (Or.inr (Or.inl (Prod.ext (hq1.trans hp1.symm) (hq2.trans hp2.symm))))
      · have hd : v.2 ≠ p.2 + v.2 := fun h => one_ne_zero (hp2.symm.trans (by
          have := congr_arg (· + v.2) h; simpa [add_assoc, zmod2_add_self] using this.symm))
        rcases hne2 hd q.2 with hq2 | hq2
        · exact Or.inr (Or.inl (Prod.ext (hq1.trans hv1'.symm) hq2))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext
            (by change q.1 = p.1 + v.1; rw [hq1, hp1, hv1', zero_add]) hq2)))
    · have hd : p.2 ≠ v.2 := fun h => hpv (Prod.ext (hp1.trans hv1'.symm) h)
      rcases hz2 q.1 with hq1 | hq1
      · have hd0 : (0 : ZMod 2) ≠ p.2 + v.2 := fun h => hd (zmod2_eq_of_add_eq_zero h.symm)
        rcases hne2 hd0 q.2 with hq2 | hq2
        · exact Or.inl (Prod.ext hq1 hq2)
        · exact Or.inr (Or.inr (Or.inr (Prod.ext
            (by change q.1 = p.1 + v.1; rw [hq1, hp1, hv1', zmod2_add_self]) hq2)))
      · rcases hne2 hd q.2 with hq2 | hq2
        · exact Or.inr (Or.inr (Or.inl (Prod.ext (hq1.trans hp1.symm) hq2)))
        · exact Or.inr (Or.inl (Prod.ext (hq1.trans hv1'.symm) hq2))

/-! #### Spheres, `CrossSpace`, and the Local Topological-Manifold Obstruction -/

def clamp01 : C(ℝ, ℝ) :=
  ⟨fun t => max 0 (min 1 t), continuous_const.max (continuous_const.min continuous_id)⟩

lemma clamp01_zero : clamp01 0 = 0 := by simp [clamp01]
lemma clamp01_one : clamp01 1 = 1 := by simp [clamp01]
lemma clamp01_nonneg (t : ℝ) : 0 ≤ clamp01 t := le_max_left _ _
lemma clamp01_le_one (t : ℝ) : clamp01 t ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma stdSimp_isPreconnected (q : ℕ) : IsPreconnected (univ : Set (StdSimp q)) := by
  intro U V hU hV hcov ⟨x, _, hxU⟩ ⟨y, _, hyV⟩
  let γ : C(ℝ, StdSimp q) :=
    ⟨fun s =>
      let t := clamp01 s
      ⟨fun i => (1 - t) * x.1 i + t * y.1 i,
        fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr (clamp01_le_one s)) (x.2.1 i))
          (mul_nonneg (clamp01_nonneg s) (y.2.1 i)),
        by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, x.2.2, y.2.2, mul_one]; ring⟩,
     Continuous.subtype_mk (continuous_pi fun i =>
       ((continuous_const.sub clamp01.continuous).mul continuous_const).add
         (clamp01.continuous.mul continuous_const)) _⟩
  have h0 : γ 0 = x := Subtype.ext (funext fun i => by simp [γ, clamp01_zero])
  have h1 : γ 1 = y := Subtype.ext (funext fun i => by simp [γ, clamp01_one])
  obtain ⟨t, _, htU, htV⟩ := isPreconnected_Icc (γ ⁻¹' U) (γ ⁻¹' V)
    (hU.preimage γ.continuous) (hV.preimage γ.continuous)
    (fun s _ => hcov (mem_univ (γ s)))
    ⟨0, ⟨le_rfl, zero_le_one⟩, by simpa [h0] using hxU⟩
    ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa [h1] using hyV⟩
  exact ⟨γ t, trivial, htU, htV⟩

lemma bool_simplex_const {q : ℕ} (σ : C(StdSimp q, Bool)) :
    σ = ContinuousMap.const (StdSimp q) (σ (stdVertex q 0)) := by
  ext x
  have hsub := (stdSimp_isPreconnected q) (σ ⁻¹' {false}) (σ ⁻¹' {true})
    ((isOpen_discrete ({false} : Set Bool)).preimage σ.continuous)
    ((isOpen_discrete ({true} : Set Bool)).preimage σ.continuous)
    (fun y _ => by cases σ y <;> simp)
  by_contra hne
  rcases hb : σ (stdVertex q 0) with _ | _ <;> rcases hx : σ x with _ | _
  · exact hne (hx.trans hb.symm)
  · obtain ⟨z, _, hz1, hz2⟩ := hsub ⟨stdVertex q 0, trivial, hb⟩ ⟨x, trivial, hx⟩
    exact Bool.false_ne_true (hz1.symm.trans hz2)
  · obtain ⟨z, _, hz1, hz2⟩ := hsub ⟨x, trivial, hx⟩ ⟨stdVertex q 0, trivial, hb⟩
    exact Bool.false_ne_true (hz1.symm.trans hz2)
  · exact hne (hx.trans hb.symm)

noncomputable def shBoolEquiv (q : ℕ) :
    SH q Bool ≃ₗ[ZMod 2] SH q PUnit × SH q PUnit := by
  let σb : ∀ k, Bool → C(StdSimp k, Bool) := fun k b => ContinuousMap.const _ b
  let σu : ∀ k, C(StdSimp k, PUnit) := fun k => ContinuousMap.const _ PUnit.unit
  let splitC : ∀ k, SC k Bool →ₗ[ZMod 2] SC k PUnit × SC k PUnit := fun k =>
    Finsupp.linearCombination (ZMod 2) fun σ =>
      if σ (stdVertex k 0) = false then (Finsupp.single (σu k) 1, 0)
      else (0, Finsupp.single (σu k) 1)
  let joinC : ∀ k, SC k PUnit × SC k PUnit →ₗ[ZMod 2] SC k Bool := fun k =>
    (smap k (ContinuousMap.const PUnit false)).coprod (smap k (ContinuousMap.const PUnit true))
  have hleft : ∀ (k : ℕ) (c : SC k Bool), joinC k (splitC k c) = c := fun k c =>
    sc_eq_on_single ((joinC k).comp (splitC k)) LinearMap.id (fun σ => by
      have hσ := bool_simplex_const σ
      cases hb : σ (stdVertex k 0) <;>
        simp [splitC, joinC, hb, smap_single] <;>
        (rw [hb] at hσ; rw [← hσ])) c
  have hright : ∀ (k : ℕ) (p : SC k PUnit × SC k PUnit), splitC k (joinC k p) = p := by
    intro k ⟨p₁, p₂⟩
    have hu : ∀ τ : C(StdSimp k, PUnit), τ = σu k := fun τ => by ext x
    have h1 : ∀ a : SC k PUnit, splitC k (smap k (ContinuousMap.const PUnit false) a) = (a, 0) :=
      fun a => sc_eq_on_single ((splitC k).comp (smap k (ContinuousMap.const PUnit false)))
        (LinearMap.inl (ZMod 2) _ _) (fun τ => by
          rw [hu τ]; simp [splitC, smap_single]) a
    have h2 : ∀ a : SC k PUnit, splitC k (smap k (ContinuousMap.const PUnit true) a) = (0, a) :=
      fun a => sc_eq_on_single ((splitC k).comp (smap k (ContinuousMap.const PUnit true)))
        (LinearMap.inr (ZMod 2) _ _) (fun τ => by
          rw [hu τ]; simp [splitC, smap_single]) a
    simp [joinC, h1, h2]
  have hbd_split : ∀ (k : ℕ) (c : SC (k + 1) Bool),
      splitC k (sbdy k Bool c) =
        (sbdy k PUnit (splitC (k + 1) c).1, sbdy k PUnit (splitC (k + 1) c).2) := fun k c => by
    have h1 := congr_arg (fun u => splitC k (sbdy k Bool u)) (hleft (k + 1) c).symm
    rw [h1]
    set p := splitC (k + 1) c
    change splitC k (sbdy k Bool (smap (k + 1) (ContinuousMap.const PUnit false) p.1 +
      smap (k + 1) (ContinuousMap.const PUnit true) p.2)) = _
    rw [map_add, sbdy_smap, sbdy_smap]
    exact hright k (sbdy k PUnit p.1, sbdy k PUnit p.2)
  have hbd'_split : ∀ (k : ℕ) (c : SC k Bool),
      splitC (k - 1) (sbdy' k Bool c) =
        (sbdy' k PUnit (splitC k c).1, sbdy' k PUnit (splitC k c).2) := fun k c => by
    cases k with
    | zero => simp [sbdy', Prod.mk_zero_zero]
    | succ k => exact hbd_split k c
  let toH : SH q Bool →ₗ[ZMod 2] SH q PUnit × SH q PUnit :=
    Submodule.liftQ _
      { toFun := fun z =>
          (shMk (splitC q z.1).1 (by have := hbd'_split q z.1; rw [z.2, map_zero] at this; exact (Prod.ext_iff.mp this).1.symm),
           shMk (splitC q z.1).2 (by have := hbd'_split q z.1; rw [z.2, map_zero] at this; exact (Prod.ext_iff.mp this).2.symm))
        map_add' := fun a b => Prod.ext
          (by have hm : (splitC q (a + b).1).1 = (splitC q a.1).1 + (splitC q b.1).1 :=
                congr_arg Prod.fst (map_add (splitC q) a.1 b.1)
              have hmk : ∀ (u v : SC q PUnit) (hu : sbdy' q PUnit u = 0) (hv : sbdy' q PUnit v = 0),
                  u = v → shMk u hu = shMk v hv := fun u v _ _ h => by subst h; rfl
              exact (hmk _ _ _ _ hm).trans (shMk_add _ _ _ _).symm)
          (by have hm : (splitC q (a + b).1).2 = (splitC q a.1).2 + (splitC q b.1).2 :=
                congr_arg Prod.snd (map_add (splitC q) a.1 b.1)
              have hmk : ∀ (u v : SC q PUnit) (hu : sbdy' q PUnit u = 0) (hv : sbdy' q PUnit v = 0),
                  u = v → shMk u hu = shMk v hv := fun u v _ _ h => by subst h; rfl
              exact (hmk _ _ _ _ hm).trans (shMk_add _ _ _ _).symm)
        map_smul' := fun r a => by
          fin_cases r
          · dsimp only [RingHom.id_apply]
            set a0 : SCyc q Bool := (0 : ZMod 2) • a
            have hz : a0 = 0 := zero_smul _ a
            refine Prod.ext ?_ ?_
            · refine ((shMk_eq_zero_iff (splitC q a0.1).1 _).mpr ⟨0, by simp [hz]⟩).trans ?_
              exact (zero_smul (ZMod 2) _).symm
            · refine ((shMk_eq_zero_iff (splitC q a0.1).2 _).mpr ⟨0, by simp [hz]⟩).trans ?_
              exact (zero_smul (ZMod 2) _).symm
          · dsimp only [RingHom.id_apply]
            set a1 : SCyc q Bool := (1 : ZMod 2) • a
            have h1 : a1.1 = a.1 := congr_arg Subtype.val (one_smul _ a)
            refine Prod.ext ?_ ?_
            · have hmk : ∀ (u v : SC q PUnit) (hu : sbdy' q PUnit u = 0) (hv : sbdy' q PUnit v = 0),
                  u = v → shMk u hu = shMk v hv := fun u v _ _ h => by subst h; rfl
              exact (hmk (splitC q a1.1).1 (splitC q a.1).1 _ _ (congr_arg (fun c => (splitC q c).1) h1)).trans
                (one_smul (ZMod 2) (shMk (splitC q a.1).1 _)).symm
            · have hmk : ∀ (u v : SC q PUnit) (hu : sbdy' q PUnit u = 0) (hv : sbdy' q PUnit v = 0),
                  u = v → shMk u hu = shMk v hv := fun u v _ _ h => by subst h; rfl
              exact (hmk (splitC q a1.1).2 (splitC q a.1).2 _ _ (congr_arg (fun c => (splitC q c).2) h1)).trans
                (one_smul (ZMod 2) (shMk (splitC q a.1).2 _)).symm }
      (by
        rintro ⟨c, hc⟩ ⟨d, rfl⟩
        have hbd := hbd_split q d
        refine Prod.ext ?_ ?_
        · change shMk (splitC q (sbdy q Bool d)).1 _ = 0
          rw [shMk_eq_zero_iff]; exact ⟨(splitC (q + 1) d).1, (Prod.ext_iff.mp hbd).1.symm⟩
        · change shMk (splitC q (sbdy q Bool d)).2 _ = 0
          rw [shMk_eq_zero_iff]; exact ⟨(splitC (q + 1) d).2, (Prod.ext_iff.mp hbd).2.symm⟩)
  let fromH : SH q PUnit × SH q PUnit →ₗ[ZMod 2] SH q Bool :=
    (shMap q (ContinuousMap.const PUnit false)).coprod
      (shMap q (ContinuousMap.const PUnit true))
  refine LinearEquiv.ofLinearMap toH fromH ?_ ?_
  · apply LinearMap.ext; rintro ⟨⟨⟨c, hc⟩⟩, ⟨⟨c', hc'⟩⟩⟩
    have hfst : toH (fromH (shMk c hc, 0)) = (shMk c hc, 0) := by
      have hr := hright q (c, 0)
      change toH (shMap q (ContinuousMap.const PUnit false) (shMk c hc) + 0) = (shMk c hc, 0)
      rw [add_zero, shMap_mk q (ContinuousMap.const PUnit false) c hc]
      refine Prod.ext ?_ ?_
      · have hje : smap q (ContinuousMap.const PUnit false) c = joinC q (c, 0) := by simp [joinC]
        exact shMk_congr _ hc ((congr_arg (fun u => (splitC q u).1) hje).trans (congr_arg Prod.fst hr))
      · have hje : smap q (ContinuousMap.const PUnit false) c = joinC q (c, 0) := by simp [joinC]
        refine (shMk_eq_zero_iff (splitC q (smap q (ContinuousMap.const PUnit false) c)).2 _).mpr ⟨0, ?_⟩
        rw [map_zero, hje]; exact (congr_arg Prod.snd hr).symm
    have hsnd : toH (fromH (0, shMk c' hc')) = (0, shMk c' hc') := by
      let c := c'; let hc := hc'
      have hr := hright q (0, c)
      change toH (0 + shMap q (ContinuousMap.const PUnit true) (shMk c hc)) = (0, shMk c hc)
      rw [zero_add, shMap_mk q (ContinuousMap.const PUnit true) c hc]
      refine Prod.ext ?_ ?_
      · have hje : smap q (ContinuousMap.const PUnit true) c = joinC q (0, c) := by simp [joinC]
        refine (shMk_eq_zero_iff (splitC q (smap q (ContinuousMap.const PUnit true) c)).1 _).mpr ⟨0, ?_⟩
        rw [map_zero, hje]; exact (congr_arg Prod.fst hr).symm
      · have hje : smap q (ContinuousMap.const PUnit true) c = joinC q (0, c) := by simp [joinC]
        exact shMk_congr _ hc ((congr_arg (fun u => (splitC q u).2) hje).trans (congr_arg Prod.snd hr))
    have hsplit_p : (shMk c hc, shMk c' hc') = (shMk c hc, 0) + (0, shMk c' hc') := by simp
    change toH (fromH (shMk c hc, shMk c' hc')) = (shMk c hc, shMk c' hc')
    rw [hsplit_p, map_add, map_add, hfst, hsnd]
  · apply LinearMap.ext; rintro ⟨⟨c, hc⟩⟩
    change fromH (toH (shMk c hc)) = shMk c hc
    change shMap q (ContinuousMap.const PUnit false) (shMk (splitC q c).1 _) +
      shMap q (ContinuousMap.const PUnit true) (shMk (splitC q c).2 _) = shMk c hc
    rw [shMap_mk q, shMap_mk q, shMk_add]
    exact (shMk_eq_iff _ _ _ _).mpr ⟨0, by rw [map_zero]; change 0 = joinC q (splitC q c) + c; rw [hleft, zmod2_add_self]⟩

/-- Unit `m`-sphere in `ℝ^{m + 1}`. -/
abbrev Sph (m : ℕ) : Type :=
  {x : Fin (m + 1) → ℝ // ∑ i, (x i) ^ 2 = 1}

lemma sph_zero_homeo_bool : Nonempty (Sph 0 ≃ₜ Bool) := by
  refine ⟨{
    toFun := fun x => if 0 ≤ x.1 0 then true else false
    invFun := fun b => if b then ⟨fun _ => 1, by simp⟩ else ⟨fun _ => -1, by simp⟩
    left_inv := fun x => Subtype.ext (funext fun i => by
      rw [Fin.eq_zero i]
      have hx : (x.1 0) ^ 2 = 1 := by simpa using x.2
      rcases sq_eq_one_iff.mp hx with h | h
      · simp [h]
      · have hn : ¬ (0 : ℝ) ≤ -1 := by norm_num
        simp [h, hn])
    right_inv := fun b => by cases b <;> simp [show ¬ (0 : ℝ) ≤ -1 by norm_num]
    continuous_toFun := by
      rw [continuous_iff_continuousAt]; intro x
      have hx : (x.1 0) ^ 2 = 1 := by simpa using x.2
      have hne : x.1 0 ≠ 0 := fun h0 => by simp [h0] at hx
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have ho : IsOpen {y : Sph 0 | y.1 0 < 0} :=
          isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const
        exact continuousAt_const.congr (Filter.mem_of_superset (ho.mem_nhds hlt)
          fun y (hy : y.1 0 < 0) => by
            show (if 0 ≤ x.1 0 then true else false) = (if 0 ≤ y.1 0 then true else false)
            rw [if_neg (not_le.mpr hlt), if_neg (not_le.mpr hy)])
      · have ho : IsOpen {y : Sph 0 | 0 < y.1 0} :=
          isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
        exact continuousAt_const.congr (Filter.mem_of_superset (ho.mem_nhds hgt)
          fun y (hy : 0 < y.1 0) => by
            show (if 0 ≤ x.1 0 then true else false) = (if 0 ≤ y.1 0 then true else false)
            rw [if_pos hgt.le, if_pos hy.le])
    continuous_invFun := continuous_bot }⟩

lemma sph_zero_sh_zero : Nonempty (SH 0 (Sph 0) ≃ₗ[ZMod 2] ZMod 2 × ZMod 2) := by
  obtain ⟨e⟩ := sph_zero_homeo_bool
  let f : C(Sph 0, Bool) := ⟨e, e.continuous⟩
  let g : C(Bool, Sph 0) := ⟨e.symm, e.continuous_symm⟩
  have he : SH 0 (Sph 0) ≃ₗ[ZMod 2] SH 0 Bool :=
    shEquivOfHE 0 f g ContinuousMap.snd (fun x => (e.symm_apply_apply x).symm) (fun _ => rfl)
      ContinuousMap.snd (fun b => (e.apply_symm_apply b).symm) (fun _ => rfl)
  exact ⟨(he.trans (shBoolEquiv 0)).trans (punit_sh_zero_equiv.prodCongr punit_sh_zero_equiv)⟩

lemma sph_zero_sh_succ (q : ℕ) : Subsingleton (SH (q + 1) (Sph 0)) := by
  obtain ⟨e⟩ := sph_zero_homeo_bool
  let f : C(Sph 0, Bool) := ⟨e, e.continuous⟩
  let g : C(Bool, Sph 0) := ⟨e.symm, e.continuous_symm⟩
  have he : SH (q + 1) (Sph 0) ≃ₗ[ZMod 2] SH (q + 1) Bool :=
    shEquivOfHE (q + 1) f g ContinuousMap.snd (fun x => (e.symm_apply_apply x).symm) (fun _ => rfl)
      ContinuousMap.snd (fun b => (e.apply_symm_apply b).symm) (fun _ => rfl)
  have hp := isContr_punit_sh_succ q
  exact (he.trans (shBoolEquiv (q + 1))).toEquiv.subsingleton_congr.mpr
    (@instSubsingletonProd _ _ hp hp)

lemma norm_sq_pos_normalize {k : ℕ} {v : Fin (k + 1) → ℝ} (hv : 0 < ∑ i, (v i) ^ 2) :
    ∑ i, (v i / Real.sqrt (∑ j, (v j) ^ 2)) ^ 2 = 1 := by
  simp_rw [div_pow, Real.sq_sqrt hv.le, ← Finset.sum_div, div_self hv.ne']

lemma sph_cap_pos_contr (m : ℕ) :
    IsContr ({x : Sph (m + 1) | -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))} : Set (Sph (m + 1))) := by
  let U : Set (Sph (m + 1)) := {x | -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))}
  let pN : Fin (m + 2) → ℝ := Pi.single (Fin.last (m + 1)) 1
  have hpN : ∑ i, (pN i) ^ 2 = 1 := by
    rw [Finset.sum_eq_single (Fin.last (m + 1))]
    · simp [pN]
    · intro i _ hi; simp [pN, Pi.single_eq_of_ne hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  let uN : U := ⟨⟨pN, hpN⟩, by change -(1 / 2 : ℝ) < pN (Fin.last (m + 1)); simp [pN]; norm_num⟩
  let raw : ℝ × U → Fin (m + 2) → ℝ := fun p i =>
    (1 - clamp01 p.1) * p.2.1.1 i + clamp01 p.1 * pN i
  have hpos : ∀ p : ℝ × U, 0 < ∑ i, (raw p i) ^ 2 := fun ⟨t, x⟩ => by
    set s := clamp01 t
    have hs0 : 0 ≤ s := clamp01_nonneg t
    have hs1 : s ≤ 1 := clamp01_le_one t
    have hcalc : ∑ i, (raw (t, x) i) ^ 2 =
        (1 - s) ^ 2 + s ^ 2 + 2 * s * (1 - s) * x.1.1 (Fin.last (m + 1)) := by
      have hexp : ∀ i, (raw (t, x) i) ^ 2 =
          (1 - s) ^ 2 * (x.1.1 i) ^ 2 + s ^ 2 * (pN i) ^ 2 +
          2 * s * (1 - s) * (x.1.1 i * pN i) := fun i => by dsimp [raw, s]; ring
      simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2, hpN, mul_one]
      congr 1; congr 1
      rw [Finset.sum_eq_single (Fin.last (m + 1))]
      · simp [pN]
      · intro i _ hi; simp [pN, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcalc]
    have hx : -(1 / 2 : ℝ) < x.1.1 (Fin.last (m + 1)) := x.2
    have hmul : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
    nlinarith [sq_nonneg (1 - 2 * s)]
  have hmem : ∀ p : ℝ × U, -(1 / 2 : ℝ) <
      raw p (Fin.last (m + 1)) / Real.sqrt (∑ i, (raw p i) ^ 2) := fun ⟨t, x⟩ => by
    set s := clamp01 t
    have hs0 : 0 ≤ s := clamp01_nonneg t
    have hs1 : s ≤ 1 := clamp01_le_one t
    have hsq := hpos (t, x)
    have hsqrt : 0 < Real.sqrt (∑ i, (raw (t, x) i) ^ 2) := Real.sqrt_pos.mpr hsq
    change -(1 / 2 : ℝ) < raw (t, x) (Fin.last (m + 1)) /
        Real.sqrt (∑ i, (raw (t, x) i) ^ 2)
    rw [lt_div_iff₀ hsqrt]
    have hr : raw (t, x) (Fin.last (m + 1)) =
        (1 - s) * x.1.1 (Fin.last (m + 1)) + s := by simp [raw, s, pN]
    have hle1 : Real.sqrt (∑ i, (raw (t, x) i) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      have hxle : x.1.1 (Fin.last (m + 1)) ≤ 1 := by
        have : (x.1.1 (Fin.last (m + 1))) ^ 2 ≤ 1 := by
          have hsum := x.1.2
          have hle : (x.1.1 (Fin.last (m + 1))) ^ 2 ≤ ∑ j, (x.1.1 j) ^ 2 :=
            Finset.single_le_sum (f := fun j => (x.1.1 j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ _)
          linarith
        nlinarith
      have hcalc : ∑ i, (raw (t, x) i) ^ 2 =
          (1 - s) ^ 2 + s ^ 2 + 2 * s * (1 - s) * x.1.1 (Fin.last (m + 1)) := by
        have hexp : ∀ i, (raw (t, x) i) ^ 2 =
            (1 - s) ^ 2 * (x.1.1 i) ^ 2 + s ^ 2 * (pN i) ^ 2 +
            2 * s * (1 - s) * (x.1.1 i * pN i) := fun i => by dsimp [raw, s]; ring
        simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2, hpN, mul_one]
        congr 2; rw [Finset.sum_eq_single (Fin.last (m + 1))]
        · simp [pN]
        · intro i _ hi; simp [pN, Pi.single_eq_of_ne hi]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hcalc]
      have hmul : 0 ≤ s * (1 - s) := mul_nonneg hs0 (sub_nonneg.mpr hs1)
      nlinarith
    have hx : -(1 / 2 : ℝ) < x.1.1 (Fin.last (m + 1)) := x.2
    rw [hr]
    by_cases hs_lt : s < 1
    · have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt
      by_cases hb0 : 0 ≤ (1 - s) * x.1.1 (Fin.last (m + 1)) + s
      · linarith
      · have hb0' : (1 - s) * x.1.1 (Fin.last (m + 1)) + s < 0 := not_le.mp hb0
        have hb_gt : -(1 - s) / 2 + s < (1 - s) * x.1.1 (Fin.last (m + 1)) + s := by nlinarith
        have hs_third : 3 * s < 1 := by linarith
        have hsum_eq : ∑ i, (raw (t, x) i) ^ 2 =
            (1 - s) ^ 2 + s ^ 2 + 2 * s * (1 - s) * x.1.1 (Fin.last (m + 1)) := by
          have hexp : ∀ i, (raw (t, x) i) ^ 2 =
              (1 - s) ^ 2 * (x.1.1 i) ^ 2 + s ^ 2 * (pN i) ^ 2 +
              2 * s * (1 - s) * (x.1.1 i * pN i) := fun i => by dsimp [raw, s]; ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, x.1.2, hpN, mul_one]
          congr 2; rw [Finset.sum_eq_single (Fin.last (m + 1))]
          · simp [pN]
          · intro i _ hi; simp [pN, Pi.single_eq_of_ne hi]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h4 : 4 * ((1 - s) * x.1.1 (Fin.last (m + 1)) + s) ^ 2 <
            ∑ i, (raw (t, x) i) ^ 2 := by
          rw [hsum_eq]
          have h1 : 4 * ((1 - s) * x.1.1 (Fin.last (m + 1)) + s) ^ 2 < (1 - 3 * s) ^ 2 := by
            nlinarith
          have h2 : 1 - 3 * s + 3 * s ^ 2 ≤
              (1 - s) ^ 2 + s ^ 2 + 2 * s * (1 - s) * x.1.1 (Fin.last (m + 1)) := by
            nlinarith [mul_nonneg hs0 h1ms.le]
          nlinarith
        have hsq_r := Real.sq_sqrt hsq.le
        nlinarith
    · have hseq : s = 1 := le_antisymm hs1 (not_lt.mp hs_lt)
      rw [hseq]; have h1 : ∑ i, (raw (t, x) i) ^ 2 = 1 := by
        have : raw (t, x) = pN := funext fun i => by dsimp [raw]; change (1 - s) * _ + s * _ = _; rw [hseq]; ring
        rw [this, hpN]
      rw [h1, Real.sqrt_one]; norm_num
  have hraw_cont : Continuous raw := continuous_pi fun i =>
    ((continuous_const.sub (clamp01.continuous.comp continuous_fst)).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd)))).add
      ((clamp01.continuous.comp continuous_fst).mul continuous_const)
  refine ⟨uN, ⟨fun p => ⟨⟨fun i => raw p i / Real.sqrt (∑ j, (raw p j) ^ 2),
      norm_sq_pos_normalize (hpos p)⟩, hmem p⟩,
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i =>
      ((continuous_apply i).comp hraw_cont).div
        (Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp hraw_cont).pow 2))
        (fun p => (Real.sqrt_pos.mpr (hpos p)).ne')) _) _⟩, ?_, ?_⟩
  · intro x; apply Subtype.ext; apply Subtype.ext; funext i
    simp [raw, clamp01_zero, x.1.2]
  · intro x; apply Subtype.ext; apply Subtype.ext; funext i
    simp [raw, clamp01_one, hpN, uN]

lemma sph_cap_neg_contr (m : ℕ) :
    IsContr ({x : Sph (m + 1) | x.1 (Fin.last (m + 1)) < (1 / 2 : ℝ)} : Set (Sph (m + 1))) := by
  let Upos : Set (Sph (m + 1)) := {x | -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))}
  let Uneg : Set (Sph (m + 1)) := {x | x.1 (Fin.last (m + 1)) < (1 / 2 : ℝ)}
  obtain ⟨u₀, H, h0, h1⟩ := sph_cap_pos_contr m
  let flip : C(Sph (m + 1), Sph (m + 1)) :=
    ⟨fun x => ⟨fun i => -x.1 i, by simp [x.2]⟩,
     Continuous.subtype_mk (continuous_pi fun i =>
       ((continuous_apply i).comp continuous_subtype_val).neg) fun x => by
       simpa using x.2⟩
  let toPos : C(Uneg, Upos) := ⟨fun x => ⟨flip x.1, by have hx : x.1.1 (Fin.last (m + 1)) < 1 / 2 := x.2; change -(1 / 2 : ℝ) < -x.1.1 (Fin.last (m + 1)); linarith⟩,
    Continuous.subtype_mk (flip.continuous.comp continuous_subtype_val) fun x => by
      have hx : x.1.1 (Fin.last (m + 1)) < 1 / 2 := x.2; change -(1 / 2 : ℝ) < -x.1.1 (Fin.last (m + 1)); linarith⟩
  let toNeg : C(Upos, Uneg) := ⟨fun x => ⟨flip x.1, by have hx : -(1 / 2 : ℝ) < x.1.1 (Fin.last (m + 1)) := x.2; change -x.1.1 (Fin.last (m + 1)) < 1 / 2; linarith⟩,
    Continuous.subtype_mk (flip.continuous.comp continuous_subtype_val) fun x => by
      have hx : -(1 / 2 : ℝ) < x.1.1 (Fin.last (m + 1)) := x.2; change -x.1.1 (Fin.last (m + 1)) < 1 / 2; linarith⟩
  exact ⟨toNeg u₀, toNeg.comp (H.comp (ContinuousMap.prodMap (ContinuousMap.id ℝ) toPos)),
    fun x => by
      change toNeg (H (0, toPos x)) = x
      rw [h0]; apply Subtype.ext; apply Subtype.ext; funext i; simp [toPos, toNeg, flip],
    fun x => by simp [h1]⟩

noncomputable def sphBandEquiv (q m : ℕ) :
    let U₁ : Set (Sph (m + 1)) := {x | -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))}
    let U₂ : Set (Sph (m + 1)) := {x | x.1 (Fin.last (m + 1)) < (1 / 2 : ℝ)}
    SH q (U₁ ∩ U₂ : Set (Sph (m + 1))) ≃ₗ[ZMod 2] SH q (Sph m) := by
  intro U₁ U₂
  let f : C((U₁ ∩ U₂ : Set (Sph (m + 1))), Sph m) :=
    have hpos : ∀ x : (U₁ ∩ U₂ : Set (Sph (m + 1))),
        0 < ∑ i : Fin (m + 1), (x.1.1 i.castSucc) ^ 2 := fun x => by
      have hs := x.1.2; rw [Fin.sum_univ_castSucc] at hs
      have h1 : -(1 / 2 : ℝ) < x.1.1 (Fin.last (m + 1)) := x.2.1
      have h2 : x.1.1 (Fin.last (m + 1)) < (1 / 2 : ℝ) := x.2.2
      nlinarith
    ⟨fun x => ⟨fun i => x.1.1 i.castSucc /
        Real.sqrt (∑ j : Fin (m + 1), (x.1.1 j.castSucc) ^ 2),
      norm_sq_pos_normalize (hpos x)⟩,
     Continuous.subtype_mk (continuous_pi fun i =>
       by
         have hcoord : ∀ k : Fin (m + 2),
             Continuous (fun x : (U₁ ∩ U₂ : Set (Sph (m + 1))) => x.1.1 k) := fun k =>
           (continuous_apply k).comp (continuous_subtype_val.comp continuous_subtype_val)
         exact (hcoord i.castSucc).div
           (Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => (hcoord j.castSucc).pow 2))
           (fun x => (Real.sqrt_pos.mpr (hpos x)).ne')) _⟩
  let g0fn : Sph m → Fin (m + 2) → ℝ := fun y => @Fin.snoc (m + 1) (fun _ => ℝ) y.1 0
  have hg0m : ∀ y : Sph m, ∑ i : Fin (m + 2), (g0fn y i) ^ 2 = 1 := fun y => by
    dsimp only [g0fn]; rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    exact y.2
  have hg0fn : Continuous g0fn := continuous_pi fun i => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have h : (fun y : Sph m => g0fn y j.castSucc) = fun y => y.1 j :=
        funext fun y => @Fin.snoc_castSucc (m + 1) (fun _ => ℝ) 0 y.1 j
      rw [h]; exact (continuous_apply j).comp continuous_subtype_val
    · have h : (fun y : Sph m => g0fn y (Fin.last (m + 1))) = fun _ => (0 : ℝ) :=
        funext fun y => @Fin.snoc_last (m + 1) (fun _ => ℝ) 0 y.1
      rw [h]; exact continuous_const
  let g0 : Sph m → Sph (m + 1) := fun y => ⟨g0fn y, hg0m y⟩
  have hg0 : Continuous g0 := Continuous.subtype_mk hg0fn hg0m
  have hgmem : ∀ y : Sph m, g0 y ∈ U₁ ∩ U₂ := fun y => by
    have hl : (g0 y).1 (Fin.last (m + 1)) = 0 := @Fin.snoc_last (m + 1) (fun _ => ℝ) 0 y.1
    exact ⟨by change -(1 / 2 : ℝ) < (g0 y).1 (Fin.last (m + 1)); rw [hl]; norm_num,
           by change (g0 y).1 (Fin.last (m + 1)) < 1 / 2; rw [hl]; norm_num⟩
  let g : C(Sph m, (U₁ ∩ U₂ : Set (Sph (m + 1)))) :=
    ⟨fun y => ⟨g0 y, hgmem y⟩, Continuous.subtype_mk hg0 hgmem⟩
  have hfg : ∀ y : Sph m, f (g y) = y := fun y => by
    apply Subtype.ext; funext i
    simp [f, g, g0, g0fn, y.2]
  let raw : ℝ × (U₁ ∩ U₂ : Set (Sph (m + 1))) → Fin (m + 2) → ℝ := fun p =>
    Fin.snoc (fun j : Fin (m + 1) => p.2.1.1 j.castSucc)
      (clamp01 p.1 * p.2.1.1 (Fin.last (m + 1)))
  have hsum_eq : ∀ p : ℝ × (U₁ ∩ U₂ : Set (Sph (m + 1))),
      ∑ i, (raw p i) ^ 2 = (∑ j : Fin (m + 1), (p.2.1.1 j.castSucc) ^ 2) +
        (clamp01 p.1) ^ 2 * (p.2.1.1 (Fin.last (m + 1))) ^ 2 := fun p => by
    rw [Fin.sum_univ_castSucc]; simp [raw, mul_pow]
  have hbase_pos : ∀ x : (U₁ ∩ U₂ : Set (Sph (m + 1))),
      (3 / 4 : ℝ) < ∑ j : Fin (m + 1), (x.1.1 j.castSucc) ^ 2 := fun x => by
    have hs := x.1.2; rw [Fin.sum_univ_castSucc] at hs
    have h1 : -(1 / 2 : ℝ) < x.1.1 (Fin.last (m + 1)) := x.2.1
    have h2 : x.1.1 (Fin.last (m + 1)) < (1 / 2 : ℝ) := x.2.2
    nlinarith
  have hrpos : ∀ p, 0 < ∑ i, (raw p i) ^ 2 := fun p => by
    rw [hsum_eq]; have := hbase_pos p.2; nlinarith [sq_nonneg (clamp01 p.1 * p.2.1.1 (Fin.last (m + 1)))]
  have hrmem : ∀ p,
      let z : Sph (m + 1) := ⟨fun i => raw p i / Real.sqrt (∑ k, (raw p k) ^ 2),
        norm_sq_pos_normalize (hrpos p)⟩
      z ∈ U₁ ∩ U₂ := fun p => by
    have hsq_lt : (raw p (Fin.last (m + 1)) / Real.sqrt (∑ k, (raw p k) ^ 2)) ^ 2 < 1 / 4 := by
      rw [div_pow, Real.sq_sqrt (hrpos p).le, div_lt_iff₀ (hrpos p), hsum_eq]
      simp only [raw, Fin.snoc_last, mul_pow]
      have hs0 := clamp01_nonneg p.1; have hs1 := clamp01_le_one p.1
      have hcsq : (clamp01 p.1) ^ 2 ≤ 1 := by nlinarith
      have hlsq : (p.2.1.1 (Fin.last (m + 1))) ^ 2 < 1 / 4 := by
        have h1 : -(1 / 2 : ℝ) < p.2.1.1 (Fin.last (m + 1)) := p.2.2.1
        have h2 : p.2.1.1 (Fin.last (m + 1)) < (1 / 2 : ℝ) := p.2.2.2
        nlinarith
      have hprod : (clamp01 p.1) ^ 2 * (p.2.1.1 (Fin.last (m + 1))) ^ 2 < 1 / 4 := by
        have hle : (clamp01 p.1) ^ 2 * (p.2.1.1 (Fin.last (m + 1))) ^ 2 ≤
            1 * (p.2.1.1 (Fin.last (m + 1))) ^ 2 :=
          mul_le_mul_of_nonneg_right hcsq (sq_nonneg _)
        linarith
      have hbp := hbase_pos p.2
      have htot : (∑ j : Fin (m + 1), (p.2.1.1 j.castSucc) ^ 2) +
          (p.2.1.1 (Fin.last (m + 1))) ^ 2 = 1 := by
        have := p.2.1.2; rwa [Fin.sum_univ_castSucc] at this
      have h3 : (clamp01 p.1) ^ 2 * (p.2.1.1 (Fin.last (m + 1))) ^ 2 * 3 <
          3 / 4 := by linarith
      nlinarith
    have habs : |raw p (Fin.last (m + 1)) / Real.sqrt (∑ k, (raw p k) ^ 2)| < 1 / 2 := by
      have : (raw p (Fin.last (m + 1)) / Real.sqrt (∑ k, (raw p k) ^ 2)) ^ 2 < (1 / 2 : ℝ) ^ 2 :=
        by linarith
      exact abs_lt_of_sq_lt_sq this (by norm_num)
    rw [abs_lt] at habs
    exact habs
  have hraw_cont : Continuous raw := continuous_pi fun i => by
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp only [raw, Fin.snoc_castSucc]
      exact (continuous_apply j.castSucc).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    · simp only [raw, Fin.snoc_last]
      exact (clamp01.continuous.comp continuous_fst).mul
        ((continuous_apply _).comp
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  let H₁ : C(ℝ × (U₁ ∩ U₂ : Set (Sph (m + 1))), (U₁ ∩ U₂ : Set (Sph (m + 1)))) :=
    ⟨fun p => ⟨⟨fun i => raw p i / Real.sqrt (∑ k, (raw p k) ^ 2),
        norm_sq_pos_normalize (hrpos p)⟩, hrmem p⟩,
     Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun i =>
       ((continuous_apply i).comp hraw_cont).div
         (Real.continuous_sqrt.comp (continuous_finsetSum _ fun k _ =>
           ((continuous_apply k).comp hraw_cont).pow 2))
         (fun p => (Real.sqrt_pos.mpr (hrpos p)).ne')) _) _⟩
  refine shEquivOfHE q f g H₁ (fun x => ?_) (fun x => ?_)
    ContinuousMap.snd (fun y => (hfg y).symm) (fun _ => rfl)
  · apply Subtype.ext; apply Subtype.ext; funext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [H₁, hsum_eq, clamp01_zero, raw, f, g, g0, g0fn]
    · simp [H₁, raw, clamp01_zero, g, g0, g0fn]
  · apply Subtype.ext; apply Subtype.ext; funext i
    have h1 : ∑ k, (raw (1, x) k) ^ 2 = 1 := by
      rw [hsum_eq, clamp01_one, one_pow, one_mul]
      have := x.1.2; rwa [Fin.sum_univ_castSucc] at this
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · simp [H₁, h1, raw]
    · change raw (1, x) (Fin.last (m + 1)) / Real.sqrt (∑ k, (raw (1, x) k) ^ 2) = _
      rw [h1, Real.sqrt_one, div_one]; simp [raw, clamp01_one]

lemma aug_sh_ne_zero {X : Type} [TopologicalSpace X] (x₀ : X) :
    shMk (Finsupp.single (ContinuousMap.const (StdSimp 0) x₀) 1) rfl ≠ (0 : SH 0 X) := by
  intro h0
  obtain ⟨d, hd⟩ := (shMk_eq_zero_iff _ _).mp h0
  have := congr_arg (aug X) hd
  rw [aug_sbdy] at this
  simp [aug] at this

lemma exact_equiv_of_subsingleton {A B C D : Type}
    [AddCommGroup A] [Module (ZMod 2) A] [AddCommGroup B] [Module (ZMod 2) B]
    [AddCommGroup C] [Module (ZMod 2) C] [AddCommGroup D] [Module (ZMod 2) D]
    (f : A →ₗ[ZMod 2] B) (g : B →ₗ[ZMod 2] C) (k : C →ₗ[ZMod 2] D)
    (h1 : LinearMap.ker g = LinearMap.range f)
    (h2 : LinearMap.ker k = LinearMap.range g)
    (hA : Subsingleton A) (hD : Subsingleton D) :
    Nonempty (B ≃ₗ[ZMod 2] C) := by
  refine ⟨LinearEquiv.ofBijective g ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, h1, eq_bot_iff]
    rintro _ ⟨a, rfl⟩; rw [Subsingleton.elim a 0, map_zero]; exact Submodule.zero_mem _
  · rw [← LinearMap.range_eq_top, ← h2, eq_top_iff]
    intro c _; exact Subsingleton.elim (k c) 0

lemma sph_sh_succ_susp (q m : ℕ) :
    Nonempty (SH (q + 2) (Sph (m + 1)) ≃ₗ[ZMod 2] SH (q + 1) (Sph m)) := by
  let U₁ : Set (Sph (m + 1)) := {x | -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))}
  let U₂ : Set (Sph (m + 1)) := {x | x.1 (Fin.last (m + 1)) < (1 / 2 : ℝ)}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const
    ((continuous_apply _).comp continuous_subtype_val)
  have hU₂ : IsOpen U₂ := isOpen_lt
    ((continuous_apply _).comp continuous_subtype_val) continuous_const
  have hcov : U₁ ∪ U₂ = univ := eq_univ_iff_forall.mpr fun x => by
    by_cases h : x.1 (Fin.last (m + 1)) < 1 / 2
    · exact Or.inr h
    · exact Or.inl (by have h' := not_lt.mp h; change -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1)); linarith)
  have h1 := sh_contr_succ (q + 1) (sph_cap_pos_contr m)
  have h2 := sh_contr_succ (q + 1) (sph_cap_neg_contr m)
  have h3 := sh_contr_succ q (sph_cap_pos_contr m)
  have h4 := sh_contr_succ q (sph_cap_neg_contr m)
  obtain ⟨e⟩ := exact_equiv_of_subsingleton (mvSum (q + 2) U₁ U₂)
    (mvConn (q + 1) hU₁ hU₂ hcov) (mvInc (q + 1) U₁ U₂)
    (mv_exact_X (q + 1) hU₁ hU₂ hcov) (mv_exact_inter (q + 1) hU₁ hU₂ hcov)
    (@instSubsingletonProd _ _ h1 h2) (@instSubsingletonProd _ _ h3 h4)
  exact ⟨e.trans (sphBandEquiv (q + 1) m)⟩

lemma zmod2_pair_surj_dim {M : Type} [AddCommGroup M] [Module (ZMod 2) M]
    (ψ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] M) (hsurj : Function.Surjective ψ)
    {vker : ZMod 2 × ZMod 2} (hv_ne : vker ≠ 0) (hv_z : ψ vker = 0)
    {m0 : M} (h0_ne : m0 ≠ 0) :
    Nonempty (M ≃ₗ[ZMod 2] ZMod 2) ∧ LinearMap.ker ψ = Submodule.span (ZMod 2) {vker} := by
  have hz2 : ∀ r : ZMod 2, r = 0 ∨ r = 1 := fun r => by
    fin_cases r; exact Or.inl rfl; exact Or.inr rfl
  have hsp : ∀ a b : ZMod 2, ψ (a, b) = a • ψ (1, 0) + b • ψ (0, 1) := fun a b => by
    have he : ((a, b) : ZMod 2 × ZMod 2) = a • (1, 0) + b • (0, 1) := by ext <;> simp
    rw [he, map_add, map_smul, map_smul]
  have hrel : ψ (1, 0) = 0 ∨ ψ (0, 1) = 0 ∨ ψ (1, 0) = ψ (0, 1) := by
    have hz : vker.1 • ψ (1, 0) + vker.2 • ψ (0, 1) = 0 := (hsp vker.1 vker.2).symm.trans hv_z
    rcases hz2 vker.1 with h1 | h1 <;> rcases hz2 vker.2 with h2 | h2
    · exact absurd (Prod.ext h1 h2) hv_ne
    · rw [h1, h2, zero_smul, one_smul, zero_add] at hz; exact Or.inr (Or.inl hz)
    · rw [h1, h2, one_smul, zero_smul, add_zero] at hz; exact Or.inl hz
    · rw [h1, h2, one_smul, one_smul] at hz; exact Or.inr (Or.inr (zmod2_eq_of_add_eq_zero hz))
  have hspan1 : ∃ g0 : M, ∀ y, y = 0 ∨ y = g0 := by
    rcases hrel with h1 | h2 | h12
    · refine ⟨ψ (0, 1), fun y => ?_⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := hsurj y; rw [hsp, h1, smul_zero, zero_add]
      rcases hz2 b with rfl | rfl; exact Or.inl (zero_smul _ _); exact Or.inr (one_smul _ _)
    · refine ⟨ψ (1, 0), fun y => ?_⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := hsurj y; rw [hsp, h2, smul_zero, add_zero]
      rcases hz2 a with rfl | rfl; exact Or.inl (zero_smul _ _); exact Or.inr (one_smul _ _)
    · refine ⟨ψ (1, 0), fun y => ?_⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := hsurj y; rw [hsp, ← h12, ← add_smul]
      rcases hz2 (a + b) with h | h <;> rw [h]
      · exact Or.inl (zero_smul _ _)
      · exact Or.inr (one_smul _ _)
  obtain ⟨g0, hg0⟩ := hspan1
  have hg0_ne : g0 ≠ 0 := fun h => by
    rcases hg0 m0 with h' | h'; exact h0_ne h'; exact h0_ne (h'.trans h)
  refine ⟨⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton (ZMod 2) M g0) ⟨fun a b hab => by
      rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
      · rfl
      · simp at hab; exact absurd hab.symm hg0_ne
      · simp at hab; exact absurd hab hg0_ne
      · rfl,
    fun y => by
      rcases hg0 y with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩⟩).symm⟩,
    le_antisymm (fun p hp => ?_)
      (Submodule.span_le.mpr (by simp [Set.singleton_subset_iff, hv_z]))⟩
  by_cases hp0 : p = 0
  · rw [hp0]; exact Submodule.zero_mem _
  by_cases hpv : p = vker
  · rw [hpv]; exact Submodule.subset_span rfl
  exfalso
  have hpz : ψ p = 0 := hp
  obtain ⟨q, hq⟩ := hsurj g0
  rcases zmod2_pair_cover hv_ne hp0 hpv q with h | h | h | h
  · rw [h, map_zero] at hq; exact hg0_ne hq.symm
  · rw [h, hv_z] at hq; exact hg0_ne hq.symm
  · rw [h, hpz] at hq; exact hg0_ne hq.symm
  · rw [h, map_add, hpz, hv_z, add_zero] at hq; exact hg0_ne hq.symm

lemma zmod2_one_ker_ss {M N : Type} [AddCommGroup M] [Module (ZMod 2) M]
    [AddCommGroup N] [Module (ZMod 2) N] (f : M →ₗ[ZMod 2] N) (e : M ≃ₗ[ZMod 2] ZMod 2)
    (hne : ∃ x, f x ≠ 0) : Subsingleton (LinearMap.ker f) :=
  ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext (by
    have h1ne : f (e.symm 1) ≠ 0 := fun h0 => by
      obtain ⟨x, hx⟩ := hne; apply hx
      rcases zmod2_dichotomy (e x) with h | h
      · rw [show x = 0 from e.injective (by rwa [map_zero]), map_zero]
      · rw [show x = e.symm 1 from e.injective (by rw [h, e.apply_symm_apply]), h0]
    have hz : ∀ y, f y = 0 → y = 0 := fun y hy => by
      rcases zmod2_dichotomy (e y) with h | h
      · exact e.injective (by rwa [map_zero])
      · exact absurd (by rwa [← show y = e.symm 1 from
          e.injective (by rw [h, e.apply_symm_apply])]) h1ne
    exact (hz a ha).trans (hz b hb).symm)⟩

lemma zmod2_pair_ker_one (α : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2))
    (hne : ∃ q, α q ≠ 0)
    (heq_nz : ∀ u v, α u ≠ 0 → α v ≠ 0 → α u = α v) :
    Nonempty (ZMod 2 ≃ₗ[ZMod 2] LinearMap.ker α) := by
  have h10_or : α (1, 0) ≠ 0 ∨ α (0, 1) ≠ 0 := by
    by_contra hall
    have h10 : α (1, 0) = 0 := Classical.not_not.mp fun h => hall (Or.inl h)
    have h01 : α (0, 1) = 0 := Classical.not_not.mp fun h => hall (Or.inr h)
    obtain ⟨q, hqne⟩ := hne; apply hqne
    have hq : q = q.1 • ((1, 0) : ZMod 2 × ZMod 2) + q.2 • ((0, 1) : ZMod 2 × ZMod 2) := by
      ext <;> simp
    rw [hq, map_add, map_smul, map_smul, h10, h01, smul_zero, smul_zero, add_zero]
  have hex : ∃ w : ZMod 2 × ZMod 2, w ≠ 0 ∧ α w = 0 ∧ ∀ p, α p = 0 → ∃ r : ZMod 2, r • w = p := by
    by_cases h10 : α (1, 0) = 0
    · have h01 : α (0, 1) ≠ 0 := h10_or.resolve_left (Classical.not_not.mpr h10)
      refine ⟨(1, 0), fun h => one_ne_zero (congr_arg Prod.fst h), h10, fun p hp => ⟨p.1, ?_⟩⟩
      have hdec : p = p.1 • ((1, 0) : ZMod 2 × ZMod 2) + p.2 • ((0, 1) : ZMod 2 × ZMod 2) := by
        ext <;> simp
      have h0 : p.2 • α (0, 1) = 0 := by
        have := congr_arg α hdec
        simp only [hp, map_add, map_smul, h10, smul_zero, zero_add] at this; exact this.symm
      have hp2 : p.2 = 0 := by
        rcases zmod2_dichotomy p.2 with h | h
        · exact h
        · rw [h, one_smul] at h0; exact absurd h0 h01
      exact Prod.ext (by simp) (by simp [hp2])
    · by_cases h01 : α (0, 1) = 0
      · refine ⟨(0, 1), fun h => one_ne_zero (congr_arg Prod.snd h), h01, fun p hp => ⟨p.2, ?_⟩⟩
        have hdec : p = p.1 • ((1, 0) : ZMod 2 × ZMod 2) + p.2 • ((0, 1) : ZMod 2 × ZMod 2) := by
          ext <;> simp
        have h0 : p.1 • α (1, 0) = 0 := by
          have := congr_arg α hdec
          simp only [hp, map_add, map_smul, h01, smul_zero, add_zero] at this; exact this.symm
        have hp1 : p.1 = 0 := by
          rcases zmod2_dichotomy p.1 with h | h
          · exact h
          · rw [h, one_smul] at h0; exact absurd h0 h10
        exact Prod.ext (by simp [hp1]) (by simp)
      · have heq := heq_nz (1, 0) (0, 1) h10 h01
        have h11 : α (1, 1) = 0 := by
          have : ((1, 1) : ZMod 2 × ZMod 2) = (1, 0) + (0, 1) := by ext <;> rfl
          rw [this, map_add, heq]; exact CharTwo.add_self_eq_zero _
        refine ⟨(1, 1), fun h => one_ne_zero (congr_arg Prod.fst h), h11, fun p hp => ⟨p.1, ?_⟩⟩
        have hdec : p = p.1 • ((1, 0) : ZMod 2 × ZMod 2) + p.2 • ((0, 1) : ZMod 2 × ZMod 2) := by
          ext <;> simp
        have h0 : (p.1 + p.2) • α (0, 1) = 0 := by
          have := congr_arg α hdec
          rw [hp, map_add, map_smul, map_smul, heq, ← add_smul] at this; exact this.symm
        have hpeq : p.1 = p.2 := CharTwo.add_eq_zero.mp (by
          rcases zmod2_dichotomy (p.1 + p.2) with h | h
          · exact h
          · rw [h, one_smul] at h0; exact absurd h0 h01)
        exact Prod.ext (by simp) (by simp [hpeq])
  obtain ⟨w, hw_ne, hw_z, hw_sp⟩ := hex
  refine ⟨LinearEquiv.ofBijective
    (LinearMap.toSpanSingleton (ZMod 2) (LinearMap.ker α) ⟨w, hw_z⟩)
    ⟨fun a b hab => by
      have h1 : a • w = b • w := congr_arg Subtype.val hab
      rcases zmod2_dichotomy a with rfl | rfl <;> rcases zmod2_dichotomy b with rfl | rfl
      · rfl
      · simp only [zero_smul, one_smul] at h1; exact absurd h1.symm hw_ne
      · simp only [one_smul, zero_smul] at h1; exact absurd h1 hw_ne
      · rfl,
     fun ⟨p, hp⟩ => by
      obtain ⟨r, hr⟩ := hw_sp p hp
      exact ⟨r, Subtype.ext hr⟩⟩⟩

lemma sph_succ_sh_step (m : ℕ)
    (hprev : m ≠ 0 → Nonempty (SH 0 (Sph m) ≃ₗ[ZMod 2] ZMod 2)) :
    Nonempty (SH 0 (Sph (m + 1)) ≃ₗ[ZMod 2] ZMod 2) ∧
    (if m = 0 then Nonempty (SH 1 (Sph (m + 1)) ≃ₗ[ZMod 2] ZMod 2)
     else Subsingleton (SH 1 (Sph (m + 1)))) := by
  let U₁ : Set (Sph (m + 1)) := {x | -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1))}
  let U₂ : Set (Sph (m + 1)) := {x | x.1 (Fin.last (m + 1)) < (1 / 2 : ℝ)}
  have hU₁ : IsOpen U₁ := isOpen_lt continuous_const
    ((continuous_apply _).comp continuous_subtype_val)
  have hU₂ : IsOpen U₂ := isOpen_lt
    ((continuous_apply _).comp continuous_subtype_val) continuous_const
  have hcov : U₁ ∪ U₂ = univ := eq_univ_iff_forall.mpr fun x =>
    if h : x.1 (Fin.last (m + 1)) < 1 / 2 then Or.inr h else Or.inl (by have h' := not_lt.mp h; change -(1 / 2 : ℝ) < x.1 (Fin.last (m + 1)); linarith)
  obtain ⟨e₁⟩ := sh_contr_zero_equiv (sph_cap_pos_contr m)
  obtain ⟨e₂⟩ := sh_contr_zero_equiv (sph_cap_neg_contr m)
  have : Module.Finite (ZMod 2) (SH 0 U₁) := Module.Finite.equiv e₁.symm
  have : Module.Finite (ZMod 2) (SH 0 U₂) := Module.Finite.equiv e₂.symm
  have hfinP : Module.Finite (ZMod 2) (SH 0 U₁ × SH 0 U₂) :=
    Module.Finite.equiv (e₁.prodCongr e₂).symm
  have hfr_prod : Module.finrank (ZMod 2) (SH 0 U₁ × SH 0 U₂) = 2 := by
    rw [(e₁.prodCongr e₂).finrank_eq, Module.finrank_prod, Module.finrank_self]
  let x₀ : (U₁ ∩ U₂ : Set (Sph (m + 1))) :=
    ⟨⟨Pi.single 0 1, by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ 0) h⟩,
     by
       have hne : Fin.last (m + 1) ≠ 0 := Fin.ne_of_val_ne (by simp)
       change -(1 / 2 : ℝ) < (Pi.single 0 (1 : ℝ) : Fin (m + 2) → ℝ) (Fin.last (m + 1)) ∧
         (Pi.single 0 (1 : ℝ) : Fin (m + 2) → ℝ) (Fin.last (m + 1)) < 1 / 2
       rw [Pi.single_eq_of_ne hne]; norm_num⟩
  have hinc_ne : mvInc 0 U₁ U₂ (shMk (Finsupp.single (ContinuousMap.const _ x₀) 1) rfl) ≠ 0 := by
    intro h0
    have h1 := (Prod.ext_iff.mp h0).1
    rw [show (mvInc 0 U₁ U₂ (shMk (Finsupp.single (ContinuousMap.const _ x₀) 1) rfl)).1 =
      shMk (smap 0 (subInclMap inter_subset_left)
        (Finsupp.single (ContinuousMap.const _ x₀) 1)) rfl from rfl, smap_single] at h1
    exact aug_sh_ne_zero (subInclMap inter_subset_left x₀) h1
  have hsurj : Function.Surjective (mvSum 0 U₁ U₂) := mvSum_zero_surjective hcov
  let ep : (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (SH 0 U₁ × SH 0 U₂) := (LinearEquiv.prodCongr e₁ e₂).symm
  let ψ : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] SH 0 (Sph (m + 1)) := (mvSum 0 U₁ U₂).comp ep.toLinearMap
  let vker : ZMod 2 × ZMod 2 :=
    ep.symm (mvInc 0 U₁ U₂ (shMk (Finsupp.single (ContinuousMap.const _ x₀) 1) rfl))
  have hv_ne : vker ≠ 0 := fun h => hinc_ne (ep.symm.injective (h.trans (map_zero _).symm))
  have hv_z : ψ vker = 0 := by
    change mvSum 0 U₁ U₂ (ep (ep.symm _)) = 0; rw [ep.apply_symm_apply]
    change mvInc 0 U₁ U₂ _ ∈ LinearMap.ker (mvSum 0 U₁ U₂)
    rw [mv_exact_sum 0 hU₁ hU₂ hcov]; exact ⟨_, rfl⟩
  obtain ⟨he0, hker_eq⟩ := zmod2_pair_surj_dim ψ (hsurj.comp ep.surjective) hv_ne hv_z
    (aug_sh_ne_zero x₀.1)
  have hfr_rinc : Module.finrank (ZMod 2) (LinearMap.range (mvInc 0 U₁ U₂)) = 1 := by
    have heK : LinearMap.ker ψ ≃ₗ[ZMod 2] LinearMap.range (mvInc 0 U₁ U₂) :=
      LinearEquiv.ofBijective
        ((ep.toLinearMap.comp (LinearMap.ker ψ).subtype).codRestrict _ fun ⟨p, hp⟩ => by
          have hmem : ep p ∈ LinearMap.ker (mvSum 0 U₁ U₂) := hp
          rwa [mv_exact_sum 0 hU₁ hU₂ hcov] at hmem)
        ⟨fun a b h => Subtype.ext (ep.injective (congr_arg Subtype.val h)),
         fun ⟨y, hy⟩ => ⟨⟨ep.symm y, by
           change mvSum 0 U₁ U₂ (ep (ep.symm y)) = 0; rw [ep.apply_symm_apply]
           have hmem : y ∈ LinearMap.range (mvInc 0 U₁ U₂) := hy
           rwa [← mv_exact_sum 0 hU₁ hU₂ hcov] at hmem⟩,
           Subtype.ext (ep.apply_symm_apply y)⟩⟩
    have he1K : ZMod 2 ≃ₗ[ZMod 2] LinearMap.ker ψ :=
      LinearEquiv.ofBijective
        ((LinearMap.toSpanSingleton (ZMod 2) (ZMod 2 × ZMod 2) vker).codRestrict (LinearMap.ker ψ) fun r => by
          change ψ (r • vker) = 0; rw [map_smul, hv_z, smul_zero])
        ⟨fun a b h => by
          have hab : a • vker = b • vker := congr_arg Subtype.val h
          rcases zmod2_dichotomy a with rfl | rfl <;> rcases zmod2_dichotomy b with rfl | rfl
          · rfl
          · simp only [zero_smul, one_smul] at hab; exact absurd hab.symm hv_ne
          · simp only [one_smul, zero_smul] at hab; exact absurd hab hv_ne
          · rfl,
         fun ⟨p, hp⟩ => by
          rw [hker_eq, Submodule.mem_span_singleton] at hp
          obtain ⟨r, rfl⟩ := hp; exact ⟨r, rfl⟩⟩
    rw [← heK.finrank_eq, ← he1K.finrank_eq, Module.finrank_self]
  have he_conn : SH 1 (Sph (m + 1)) ≃ₗ[ZMod 2] LinearMap.ker (mvInc 0 U₁ U₂) :=
    LinearEquiv.ofBijective
      ((mvConn 0 hU₁ hU₂ hcov).codRestrict (LinearMap.ker (mvInc 0 U₁ U₂)) fun z => by
        have hz : mvConn 0 hU₁ hU₂ hcov z ∈ LinearMap.range (mvConn 0 hU₁ hU₂ hcov) := ⟨z, rfl⟩
        rw [← mv_exact_inter 0 hU₁ hU₂ hcov] at hz; exact hz)
      ⟨fun a b hab => by
        have h0 : a - b ∈ LinearMap.ker (mvConn 0 hU₁ hU₂ hcov) := by
          change mvConn 0 hU₁ hU₂ hcov (a - b) = 0
          rw [map_sub, show mvConn 0 hU₁ hU₂ hcov a = mvConn 0 hU₁ hU₂ hcov b from
            congr_arg Subtype.val hab, sub_self]
        rw [mv_exact_X 0 hU₁ hU₂ hcov] at h0
        obtain ⟨p, hp⟩ := h0
        have hp0 : p = 0 := Prod.ext
          (@Subsingleton.elim _ (sh_contr_succ 0 (sph_cap_pos_contr m)) _ _)
          (@Subsingleton.elim _ (sh_contr_succ 0 (sph_cap_neg_contr m)) _ _)
        rw [hp0, map_zero] at hp
        exact sub_eq_zero.mp hp.symm,
       fun ⟨y, hy⟩ => by
        have hmem : y ∈ LinearMap.ker (mvInc 0 U₁ U₂) := hy
        rw [mv_exact_inter 0 hU₁ hU₂ hcov] at hmem
        obtain ⟨z, hz⟩ := hmem; exact ⟨z, Subtype.ext hz⟩⟩
  refine ⟨he0, ?_⟩
  cases m with
  | zero =>
      simp only [↓reduceIte]
      obtain ⟨eb0⟩ := sph_zero_sh_zero
      let eb := (sphBandEquiv 0 0).trans eb0
      let α : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) :=
        (e₁.prodCongr e₂).toLinearMap.comp ((mvInc 0 U₁ U₂).comp eb.symm.toLinearMap)
      have hα_ker : ∀ p, α p = 0 ↔ mvInc 0 U₁ U₂ (eb.symm p) = 0 := fun p =>
        ⟨fun h => (e₁.prodCongr e₂).injective (by simpa [α] using h),
         fun h => by simp [α, h]⟩
      obtain ⟨eα⟩ := zmod2_pair_ker_one α
        ⟨eb (shMk (Finsupp.single (ContinuousMap.const _ x₀) 1) rfl), fun h0 =>
          hinc_ne (by simpa using (hα_ker _).mp h0)⟩
        (fun u v hu hv => by
          have hmem : ∀ p, α p ∈ LinearMap.ker ψ := fun p => by
            change mvSum 0 U₁ U₂ ((e₁.prodCongr e₂).symm (α p)) = 0
            have hr : (e₁.prodCongr e₂).symm (α p) ∈ LinearMap.range (mvInc 0 U₁ U₂) :=
              ⟨eb.symm p, by simp [α]⟩
            rw [← mv_exact_sum 0 hU₁ hU₂ hcov] at hr; exact hr
          obtain ⟨ru, hru⟩ := Submodule.mem_span_singleton.mp (hker_eq ▸ hmem u)
          obtain ⟨rv, hrv⟩ := Submodule.mem_span_singleton.mp (hker_eq ▸ hmem v)
          have hru1 : ru = 1 := by
            rcases zmod2_dichotomy ru with rfl | rfl
            · simp only [zero_smul] at hru; exact absurd hru.symm hu
            · rfl
          have hrv1 : rv = 1 := by
            rcases zmod2_dichotomy rv with rfl | rfl
            · simp only [zero_smul] at hrv; exact absurd hrv.symm hv
            · rfl
          rw [← hru, ← hrv, hru1, hrv1])
      have hek : LinearMap.ker α ≃ₗ[ZMod 2] LinearMap.ker (mvInc 0 U₁ U₂) :=
        LinearEquiv.ofBijective
          ((eb.symm.toLinearMap.comp (LinearMap.ker α).subtype).codRestrict _
            fun ⟨p, hp⟩ => (hα_ker p).mp hp)
          ⟨fun a b hab => Subtype.ext (eb.symm.injective (congr_arg Subtype.val hab)),
           fun ⟨y, hy⟩ => ⟨⟨eb y, (hα_ker (eb y)).mpr (by simpa using hy)⟩,
             Subtype.ext (eb.symm_apply_apply y)⟩⟩
      exact ⟨he_conn.trans (eα.trans hek).symm⟩
  | succ m' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      obtain ⟨eb0⟩ := hprev (Nat.succ_ne_zero m')
      let eb := (sphBandEquiv 0 (m' + 1)).trans eb0
      have hsub_k : Subsingleton (LinearMap.ker (mvInc 0 U₁ U₂)) :=
        zmod2_one_ker_ss (mvInc 0 U₁ U₂) eb ⟨_, hinc_ne⟩
      exact he_conn.toEquiv.subsingleton_congr.mpr hsub_k

lemma sph_succ_sh_zero_and_one (m : ℕ) :
    Nonempty (SH 0 (Sph (m + 1)) ≃ₗ[ZMod 2] ZMod 2) ∧
    (if m = 0 then Nonempty (SH 1 (Sph (m + 1)) ≃ₗ[ZMod 2] ZMod 2)
     else Subsingleton (SH 1 (Sph (m + 1)))) := by
  induction m with
  | zero => exact sph_succ_sh_step 0 (fun h => absurd rfl h)
  | succ m' ih => exact sph_succ_sh_step (m' + 1) (fun _ => ih.1)

lemma sph_sh_pos (q m : ℕ) :
    if q + 1 = m then Nonempty (SH (q + 1) (Sph m) ≃ₗ[ZMod 2] ZMod 2)
    else Subsingleton (SH (q + 1) (Sph m)) := by
  induction q generalizing m with
  | zero =>
      cases m with
      | zero => simp [sph_zero_sh_succ 0]
      | succ m' =>
          have h := (sph_succ_sh_zero_and_one m').2
          by_cases hm' : m' = 0
          · subst hm'; simpa using h
          · have hne : 1 ≠ m' + 1 := by omega
            simpa [hm', hne] using h
  | succ q' ih =>
      cases m with
      | zero => simp [sph_zero_sh_succ (q' + 1)]
      | succ m' =>
          obtain ⟨es⟩ := sph_sh_succ_susp q' m'
          have hprev := ih m'
          by_cases heq : q' + 1 = m'
          · have heq' : q' + 2 = m' + 1 := by omega
            simp only [heq] at hprev; simp only [heq', ↓reduceIte]
            obtain ⟨e0⟩ := hprev; exact ⟨es.trans e0⟩
          · have hne' : q' + 2 ≠ m' + 1 := by omega
            simp only [heq, ↓reduceIte] at hprev; simp only [hne', ↓reduceIte]
            exact es.toEquiv.subsingleton_congr.mpr hprev

lemma euclid_rh13_finrank_le_one (d : ℕ) (y₀ : EuclideanSpace ℝ (Fin d)) :
    Module.finrank (ZMod 2)
      (RH 13 (EuclideanSpace ℝ (Fin d)) {y : EuclideanSpace ℝ (Fin d) | y ≠ y₀}) ≤ 1 := by
  have hcontr : IsContr (EuclideanSpace ℝ (Fin d)) :=
    ⟨y₀, ⟨fun p => (1 - p.1) • p.2 + p.1 • y₀,
      ((continuous_const.sub continuous_fst).smul continuous_snd).add
        (continuous_fst.smul continuous_const)⟩,
     fun y => by simp, fun y => by simp⟩
  let e1 := rhContrEquiv 12 hcontr {y : EuclideanSpace ℝ (Fin d) | y ≠ y₀}
  cases d with
  | zero =>
      have hemp : IsEmpty {y : EuclideanSpace ℝ (Fin 0) | y ≠ y₀} :=
        ⟨fun y => y.2 (Subsingleton.elim y.1 y₀)⟩
      have hsub : Subsingleton (SH 13 {y : EuclideanSpace ℝ (Fin 0) | y ≠ y₀}) := by
        have hem : IsEmpty C(StdSimp 13, {y : EuclideanSpace ℝ (Fin 0) | y ≠ y₀}) :=
          ⟨fun σ => hemp.false (σ (stdVertex 13 0))⟩
        have : Subsingleton (SC 13 {y : EuclideanSpace ℝ (Fin 0) | y ≠ y₀}) := inferInstance
        infer_instance
      have hss : Subsingleton (RH 13 (EuclideanSpace ℝ (Fin 0)) {y | y ≠ y₀}) :=
        e1.toEquiv.subsingleton_congr.mpr hsub
      rw [finrank_zero_of_ss hss]; exact zero_le_one
  | succ m =>
      let A : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | y ≠ y₀}
      have hsum_pos : ∀ y : A, 0 < ∑ i : Fin (m + 1), ((y.1 - y₀).ofLp i) ^ 2 := fun y => by
        by_contra hle
        have h0 : ∀ i, (y.1 - y₀).ofLp i = 0 := fun i => by
          have hsq : ((y.1 - y₀).ofLp i) ^ 2 ≤ 0 :=
            (Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans
              (not_lt.mp hle)
          exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
        apply y.2
        have hsub : y.1 - y₀ = 0 := PiLp.ext h0
        exact sub_eq_zero.mp hsub
      let f : C(A, Sph m) :=
        ⟨fun y => ⟨fun i => (y.1 - y₀).ofLp i /
            Real.sqrt (∑ j, ((y.1 - y₀).ofLp j) ^ 2),
          norm_sq_pos_normalize (hsum_pos y)⟩,
         Continuous.subtype_mk (continuous_pi fun i => by
           have hc : ∀ k, Continuous (fun y : A => (y.1 - y₀).ofLp k) := fun k =>
             (PiLp.continuous_apply 2 _ k).comp (continuous_subtype_val.sub continuous_const)
           exact (hc i).div (Real.continuous_sqrt.comp
             (continuous_finsetSum _ fun j _ => (hc j).pow 2))
             (fun y => (Real.sqrt_pos.mpr (hsum_pos y)).ne')) _⟩
      let g : C(Sph m, A) :=
        ⟨fun u => ⟨y₀ + WithLp.toLp 2 u.1, fun heq => by
          have h0 : WithLp.toLp 2 u.1 = 0 := by have := congr_arg (· - y₀) heq; simpa using this
          have hu0 : u.1 = 0 := funext fun i => congr_fun (congr_arg WithLp.ofLp h0) i
          have := u.2; simp [hu0] at this⟩,
         Continuous.subtype_mk (continuous_const.add
           ((PiLp.continuous_toLp 2 _).comp continuous_subtype_val)) _⟩
      have hposH : ∀ p : ℝ × A,
          let r := Real.sqrt (∑ j, ((p.2.1 - y₀).ofLp j) ^ 2)
          0 < (1 - clamp01 p.1) * (1 / r) + clamp01 p.1 := fun p => by
        have hr : 0 < Real.sqrt (∑ j, ((p.2.1 - y₀).ofLp j) ^ 2) :=
          Real.sqrt_pos.mpr (hsum_pos p.2)
        have hs0 := clamp01_nonneg p.1; have hs1 := clamp01_le_one p.1
        by_cases h : clamp01 p.1 = 0
        · simp only [h, sub_zero, one_mul, add_zero]; positivity
        · have : 0 < clamp01 p.1 := lt_of_le_of_ne hs0 (Ne.symm h)
          have : 0 ≤ (1 - clamp01 p.1) * (1 / Real.sqrt (∑ j, ((p.2.1 - y₀).ofLp j) ^ 2)) :=
            mul_nonneg (sub_nonneg.mpr hs1) (by positivity)
          linarith
      let H₁ : C(ℝ × A, A) :=
        ⟨fun p => ⟨y₀ + ((1 - clamp01 p.1) *
              (1 / Real.sqrt (∑ j, ((p.2.1 - y₀).ofLp j) ^ 2)) + clamp01 p.1) • (p.2.1 - y₀),
          fun heq => by
            have h0 : ((1 - clamp01 p.1) *
                (1 / Real.sqrt (∑ j, ((p.2.1 - y₀).ofLp j) ^ 2)) + clamp01 p.1) • (p.2.1 - y₀) = 0 := by
              have hsub := congr_arg (fun v => v - y₀) heq; simpa using hsub
            rcases smul_eq_zero.mp h0 with hc | hv
            · exact (hposH p).ne' hc
            · exact p.2.2 (sub_eq_zero.mp hv)⟩,
         by
           have hsc : Continuous (fun p : ℝ × A =>
               (1 - clamp01 p.1) * (1 / Real.sqrt (∑ j : Fin (m + 1), ((p.2.1 - y₀).ofLp j) ^ 2)) +
                 clamp01 p.1) :=
             ((continuous_const.sub (clamp01.continuous.comp continuous_fst)).mul
               (continuous_const.div (Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ =>
                 ((((PiLp.continuous_apply 2 (fun _ : Fin (m + 1) => ℝ) j).comp
                   (continuous_subtype_val.comp continuous_snd)).sub continuous_const).pow 2)))
                 (fun p => (Real.sqrt_pos.mpr (hsum_pos p.2)).ne'))).add
               (clamp01.continuous.comp continuous_fst)
           have hvec : Continuous (fun p : ℝ × A => p.2.1 - y₀) :=
             (continuous_subtype_val.comp continuous_snd).sub continuous_const
           exact Continuous.subtype_mk (continuous_const.add (hsc.smul hvec)) _⟩
      let e2 : SH 13 A ≃ₗ[ZMod 2] SH 13 (Sph m) :=
        shEquivOfHE 13 f g H₁
          (fun y => Subtype.ext (by
            apply PiLp.ext; intro i
            simp [H₁, clamp01_zero, f, g, div_eq_mul_inv, mul_comm]))
          (fun y => Subtype.ext (by simp [H₁, clamp01_one]))
          ContinuousMap.snd
          (fun u => Subtype.ext (funext fun i => by simp [f, g, u.2]))
          (fun _ => rfl)
      have hsp := sph_sh_pos 12 m
      by_cases hm : 13 = m
      · rw [if_pos hm] at hsp
        obtain ⟨e3⟩ := hsp
        rw [((e1.trans e2).trans e3).finrank_eq, Module.finrank_self]
      · rw [if_neg hm] at hsp
        have hss : Subsingleton (RH 13 (EuclideanSpace ℝ (Fin (m + 1))) A) :=
          (e1.trans e2).toEquiv.subsingleton_congr.mpr hsp
        rw [finrank_zero_of_ss hss]; exact zero_le_one

/-- The local singular model `ℝ¹² × ({(x, y) ∈ ℝ² × ℝ² | x = 0 ∨ y = 0})`. -/
abbrev CrossAmb : Type :=
  (Fin 12 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)

abbrev CrossSpace : Type :=
  {z : CrossAmb // z.2.1 = 0 ∨ z.2.2 = 0}

noncomputable def crossNormSq (z : CrossAmb) : ℝ :=
  (∑ i : Fin 12, (z.1 i) ^ 2) + (∑ i : Fin 2, (z.2.1 i) ^ 2) + (∑ i : Fin 2, (z.2.2 i) ^ 2)

lemma continuous_crossNormSq : Continuous crossNormSq :=
  ((continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).pow 2).add
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).pow 2)).add
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).pow 2)

lemma crossNormSq_smul (c : ℝ) (z : CrossAmb) :
    crossNormSq (c • z) = c ^ 2 * crossNormSq z := by
  simp only [crossNormSq, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum, mul_add]

lemma crossNormSq_pos_of_ne_zero {z : CrossAmb} (hz : z ≠ 0) : 0 < crossNormSq z := by
  have hnn : 0 ≤ crossNormSq z := add_nonneg
    (add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine lt_of_le_of_ne hnn fun h0 => hz ?_
  have h0' := h0.symm
  have hs1 : ∀ i, z.1 i = 0 := fun i => sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (by
      dsimp [crossNormSq] at h0'
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (z.2.1 j),
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (z.2.2 j)])) (sq_nonneg _))
  have hs2 : ∀ i, z.2.1 i = 0 := fun i => sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (by
      dsimp [crossNormSq] at h0'
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (z.1 j),
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (z.2.2 j)])) (sq_nonneg _))
  have hs3 : ∀ i, z.2.2 i = 0 := fun i => sq_eq_zero_iff.mp (le_antisymm
    ((Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans (by
      dsimp [crossNormSq] at h0'
      linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (z.1 j),
        Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => sq_nonneg (z.2.1 j)])) (sq_nonneg _))
  exact Prod.ext (funext hs1) (Prod.ext (funext hs2) (funext hs3))

abbrev CrossSph : Type :=
  {z : CrossSpace // crossNormSq z.1 = 1}

lemma crossSph_sh13_finrank : Module.finrank (ZMod 2) (SH 13 CrossSph) = 2 := by
  let V₁ : Set CrossSph := {z | ∑ i : Fin 2, (z.1.1.2.2 i) ^ 2 < 1 / 2}
  let V₂ : Set CrossSph := {z | ∑ i : Fin 2, (z.1.1.2.1 i) ^ 2 < 1 / 2}
  have hV₁ : IsOpen V₁ := isOpen_lt (continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)))).pow 2)) continuous_const
  have hV₂ : IsOpen V₂ := isOpen_lt (continuous_finsetSum _ fun i _ =>
    (((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp
      (continuous_subtype_val.comp continuous_subtype_val)))).pow 2)) continuous_const
  have hcov : V₁ ∪ V₂ = univ := eq_univ_iff_forall.mpr fun z => by
    rcases z.1.2 with hx | hy
    · exact Or.inr (by change ∑ i : Fin 2, (z.1.1.2.1 i) ^ 2 < 1 / 2; simp [hx])
    · exact Or.inl (by change ∑ i : Fin 2, (z.1.1.2.2 i) ^ 2 < 1 / 2; simp [hy])
  -- V₁ ≃ Sph 13
  have heV₁ : Nonempty (SH 13 V₁ ≃ₗ[ZMod 2] SH 13 (Sph 13)) := by
    let split14 : (Fin 14 → ℝ) → (Fin 12 → ℝ) × (Fin 2 → ℝ) := fun u =>
      (fun i => u ⟨i.1, by omega⟩, fun j => u ⟨12 + j.1, by omega⟩)
    let join14 : (Fin 12 → ℝ) → (Fin 2 → ℝ) → (Fin 14 → ℝ) := fun w x k =>
      if hk : k.1 < 12 then w ⟨k.1, hk⟩ else x ⟨k.1 - 12, by omega⟩
    have hsum14 : ∀ (w : Fin 12 → ℝ) (x : Fin 2 → ℝ),
        (∑ k : Fin 14, (join14 w x k) ^ 2) = (∑ i, (w i) ^ 2) + (∑ j, (x j) ^ 2) := fun w x => by
      rw [← Equiv.sum_comp (@finSumFinEquiv 12 2), Fintype.sum_sum_type]
      have h1 : (∑ i : Fin 12, (join14 w x ((@finSumFinEquiv 12 2) (Sum.inl i))) ^ 2) = ∑ i, (w i) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by
          have hlt : ((@finSumFinEquiv 12 2) (Sum.inl i)).1 < 12 := by
            rw [finSumFinEquiv_apply_left]; exact i.2
          dsimp only [Function.comp_apply, join14]; rw [dif_pos hlt]
          have heq : (⟨((@finSumFinEquiv 12 2) (Sum.inl i)).1, hlt⟩ : Fin 12) = i :=
            Fin.ext (by dsimp; exact congr_arg Fin.val (finSumFinEquiv_apply_left i))
          rw [heq]
      have h2 : (∑ j : Fin 2, (join14 w x ((@finSumFinEquiv 12 2) (Sum.inr j))) ^ 2) = ∑ j, (x j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => by
          have hv : ((@finSumFinEquiv 12 2) (Sum.inr j)).1 = 12 + j.1 := by
            rw [finSumFinEquiv_apply_right]; rfl
          have hnl : ¬ ((@finSumFinEquiv 12 2) (Sum.inr j)).1 < 12 := by omega
          dsimp only [Function.comp_apply, join14]; rw [dif_neg hnl]
          congr 2; exact Fin.ext (by dsimp; omega)
      exact congr_arg₂ (· + ·) h1 h2
    have hpos1 : ∀ z : V₁, 0 < ∑ k : Fin 14, (join14 z.1.1.1.1 z.1.1.1.2.1 k) ^ 2 := fun z => by
      rw [hsum14]; have hz := z.1.2; dsimp [crossNormSq] at hz
      have hv : ∑ i, (z.1.1.1.2.2 i) ^ 2 < 1 / 2 := z.2; linarith
    let f : C(V₁, Sph 13) :=
      ⟨fun z => ⟨fun k => join14 z.1.1.1.1 z.1.1.1.2.1 k /
          Real.sqrt (∑ r, (join14 z.1.1.1.1 z.1.1.1.2.1 r) ^ 2),
        norm_sq_pos_normalize (hpos1 z)⟩,
       Continuous.subtype_mk (continuous_pi fun k => by
         have hjc : ∀ r : Fin 14, Continuous (fun z : V₁ => join14 z.1.1.1.1 z.1.1.1.2.1 r) := fun r => by
           dsimp [join14]; split_ifs
           · exact (continuous_apply _).comp (continuous_fst.comp
               (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)))
           · exact (continuous_apply _).comp (continuous_fst.comp (continuous_snd.comp
               (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))))
         exact (hjc k).div (Real.continuous_sqrt.comp (continuous_finsetSum _ fun r _ => (hjc r).pow 2))
           (fun z => (Real.sqrt_pos.mpr (hpos1 z)).ne')) _⟩
    let g : C(Sph 13, V₁) :=
      ⟨fun u => ⟨⟨⟨((split14 u.1).1, (split14 u.1).2, 0), Or.inr rfl⟩,
        by
          dsimp [crossNormSq]
          have hz0 : ∑ j : Fin 2, (0 : ℝ) ^ 2 = 0 := by norm_num
          have hjs : join14 (split14 u.1).1 (split14 u.1).2 = u.1 := funext fun r => by
            dsimp [join14, split14]; split_ifs with hr
            · rfl
            · exact congr_arg u.1 (Fin.ext (by dsimp; omega))
          change (∑ i, ((split14 u.1).1 i) ^ 2) + (∑ j, ((split14 u.1).2 j) ^ 2) +
            ∑ j : Fin 2, (0 : ℝ) ^ 2 = 1
          rw [hz0, add_zero, ← hsum14, hjs]; exact u.2⟩,
        by change ∑ i : Fin 2, (0 : ℝ) ^ 2 < 1 / 2; norm_num⟩,
       Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
         (show Continuous (fun u : Sph 13 => ((split14 u.1).1, (split14 u.1).2, (0 : Fin 2 → ℝ))) from
           Continuous.prodMk
             (continuous_pi fun i : Fin 12 =>
               (continuous_apply (⟨i.1, by omega⟩ : Fin 14)).comp continuous_subtype_val)
             (Continuous.prodMk
               (continuous_pi fun j : Fin 2 =>
                 (continuous_apply (⟨12 + j.1, by omega⟩ : Fin 14)).comp continuous_subtype_val)
               continuous_const))
         (fun _ => Or.inr rfl))
         (fun u => by
           have hz0 : ∑ j : Fin 2, (0 : ℝ) ^ 2 = 0 := by norm_num
           have hjs : join14 (split14 u.1).1 (split14 u.1).2 = u.1 := funext fun r => by
             dsimp [join14, split14]; split_ifs with hr
             · rfl
             · exact congr_arg u.1 (Fin.ext (by dsimp; omega))
           change (∑ i, ((split14 u.1).1 i) ^ 2) + (∑ j, ((split14 u.1).2 j) ^ 2) +
             ∑ j : Fin 2, (0 : ℝ) ^ 2 = 1
           rw [hz0, add_zero, ← hsum14, hjs]; exact u.2))
         (fun _ => by change ∑ i : Fin 2, (0 : ℝ) ^ 2 < 1 / 2; norm_num)⟩
    let raw : ℝ × V₁ → CrossAmb := fun p =>
      (p.2.1.1.1.1, p.2.1.1.1.2.1, clamp01 p.1 • p.2.1.1.1.2.2)
    have hrpos : ∀ p, 0 < crossNormSq (raw p) := fun p => by
      dsimp [crossNormSq, raw]
      have h1 := hpos1 p.2; rw [hsum14] at h1
      have h2 : 0 ≤ ∑ i : Fin 2, (clamp01 p.1 * p.2.1.1.1.2.2 i) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hrcross : ∀ p, (raw p).2.1 = 0 ∨ (raw p).2.2 = 0 := fun p =>
      p.2.1.1.2.imp id fun hy => by simp [raw, hy]
    have hrmem : ∀ p,
        ∑ i : Fin 2, (((1 / Real.sqrt (crossNormSq (raw p))) • raw p).2.2 i) ^ 2 < 1 / 2 :=
      fun p => by
        simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul, raw, one_div, mul_pow,
          inv_pow, Real.sq_sqrt (hrpos p).le, ← Finset.mul_sum]
        rw [inv_mul_lt_iff₀ (hrpos p)]
        dsimp only [crossNormSq, raw, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        have hs0 := clamp01_nonneg p.1; have hs1 := clamp01_le_one p.1
        have hcsq : (clamp01 p.1) ^ 2 ≤ 1 := by nlinarith
        have hys : (∑ i : Fin 2, (clamp01 p.1 * p.2.1.1.1.2.2 i) ^ 2) =
            (clamp01 p.1) ^ 2 * ∑ i : Fin 2, (p.2.1.1.1.2.2 i) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
        rw [hys]
        have hnn : 0 ≤ ∑ i : Fin 2, (p.2.1.1.1.2.2 i) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hlt : ∑ i : Fin 2, (p.2.1.1.1.2.2 i) ^ 2 < 1 / 2 := p.2.2
        have htot : (∑ i, (p.2.1.1.1.1 i) ^ 2) + (∑ i, (p.2.1.1.1.2.1 i) ^ 2) +
            (∑ i, (p.2.1.1.1.2.2 i) ^ 2) = 1 := p.2.1.2
        have hprod : (clamp01 p.1) ^ 2 * ∑ i, (p.2.1.1.1.2.2 i) ^ 2 ≤
            1 * ∑ i, (p.2.1.1.1.2.2 i) ^ 2 := mul_le_mul_of_nonneg_right hcsq hnn
        linarith
    have hraw_cont : Continuous raw :=
      let cz := continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))
      Continuous.prodMk (continuous_fst.comp cz)
        (Continuous.prodMk (continuous_fst.comp (continuous_snd.comp cz))
          ((clamp01.continuous.comp continuous_fst).smul
            (continuous_snd.comp (continuous_snd.comp cz))))
    let H₁ : C(ℝ × V₁, V₁) :=
      ⟨fun p => ⟨⟨⟨(1 / Real.sqrt (crossNormSq (raw p))) • raw p, by
          rcases hrcross p with h | h
          · exact Or.inl (by simp [h])
          · exact Or.inr (by simp [h])⟩,
        by rw [crossNormSq_smul, div_pow, one_pow, Real.sq_sqrt (hrpos p).le,
             one_div_mul_cancel (hrpos p).ne']⟩, hrmem p⟩,
       Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
         ((continuous_const.div (Real.continuous_sqrt.comp (continuous_crossNormSq.comp hraw_cont))
           (fun p => (Real.sqrt_pos.mpr (hrpos p)).ne')).smul hraw_cont)
         (fun p => (hrcross p).imp (fun h => by simp [h]) (fun h => by simp [h])))
         (fun p => by
           change crossNormSq ((1 / Real.sqrt (crossNormSq (raw p))) • raw p) = 1
           rw [crossNormSq_smul, div_pow, one_pow, Real.sq_sqrt (hrpos p).le,
             one_div_mul_cancel (hrpos p).ne'])) hrmem⟩
    exact ⟨shEquivOfHE 13 f g H₁
      (fun z => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        have hcn : crossNormSq (raw (0, z)) =
            ∑ r, (join14 z.1.1.1.1 z.1.1.1.2.1 r) ^ 2 := by
          rw [hsum14]
          change (∑ i, (z.1.1.1.1 i) ^ 2) + (∑ i, (z.1.1.1.2.1 i) ^ 2) +
            (∑ i : Fin 2, (clamp01 0 * z.1.1.1.2.2 i) ^ 2) = _
          rw [clamp01_zero]; norm_num
        refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_) (funext fun j => ?_))
        · change (1 / Real.sqrt (crossNormSq (raw (0, z)))) * z.1.1.1.1 i =
            join14 z.1.1.1.1 z.1.1.1.2.1 ⟨i.1, by omega⟩ /
              Real.sqrt (∑ r, (join14 z.1.1.1.1 z.1.1.1.2.1 r) ^ 2)
          rw [hcn, one_div, inv_mul_eq_div]; dsimp [join14]; rw [dif_pos i.2]
        · have hnl : ¬ 12 + j.1 < 12 := by omega
          change (1 / Real.sqrt (crossNormSq (raw (0, z)))) * z.1.1.1.2.1 j =
            join14 z.1.1.1.1 z.1.1.1.2.1 ⟨12 + j.1, by omega⟩ /
              Real.sqrt (∑ r, (join14 z.1.1.1.1 z.1.1.1.2.1 r) ^ 2)
          rw [hcn, one_div, inv_mul_eq_div]; dsimp [join14]; rw [dif_neg hnl]
          have hj : (⟨12 + j.1 - 12, by omega⟩ : Fin 2) = j := Fin.ext (by dsimp; omega)
          rw [hj]
        · simp [H₁, raw, clamp01_zero, g])
      (fun z => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        have hraw1 : raw (1, z) = z.1.1.1 :=
          Prod.ext rfl (Prod.ext rfl (by simp [raw, clamp01_one]))
        change (1 / Real.sqrt (crossNormSq (raw (1, z)))) • raw (1, z) = z.1.1.1
        rw [hraw1, z.1.2, Real.sqrt_one, div_one, one_smul])
      ContinuousMap.snd
      (fun u => Subtype.ext (funext fun k => by
        have hjs : join14 (split14 u.1).1 (split14 u.1).2 = u.1 := funext fun r => by
          dsimp [join14, split14]; split_ifs with hr
          · rfl
          · exact congr_arg u.1 (Fin.ext (by dsimp; omega))
        change u.1 k = join14 (split14 u.1).1 (split14 u.1).2 k /
          Real.sqrt (∑ r, (join14 (split14 u.1).1 (split14 u.1).2 r) ^ 2)
        rw [hjs, u.2, Real.sqrt_one, div_one]))
      (fun _ => rfl)⟩
  -- V₂ ≃ V₁ via swapping x and y
  have heV₂ : Nonempty (SH 13 V₂ ≃ₗ[ZMod 2] SH 13 V₁) := by
    let sw : C(CrossSph, CrossSph) :=
      ⟨fun z => ⟨⟨(z.1.1.1, z.1.1.2.2, z.1.1.2.1), z.1.2.symm⟩,
        by have := z.2; dsimp [crossNormSq] at this ⊢; linarith⟩,
       Continuous.subtype_mk (Continuous.subtype_mk
         (let c := continuous_subtype_val.comp continuous_subtype_val
          Continuous.prodMk (continuous_fst.comp c)
            (Continuous.prodMk (continuous_snd.comp (continuous_snd.comp c))
              (continuous_fst.comp (continuous_snd.comp c))))
         (fun z => z.1.2.symm))
         (fun z => by
           have hz : (∑ i, (z.1.1.1 i) ^ 2) + (∑ i, (z.1.1.2.1 i) ^ 2) +
               (∑ i, (z.1.1.2.2 i) ^ 2) = 1 := z.2
           change (∑ i, (z.1.1.1 i) ^ 2) + (∑ i, (z.1.1.2.2 i) ^ 2) +
             (∑ i, (z.1.1.2.1 i) ^ 2) = 1
           linarith)⟩
    let f21 : C(V₂, V₁) := ⟨fun z => ⟨sw z.1, z.2⟩,
      Continuous.subtype_mk (sw.continuous.comp continuous_subtype_val) (fun z => z.2)⟩
    let f12 : C(V₁, V₂) := ⟨fun z => ⟨sw z.1, z.2⟩,
      Continuous.subtype_mk (sw.continuous.comp continuous_subtype_val) (fun z => z.2)⟩
    exact ⟨shEquivOfHE 13 f21 f12 ContinuousMap.snd (fun _ => rfl) (fun _ => rfl)
      ContinuousMap.snd (fun _ => rfl) (fun _ => rfl)⟩
  -- V₁ ∩ V₂ ≃ Sph 11
  have heV₁₂ : ∀ q, Nonempty (SH q (V₁ ∩ V₂ : Set CrossSph) ≃ₗ[ZMod 2] SH q (Sph 11)) := fun q => by
    have hwpos : ∀ z : (V₁ ∩ V₂ : Set CrossSph), 0 < ∑ i : Fin 12, (z.1.1.1.1 i) ^ 2 := fun z => by
      have htot := z.1.2; dsimp [crossNormSq] at htot
      rcases z.1.1.2 with hx | hy
      · have h1 : ∑ i : Fin 2, (z.1.1.1.2.2 i) ^ 2 < 1 / 2 := z.2.1
        have h0 : ∑ i : Fin 2, (z.1.1.1.2.1 i) ^ 2 = 0 := by
          simp [hx]
        linarith
      · have h2 : ∑ i : Fin 2, (z.1.1.1.2.1 i) ^ 2 < 1 / 2 := z.2.2
        have h0 : ∑ i : Fin 2, (z.1.1.1.2.2 i) ^ 2 = 0 := by
          simp [hy]
        linarith
    let f : C((V₁ ∩ V₂ : Set CrossSph), Sph 11) :=
      ⟨fun z => ⟨fun i => z.1.1.1.1 i / Real.sqrt (∑ j, (z.1.1.1.1 j) ^ 2),
        norm_sq_pos_normalize (hwpos z)⟩,
       Continuous.subtype_mk (continuous_pi fun i => by
         have hc : ∀ j, Continuous (fun z : (V₁ ∩ V₂ : Set CrossSph) => z.1.1.1.1 j) := fun j =>
           (continuous_apply j).comp (continuous_fst.comp (continuous_subtype_val.comp
             (continuous_subtype_val.comp continuous_subtype_val)))
         exact (hc i).div (Real.continuous_sqrt.comp (continuous_finsetSum _ fun j _ => (hc j).pow 2))
           (fun z => (Real.sqrt_pos.mpr (hwpos z)).ne')) _⟩
    let g : C(Sph 11, (V₁ ∩ V₂ : Set CrossSph)) :=
      ⟨fun w => ⟨⟨⟨(w.1, 0, 0), Or.inl rfl⟩, by
          dsimp [crossNormSq]
          have hz : ∑ i : Fin 2, (0 : ℝ) ^ 2 = 0 := by norm_num
          change (∑ i, (w.1 i) ^ 2) + (∑ i : Fin 2, (0 : ℝ) ^ 2) + (∑ i : Fin 2, (0 : ℝ) ^ 2) = 1
          rw [w.2, hz, add_zero, add_zero]⟩,
        ⟨by change ∑ i : Fin 2, (0 : ℝ) ^ 2 < 1 / 2; norm_num,
         by change ∑ i : Fin 2, (0 : ℝ) ^ 2 < 1 / 2; norm_num⟩⟩,
       Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
         (Continuous.prodMk continuous_subtype_val
           (continuous_const : Continuous fun _ : Sph 11 => ((0 : Fin 2 → ℝ), (0 : Fin 2 → ℝ))))
         (fun _ => Or.inl rfl))
         (fun w => by
           change (∑ i, (w.1 i) ^ 2) + (∑ i : Fin 2, (0 : ℝ) ^ 2) + (∑ i : Fin 2, (0 : ℝ) ^ 2) = 1
           have hz : ∑ i : Fin 2, (0 : ℝ) ^ 2 = 0 := by norm_num
           rw [w.2, hz, add_zero, add_zero]))
         (fun _ => ⟨by change ∑ i : Fin 2, (0 : ℝ) ^ 2 < 1 / 2; norm_num,
                    by change ∑ i : Fin 2, (0 : ℝ) ^ 2 < 1 / 2; norm_num⟩)⟩
    let raw : ℝ × (V₁ ∩ V₂ : Set CrossSph) → CrossAmb := fun p =>
      (p.2.1.1.1.1, clamp01 p.1 • p.2.1.1.1.2.1, clamp01 p.1 • p.2.1.1.1.2.2)
    have hrpos : ∀ p, 0 < crossNormSq (raw p) := fun p => by
      dsimp [crossNormSq, raw]
      have h1 := hwpos p.2
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          sq_nonneg (clamp01 p.1 * p.2.1.1.1.2.1 i),
        Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
          sq_nonneg (clamp01 p.1 * p.2.1.1.1.2.2 i)]
    have hrmem : ∀ p,
        let u := (1 / Real.sqrt (crossNormSq (raw p))) • raw p
        (∑ i : Fin 2, (u.2.2 i) ^ 2 < 1 / 2) ∧ (∑ i : Fin 2, (u.2.1 i) ^ 2 < 1 / 2) := fun p => by
      have hs0 := clamp01_nonneg p.1; have hs1 := clamp01_le_one p.1
      have hcsq : (clamp01 p.1) ^ 2 ≤ 1 := by nlinarith
      have htot := p.2.1.2; dsimp [crossNormSq] at htot
      have hbound : ∀ (a b : Fin 2 → ℝ),
          (∑ i, (p.2.1.1.1.1 i) ^ 2) + (∑ i, (a i) ^ 2) + (∑ i, (b i) ^ 2) = 1 →
          (∑ i, (a i) ^ 2 < 1 / 2) → (a = 0 ∨ b = 0) →
          (clamp01 p.1) ^ 2 * (∑ i, (a i) ^ 2) <
            ((∑ i, (p.2.1.1.1.1 i) ^ 2) + (clamp01 p.1) ^ 2 * (∑ i, (a i) ^ 2) +
              (clamp01 p.1) ^ 2 * (∑ i, (b i) ^ 2)) / 2 := fun a b ht ha hab => by
        have hnn_a : 0 ≤ ∑ i, (a i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hnn_b : 0 ≤ ∑ i, (b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        rcases hab with rfl | rfl
        · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero, mul_zero, add_zero]
          have hw : 0 < ∑ i, (p.2.1.1.1.1 i) ^ 2 := hwpos p.2
          have : 0 ≤ (clamp01 p.1) ^ 2 * ∑ i, (b i) ^ 2 := mul_nonneg (sq_nonneg _) hnn_b
          linarith
        · simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            Finset.sum_const_zero, mul_zero, add_zero] at ht ⊢
          have hle : (clamp01 p.1) ^ 2 * ∑ i, (a i) ^ 2 ≤ 1 * ∑ i, (a i) ^ 2 :=
            mul_le_mul_of_nonneg_right hcsq hnn_a
          linarith
      constructor
      · change ∑ i : Fin 2, ((1 / Real.sqrt (crossNormSq (raw p))) *
            (raw p).2.2 i) ^ 2 < 1 / 2
        simp_rw [mul_pow, ← Finset.mul_sum, one_div, inv_pow, Real.sq_sqrt (hrpos p).le]
        rw [inv_mul_lt_iff₀ (hrpos p)]
        have hb1 := hbound p.2.1.1.1.2.2 p.2.1.1.1.2.1 (by linarith) p.2.2.1 p.2.1.1.2.symm
        dsimp [crossNormSq, raw] at hb1 ⊢
        simp_rw [mul_pow, ← Finset.mul_sum]
        linarith
      · change ∑ i : Fin 2, ((1 / Real.sqrt (crossNormSq (raw p))) *
            (raw p).2.1 i) ^ 2 < 1 / 2
        simp_rw [mul_pow, ← Finset.mul_sum, one_div, inv_pow, Real.sq_sqrt (hrpos p).le]
        rw [inv_mul_lt_iff₀ (hrpos p)]
        have hb2 := hbound p.2.1.1.1.2.1 p.2.1.1.1.2.2 htot p.2.2.2 p.2.1.1.2
        dsimp [crossNormSq, raw] at hb2 ⊢
        simp_rw [mul_pow, ← Finset.mul_sum]
        linarith
    have hraw_cont : Continuous raw :=
      let c := continuous_subtype_val.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_snd))
      Continuous.prodMk (continuous_fst.comp c)
        (Continuous.prodMk ((clamp01.continuous.comp continuous_fst).smul
            (continuous_fst.comp (continuous_snd.comp c)))
          ((clamp01.continuous.comp continuous_fst).smul
            (continuous_snd.comp (continuous_snd.comp c))))
    let H₁ : C(ℝ × (V₁ ∩ V₂ : Set CrossSph), (V₁ ∩ V₂ : Set CrossSph)) :=
      ⟨fun p => ⟨⟨⟨(1 / Real.sqrt (crossNormSq (raw p))) • raw p,
          p.2.1.1.2.imp (fun h => by simp [raw, h]) (fun h => by simp [raw, h])⟩,
        by rw [crossNormSq_smul, div_pow, one_pow, Real.sq_sqrt (hrpos p).le,
             one_div_mul_cancel (hrpos p).ne']⟩, hrmem p⟩,
       Continuous.subtype_mk (Continuous.subtype_mk (Continuous.subtype_mk
         ((continuous_const.div (Real.continuous_sqrt.comp (continuous_crossNormSq.comp hraw_cont))
           (fun p => (Real.sqrt_pos.mpr (hrpos p)).ne')).smul hraw_cont)
         (fun p => p.2.1.1.2.imp (fun h => by simp [raw, h]) (fun h => by simp [raw, h])))
         (fun p => by
           change crossNormSq ((1 / Real.sqrt (crossNormSq (raw p))) • raw p) = 1
           rw [crossNormSq_smul, div_pow, one_pow, Real.sq_sqrt (hrpos p).le,
             one_div_mul_cancel (hrpos p).ne'])) hrmem⟩
    exact ⟨shEquivOfHE q f g H₁
      (fun z => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        have hcn : crossNormSq (raw (0, z)) = ∑ j, (z.1.1.1.1 j) ^ 2 := by
          change (∑ j, (z.1.1.1.1 j) ^ 2) + (∑ i : Fin 2, (clamp01 0 * z.1.1.1.2.1 i) ^ 2) +
            (∑ i : Fin 2, (clamp01 0 * z.1.1.1.2.2 i) ^ 2) = _
          rw [clamp01_zero]; norm_num
        refine Prod.ext (funext fun i => by
            change (1 / Real.sqrt (crossNormSq (raw (0, z)))) * z.1.1.1.1 i =
              z.1.1.1.1 i / Real.sqrt (∑ j, (z.1.1.1.1 j) ^ 2)
            rw [hcn, one_div, inv_mul_eq_div])
          (Prod.ext (funext fun i => by
              change (1 / Real.sqrt (crossNormSq (raw (0, z)))) * (clamp01 0 * z.1.1.1.2.1 i) = 0
              rw [clamp01_zero, zero_mul, mul_zero])
            (funext fun i => by
              change (1 / Real.sqrt (crossNormSq (raw (0, z)))) * (clamp01 0 * z.1.1.1.2.2 i) = 0
              rw [clamp01_zero, zero_mul, mul_zero])))
      (fun z => by
        apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
        have h1 : raw (1, z) = z.1.1.1 :=
          Prod.ext rfl (Prod.ext (by simp [raw, clamp01_one]) (by simp [raw, clamp01_one]))
        change (1 / Real.sqrt (crossNormSq (raw (1, z)))) • raw (1, z) = z.1.1.1
        rw [h1, z.1.2, Real.sqrt_one, div_one, one_smul])
      ContinuousMap.snd
      (fun w => Subtype.ext (funext fun i => by
        change w.1 i = w.1 i / Real.sqrt (∑ j, (w.1 j) ^ 2)
        rw [w.2, Real.sqrt_one, div_one]))
      (fun _ => rfl)⟩
  obtain ⟨e13_12⟩ := heV₁₂ 13
  obtain ⟨e12_12⟩ := heV₁₂ 12
  have hs13 : Subsingleton (SH 13 (V₁ ∩ V₂ : Set CrossSph)) :=
    e13_12.toEquiv.subsingleton_congr.mpr (by simpa using sph_sh_pos 12 11)
  have hs12 : Subsingleton (SH 12 (V₁ ∩ V₂ : Set CrossSph)) :=
    e12_12.toEquiv.subsingleton_congr.mpr (by simpa using sph_sh_pos 11 11)
  obtain ⟨emv⟩ := exact_equiv_of_subsingleton (mvInc 13 V₁ V₂) (mvSum 13 V₁ V₂)
    (mvConn 12 hV₁ hV₂ hcov) (mv_exact_sum 13 hV₁ hV₂ hcov) (mv_exact_X 12 hV₁ hV₂ hcov)
    hs13 hs12
  obtain ⟨e1⟩ := heV₁
  obtain ⟨e21⟩ := heV₂
  have h13 : Nonempty (SH 13 (Sph 13) ≃ₗ[ZMod 2] ZMod 2) := by simpa using sph_sh_pos 12 13
  obtain ⟨ez⟩ := h13
  let etot : SH 13 CrossSph ≃ₗ[ZMod 2] ZMod 2 × ZMod 2 :=
    emv.symm.trans ((e1.trans ez).prodCongr ((e21.trans e1).trans ez))
  rw [etot.finrank_eq, Module.finrank_prod, Module.finrank_self]

lemma crossSpace_rh13_finrank :
    Module.finrank (ZMod 2)
      (RH 13 CrossSpace {z : CrossSpace | z ≠ ⟨0, Or.inl rfl⟩}) = 2 := by
  let z₀ : CrossSpace := ⟨0, Or.inl rfl⟩
  have hcontr : IsContr CrossSpace :=
    ⟨z₀, ⟨fun p => ⟨(1 - p.1) • p.2.1,
        p.2.2.imp (fun h => by simp [h]) (fun h => by simp [h])⟩,
      Continuous.subtype_mk ((continuous_const.sub continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd)) _⟩,
     fun z => Subtype.ext (by simp), fun z => Subtype.ext (by simp [z₀])⟩
  let A : Set CrossSpace := {z | z ≠ z₀}
  let e1 := rhContrEquiv 12 hcontr A
  have hpos : ∀ z : A, 0 < crossNormSq z.1.1 := fun z =>
    crossNormSq_pos_of_ne_zero fun h => z.2 (Subtype.ext h)
  let f : C(A, CrossSph) :=
    ⟨fun z => ⟨⟨(1 / Real.sqrt (crossNormSq z.1.1)) • z.1.1,
        z.1.2.imp (fun h => by simp [h]) (fun h => by simp [h])⟩,
      by rw [crossNormSq_smul, div_pow, one_pow, Real.sq_sqrt (hpos z).le,
           one_div_mul_cancel (hpos z).ne']⟩,
     by
       have hcs : Continuous (fun z : A =>
           (1 / Real.sqrt (crossNormSq z.1.1)) • z.1.1) :=
         (continuous_const.div (Real.continuous_sqrt.comp (continuous_crossNormSq.comp
             (continuous_subtype_val.comp continuous_subtype_val)))
           (fun z => (Real.sqrt_pos.mpr (hpos z)).ne')).smul
           (continuous_subtype_val.comp continuous_subtype_val)
       exact Continuous.subtype_mk (Continuous.subtype_mk hcs
         (fun z => z.1.2.imp (fun h => by simp [h]) (fun h => by simp [h])))
         (fun z => by rw [crossNormSq_smul, div_pow, one_pow, Real.sq_sqrt (hpos z).le,
           one_div_mul_cancel (hpos z).ne'])⟩
  let g : C(CrossSph, A) :=
    ⟨fun u => ⟨u.1, fun h => by
      have h0 : u.1.1 = 0 := congr_arg Subtype.val h
      have := u.2; simp [crossNormSq, h0] at this⟩,
     Continuous.subtype_mk continuous_subtype_val _⟩
  have hcoef_pos : ∀ p : ℝ × A,
      0 < (1 - clamp01 p.1) * (1 / Real.sqrt (crossNormSq p.2.1.1)) + clamp01 p.1 := fun p => by
    have hr : 0 < Real.sqrt (crossNormSq p.2.1.1) := Real.sqrt_pos.mpr (hpos p.2)
    have hs0 := clamp01_nonneg p.1; have hs1 := clamp01_le_one p.1
    by_cases h : clamp01 p.1 = 0
    · simp only [h, sub_zero, one_mul, add_zero]; positivity
    · have : 0 < clamp01 p.1 := lt_of_le_of_ne hs0 (Ne.symm h)
      have : 0 ≤ (1 - clamp01 p.1) * (1 / Real.sqrt (crossNormSq p.2.1.1)) :=
        mul_nonneg (sub_nonneg.mpr hs1) (by positivity)
      linarith
  let H₁ : C(ℝ × A, A) :=
    ⟨fun p => ⟨⟨((1 - clamp01 p.1) * (1 / Real.sqrt (crossNormSq p.2.1.1)) + clamp01 p.1) •
          p.2.1.1,
        p.2.1.2.imp (fun h => by simp [h]) (fun h => by simp [h])⟩,
      fun heq => by
        rcases smul_eq_zero.mp (congr_arg Subtype.val heq) with hc | hv
        · exact (hcoef_pos p).ne' hc
        · exact p.2.2 (Subtype.ext hv)⟩,
     Continuous.subtype_mk (Continuous.subtype_mk (Continuous.smul
       (((continuous_const.sub (clamp01.continuous.comp continuous_fst)).mul
         (continuous_const.div (Real.continuous_sqrt.comp (continuous_crossNormSq.comp
             (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
           (fun p => (Real.sqrt_pos.mpr (hpos p.2)).ne'))).add
         (clamp01.continuous.comp continuous_fst))
       (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) _) _⟩
  let e2 : SH 13 A ≃ₗ[ZMod 2] SH 13 CrossSph :=
    shEquivOfHE 13 f g H₁
      (fun z => Subtype.ext (Subtype.ext (by simp [H₁, clamp01_zero, f, g])))
      (fun z => Subtype.ext (Subtype.ext (by simp [H₁, clamp01_one])))
      ContinuousMap.snd
      (fun u => Subtype.ext (Subtype.ext (by simp [f, g, u.2])))
      (fun _ => rfl)
  rw [(e1.trans e2).finrank_eq, crossSph_sh13_finrank]

/-- No `T₁` topological space having an open neighborhood of a point `x₀` homeomorphic (pointedly)
to an open neighborhood of `0 ∈ CrossSpace` admits a `ChartedSpace (EuclideanSpace ℝ (Fin d))`
structure for any dimension `d : ℕ`. -/
lemma not_chartedSpace_of_cross_nbhd {X : Type} [TopologicalSpace X] [T1Space X]
    {x₀ : X} {W : Set X} (hW : IsOpen W) (hx₀ : x₀ ∈ W)
    {U : Set CrossSpace} (hU : IsOpen U) (h0U : (⟨0, Or.inl rfl⟩ : CrossSpace) ∈ U)
    (e : U ≃ₜ W) (he0 : e ⟨⟨0, Or.inl rfl⟩, h0U⟩ = ⟨x₀, hx₀⟩)
    (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) X) : False := by
  let z₀ : CrossSpace := ⟨0, Or.inl rfl⟩
  let ch := @chartAt (EuclideanSpace ℝ (Fin d)) _ X _ cs x₀
  have hx_src : x₀ ∈ ch.source := @mem_chart_source (EuclideanSpace ℝ (Fin d)) X _ _ cs x₀
  let eChart : ch.source ≃ₜ ch.target := ch.toHomeomorphSourceTarget
  let y₀ : EuclideanSpace ℝ (Fin d) := ch x₀
  have hy_tgt : y₀ ∈ ch.target := ch.map_source hx_src
  have h1 : RH 13 CrossSpace {z | z ≠ z₀} ≃ₗ[ZMod 2] RH 13 U {u : U | u.1 ≠ z₀} :=
    (rhExcisePoint 13 hU h0U).symm
  have h2 : RH 13 U {u : U | u.1 ≠ z₀} ≃ₗ[ZMod 2] RH 13 W {w : W | w.1 ≠ x₀} :=
    rhEquivOfHomeo 13 e fun u => by
      change (e u).1 ≠ x₀ ↔ u.1 ≠ z₀
      constructor
      · intro h hu; apply h
        have : u = ⟨z₀, h0U⟩ := Subtype.ext hu
        rw [this, he0]
      · intro h he; apply h
        have : e u = e ⟨z₀, h0U⟩ := Subtype.ext (show _ = _ from he.trans (congr_arg Subtype.val he0).symm)
        exact congr_arg Subtype.val (e.injective this)
  have h3 : RH 13 W {w : W | w.1 ≠ x₀} ≃ₗ[ZMod 2] RH 13 X {x | x ≠ x₀} :=
    rhExcisePoint 13 hW hx₀
  have h4 : RH 13 X {x | x ≠ x₀} ≃ₗ[ZMod 2] RH 13 ch.source {x : ch.source | x.1 ≠ x₀} :=
    (rhExcisePoint 13 ch.open_source hx_src).symm
  have h5 : RH 13 ch.source {x : ch.source | x.1 ≠ x₀} ≃ₗ[ZMod 2]
      RH 13 ch.target {y : ch.target | y.1 ≠ y₀} :=
    rhEquivOfHomeo 13 eChart fun x => by
      have he0' : eChart ⟨x₀, hx_src⟩ = ⟨y₀, hy_tgt⟩ := rfl
      change (eChart x).1 ≠ y₀ ↔ x.1 ≠ x₀
      constructor
      · intro h hx; apply h
        have : x = ⟨x₀, hx_src⟩ := Subtype.ext hx
        rw [this, he0']
      · intro h he; apply h
        have : eChart x = eChart ⟨x₀, hx_src⟩ := Subtype.ext he
        exact congr_arg Subtype.val (eChart.injective this)
  have h6 : RH 13 ch.target {y : ch.target | y.1 ≠ y₀} ≃ₗ[ZMod 2]
      RH 13 (EuclideanSpace ℝ (Fin d)) {y | y ≠ y₀} :=
    rhExcisePoint 13 ch.open_target hy_tgt
  let etot := ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6
  have hfr2 : Module.finrank (ZMod 2) (RH 13 (EuclideanSpace ℝ (Fin d)) {y | y ≠ y₀}) = 2 :=
    etot.symm.finrank_eq.trans crossSpace_rh13_finrank
  have hle1 := euclid_rh13_finrank_le_one d y₀
  omega

/-! ### Section 2: Symmetric Matrix Log, Geodesic Slice Homeomorphism, and Eberlein Criterion -/

lemma isHermitian_of_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hA i) j

lemma isSymm_of_isHermitian {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    A.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hA i) j

lemma orth_of_eigenvectorUnitary {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
    U.transpose * U = 1 ∧ U * U.transpose = 1 := by
  intro U
  have h1 : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have h2 : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  exact ⟨by simpa [Matrix.star_eq_conjTranspose] using h1,
         by simpa [Matrix.star_eq_conjTranspose] using h2⟩

lemma spectral_real {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
    A = U * Matrix.diagonal hA.eigenvalues * U.transpose := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.star_eq_conjTranspose] using h

lemma exp_conj_orth {m : ℕ} (U D : Matrix (Fin m) (Fin m) ℝ)
    (hU : U * U.transpose = 1) (hUt : U.transpose * U = 1) :
    NormedSpace.exp (U * D * U.transpose) = U * NormedSpace.exp D * U.transpose := by
  let u : (Matrix (Fin m) (Fin m) ℝ)ˣ := ⟨U, U.transpose, hU, hUt⟩
  have := Matrix.exp_units_conj u D
  simpa [u, Matrix.mul_assoc] using this

lemma exp_diagonal_real {m : ℕ} (d : Fin m → ℝ) :
    NormedSpace.exp (Matrix.diagonal d) = Matrix.diagonal (fun i => Real.exp (d i)) := by
  rw [Matrix.exp_diagonal, Pi.exp_def, Real.exp_eq_exp_ℝ]

lemma exp_spectral {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsHermitian) :
    let U : Matrix (Fin m) (Fin m) ℝ := hA.eigenvectorUnitary
    NormedSpace.exp A = U * Matrix.diagonal (fun i => Real.exp (hA.eigenvalues i)) * U.transpose := by
  intro U
  obtain ⟨hUt, hU⟩ := orth_of_eigenvectorUnitary hA
  conv_lhs => rw [spectral_real hA]
  rw [exp_conj_orth U _ hU hUt, exp_diagonal_real]

lemma exp_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    (NormedSpace.exp A).IsSymm := by
  simpa [Matrix.IsSymm] using (Matrix.exp_transpose A).symm.trans (congr_arg _ hA)

lemma exp_posDef {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    (NormedSpace.exp A).PosDef := by
  let hH := isHermitian_of_isSymm hA
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  obtain ⟨_, hU⟩ := orth_of_eigenvectorUnitary hH
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_isSymm (exp_isSymm hA),
    fun v hv => ?_⟩
  rw [exp_spectral hH]
  let w : Fin m → ℝ := U.transpose.mulVec v
  have hw : w ≠ 0 := fun h0 => hv (by
    have h1 := congr_arg U.mulVec h0
    rwa [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec, Matrix.mulVec_zero] at h1)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hval : star v ⬝ᵥ (U * Matrix.diagonal (fun k => Real.exp (hH.eigenvalues k)) *
      U.transpose).mulVec v = ∑ k, Real.exp (hH.eigenvalues k) * (w k) ^ 2 := by
    have hvu : Matrix.vecMul v U = w := by
      ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, w, mul_comm]
    rw [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvu,
      ← Matrix.mulVec_mulVec]
    exact Finset.sum_congr rfl fun k _ => by simp [Matrix.mulVec_diagonal, w]; ring
  rw [hval]
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (sq_pos_of_ne_zero hi))
    (Finset.single_le_sum (fun k _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
      (Finset.mem_univ i))

lemma det_exp_of_isSymm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    (NormedSpace.exp A).det = Real.exp A.trace := by
  let hH := isHermitian_of_isSymm hA
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  obtain ⟨hUt, hU⟩ := orth_of_eigenvectorUnitary hH
  have hdetU : U.det * U.transpose.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  have htr : A.trace = ∑ i, hH.eigenvalues i := by
    conv_lhs => rw [spectral_real hH]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUt, one_mul, Matrix.trace_diagonal]
  rw [exp_spectral hH, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetU, one_mul,
    Matrix.det_diagonal, htr, Real.exp_sum]

noncomputable def expSL {n : ℕ} (X : Mat n) (hX : X ∈ cartanP n) : SL n :=
  ⟨NormedSpace.exp X, (det_exp_of_isSymm hX.1).trans (by rw [hX.2, Real.exp_zero])⟩

lemma smul_mem_cartanP {n : ℕ} {X : Mat n} (hX : X ∈ cartanP n) (t : ℝ) :
    t • X ∈ cartanP n :=
  ⟨by simp [Matrix.IsSymm, hX.1.eq], by simp [hX.2]⟩

/-- Symmetric logarithm of a positive-definite real matrix. -/
noncomputable def symLog {m : ℕ} (P : Matrix (Fin m) (Fin m) ℝ) (hP : P.PosDef) :
    Matrix (Fin m) (Fin m) ℝ :=
  let U : Matrix (Fin m) (Fin m) ℝ := hP.1.eigenvectorUnitary
  U * Matrix.diagonal (fun i => Real.log (hP.1.eigenvalues i)) * U.transpose

lemma symLog_isSymm {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) :
    (symLog P hP).IsSymm := by
  simp only [symLog, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

lemma exp_symLog {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) :
    NormedSpace.exp (symLog P hP) = P := by
  let U : Matrix (Fin m) (Fin m) ℝ := hP.1.eigenvectorUnitary
  obtain ⟨hUt, hU⟩ := orth_of_eigenvectorUnitary hP.1
  simp only [symLog]
  rw [exp_conj_orth U _ hU hUt, exp_diagonal_real]
  have hlog : (fun i => Real.exp (Real.log (hP.1.eigenvalues i))) = hP.1.eigenvalues :=
    funext fun i => Real.exp_log (hP.eigenvalues_pos i)
  rw [hlog, ← spectral_real hP.1]

lemma exp_injective_on_isSymm {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) (heq : NormedSpace.exp A = NormedSpace.exp B) :
    A = B := by
  let hHA := isHermitian_of_isSymm hA
  let hHB := isHermitian_of_isSymm hB
  let UA : Matrix (Fin m) (Fin m) ℝ := hHA.eigenvectorUnitary
  let UB : Matrix (Fin m) (Fin m) ℝ := hHB.eigenvectorUnitary
  obtain ⟨hUAt, hUA⟩ := orth_of_eigenvectorUnitary hHA
  obtain ⟨hUBt, hUB⟩ := orth_of_eigenvectorUnitary hHB
  let C := UA.transpose * UB
  have hcomm : Matrix.diagonal (fun i => Real.exp (hHA.eigenvalues i)) * C =
      C * Matrix.diagonal (fun j => Real.exp (hHB.eigenvalues j)) := by
    have h1 := heq
    rw [exp_spectral hHA, exp_spectral hHB] at h1
    calc Matrix.diagonal (fun i => Real.exp (hHA.eigenvalues i)) * C
        = (UA.transpose * UA) * Matrix.diagonal (fun i => Real.exp (hHA.eigenvalues i)) *
            (UA.transpose * UB) := by rw [hUAt, one_mul]
      _ = UA.transpose * (UA * Matrix.diagonal (fun i => Real.exp (hHA.eigenvalues i)) *
            UA.transpose) * UB := by simp only [Matrix.mul_assoc]
      _ = UA.transpose * (UB * Matrix.diagonal (fun j => Real.exp (hHB.eigenvalues j)) *
            UB.transpose) * UB := by rw [h1]
      _ = C * Matrix.diagonal (fun j => Real.exp (hHB.eigenvalues j)) * (UB.transpose * UB) := by
            simp only [C, Matrix.mul_assoc]
      _ = C * Matrix.diagonal (fun j => Real.exp (hHB.eigenvalues j)) := by rw [hUBt, mul_one]
  have hcomm0 : Matrix.diagonal hHA.eigenvalues * C = C * Matrix.diagonal hHB.eigenvalues := by
    ext i j
    have hij := congr_fun (congr_fun hcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hc : C i j = 0
    · simp [hc]
    · have hexp : Real.exp (hHA.eigenvalues i) = Real.exp (hHB.eigenvalues j) :=
        mul_right_cancel₀ hc (by linarith)
      rw [Real.exp_injective hexp, mul_comm]
  calc A = UA * Matrix.diagonal hHA.eigenvalues * UA.transpose := spectral_real hHA
    _ = UA * (Matrix.diagonal hHA.eigenvalues * C) * UB.transpose := by
          simp only [C, Matrix.mul_assoc]; rw [hUB, mul_one]
    _ = UA * (C * Matrix.diagonal hHB.eigenvalues) * UB.transpose := by rw [hcomm0]
    _ = (UA * UA.transpose) * UB * Matrix.diagonal hHB.eigenvalues * UB.transpose := by
          simp only [C, Matrix.mul_assoc]
    _ = B := by rw [hUA, one_mul]; exact (spectral_real hHB).symm

lemma symLog_exp {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsSymm) :
    symLog (NormedSpace.exp A) (exp_posDef hA) = A :=
  exp_injective_on_isSymm (symLog_isSymm _) hA (exp_symLog _)

lemma trace_symLog {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef) :
    (symLog P hP).trace = Real.log P.det :=
  Real.exp_injective (by
    rw [← det_exp_of_isSymm (symLog_isSymm hP), exp_symLog hP, Real.exp_log hP.det_pos])

lemma frob_sq_symLog_le {m : ℕ} {P : Matrix (Fin m) (Fin m) ℝ} (hP : P.PosDef)
    {a b : ℝ} (ha : 0 < a)
    (hlo : ∀ i, a ≤ hP.1.eigenvalues i) (hhi : ∀ i, hP.1.eigenvalues i ≤ b) :
    ((symLog P hP).transpose * symLog P hP).trace ≤
      (m : ℝ) * (max |Real.log a| |Real.log b|) ^ 2 := by
  let U : Matrix (Fin m) (Fin m) ℝ := hP.1.eigenvectorUnitary
  obtain ⟨hUt, _⟩ := orth_of_eigenvectorUnitary hP.1
  rw [(symLog_isSymm hP).eq]
  have hsq : (symLog P hP * symLog P hP).trace =
      ∑ i, (Real.log (hP.1.eigenvalues i)) ^ 2 := by
    simp only [symLog]
    have hmul : (U * Matrix.diagonal (fun i => Real.log (hP.1.eigenvalues i)) * U.transpose) *
        (U * Matrix.diagonal (fun i => Real.log (hP.1.eigenvalues i)) * U.transpose) =
        U * (Matrix.diagonal (fun i => Real.log (hP.1.eigenvalues i)) *
          Matrix.diagonal (fun i => Real.log (hP.1.eigenvalues i))) * U.transpose := by
      simp only [Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc U.transpose U, hUt, one_mul]
    rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUt, one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  rw [hsq]
  calc ∑ i : Fin m, (Real.log (hP.1.eigenvalues i)) ^ 2
      ≤ ∑ _i : Fin m, (max |Real.log a| |Real.log b|) ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]
        refine sq_le_sq.mpr ?_
        rw [abs_abs, abs_of_nonneg (le_max_of_le_left (abs_nonneg _)), abs_le]
        have h1 : Real.log a ≤ Real.log (hP.1.eigenvalues i) := Real.log_le_log ha (hlo i)
        have h2 : Real.log (hP.1.eigenvalues i) ≤ Real.log b :=
          Real.log_le_log (hP.eigenvalues_pos i) (hhi i)
        have hla : -max |Real.log a| |Real.log b| ≤ Real.log a := by
          linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|]
        have hlb : Real.log b ≤ max |Real.log a| |Real.log b| :=
          (le_abs_self (Real.log b)).trans (le_max_right |Real.log a| |Real.log b|)
        exact ⟨hla.trans h1, h2.trans hlb⟩
    _ = (m : ℝ) * (max |Real.log a| |Real.log b|) ^ 2 := by simp

lemma continuous_symLog (m : ℕ) :
    Continuous (fun P : {Q : Matrix (Fin m) (Fin m) ℝ // Q.PosDef} => symLog P.1 P.2) := by
  by_cases hm : m = 0
  · subst hm; exact continuous_of_const fun _ _ => Matrix.ext fun i => Fin.elim0 i
  have hne_fin : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hm)
  rw [continuous_iff_continuousAt]; intro P₀
  let S : Set (Fin m → ℝ) := {v | ∑ i, (v i) ^ 2 = 1}
  have hSc : IsCompact S := Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2) continuous_const)
    (isBounded_iff_forall_norm_le.mpr ⟨1, fun v (hv : ∑ i, (v i) ^ 2 = 1) =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
        rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one, ← hv]
        exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)⟩)
  let i0 : Fin m := Classical.choice hne_fin
  have hSne : S.Nonempty := ⟨fun i => if i = i0 then 1 else 0, by
    change (∑ i : Fin m, (if i = i0 then (1 : ℝ) else 0) ^ 2) = 1
    simp⟩
  have hqcont : Continuous (fun v : Fin m → ℝ => v ⬝ᵥ P₀.1.mulVec v) := by
    have : (fun v : Fin m → ℝ => v ⬝ᵥ P₀.1.mulVec v) =
        fun v => ∑ i, v i * ∑ j, P₀.1 i j * v j := rfl
    rw [this]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j))
  obtain ⟨vmin, hvmin, hmin⟩ := hSc.exists_isMinOn hSne hqcont.continuousOn
  have hvne : vmin ≠ 0 := fun h0 => by simp [S, h0] at hvmin
  let c₀ : ℝ := vmin ⬝ᵥ P₀.1.mulVec vmin
  have hc₀ : 0 < c₀ := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp P₀.2).2 hvne
  obtain ⟨vmax, hvmax, hmax⟩ := hSc.exists_isMaxOn hSne hqcont.continuousOn
  let C₀ : ℝ := vmax ⬝ᵥ P₀.1.mulVec vmax
  have hC₀ : c₀ ≤ C₀ := hmin hvmax
  have hquad_diff : ∀ (Q : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ), v ∈ S →
      |v ⬝ᵥ Q.mulVec v - v ⬝ᵥ P₀.1.mulVec v| ≤ (m : ℝ) ^ 2 * ‖Q - P₀.1‖ := fun Q v hv => by
    have hvle : ∀ i, |v i| ≤ 1 := fun i => by
      rw [← sq_le_one_iff_abs_le_one, ← hv]
      exact Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
    have hsub : v ⬝ᵥ Q.mulVec v - v ⬝ᵥ P₀.1.mulVec v =
        ∑ i, ∑ j, v i * (Q - P₀.1) i j * v j := by
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub,
        mul_left_comm, mul_comm]
    rw [hsub]
    calc |∑ i : Fin m, ∑ j : Fin m, v i * (Q - P₀.1) i j * v j|
        ≤ ∑ i : Fin m, ∑ j : Fin m, |v i * (Q - P₀.1) i j * v j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, ‖Q - P₀.1‖ := Finset.sum_le_sum fun i _ =>
          Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul]
            have hent : |(Q - P₀.1) i j| ≤ ‖Q - P₀.1‖ := by
              have h1 : |(Q - P₀.1) i j| ^ 2 ≤
                  ∑ r : Fin m, ∑ c : Fin m, ‖(Q - P₀.1) r c‖ ^ (2 : ℝ) := by
                have hrc : ∀ r c, ‖(Q - P₀.1) r c‖ ^ (2 : ℝ) = |(Q - P₀.1) r c| ^ 2 := fun r c => by
                  rw [Real.norm_eq_abs, Real.rpow_two]
                simp_rw [hrc]
                have ha : |(Q - P₀.1) i j| ^ 2 ≤ ∑ c : Fin m, |(Q - P₀.1) i c| ^ 2 :=
                  Finset.single_le_sum (f := fun c => |(Q - P₀.1) i c| ^ 2)
                    (fun c _ => sq_nonneg _) (Finset.mem_univ j)
                have hb : ∑ c : Fin m, |(Q - P₀.1) i c| ^ 2 ≤
                    ∑ r : Fin m, ∑ c : Fin m, |(Q - P₀.1) r c| ^ 2 :=
                  Finset.single_le_sum (f := fun r => ∑ c : Fin m, |(Q - P₀.1) r c| ^ 2)
                    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
                    (Finset.mem_univ i)
                exact ha.trans hb
              rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq (abs_nonneg _)]
              exact Real.sqrt_le_sqrt h1
            calc |v i| * |(Q - P₀.1) i j| * |v j|
                ≤ 1 * ‖Q - P₀.1‖ * 1 := by
                  have := mul_le_mul (hvle i) hent (abs_nonneg _) zero_le_one
                  exact mul_le_mul this (hvle j) (abs_nonneg _) (by positivity)
              _ = ‖Q - P₀.1‖ := by ring
      _ = (m : ℝ) ^ 2 * ‖Q - P₀.1‖ := by simp [sq, mul_assoc]
  let δ : ℝ := c₀ / (2 * ((m : ℝ) ^ 2 + 1))
  have hδ : 0 < δ := div_pos hc₀ (by positivity)
  let a : ℝ := c₀ / 2
  let b : ℝ := C₀ + c₀ / 2
  let R : ℝ := Real.sqrt ((m : ℝ) * (max |Real.log a| |Real.log b|) ^ 2) + 1
  let K : Set (Matrix (Fin m) (Fin m) ℝ) := {X | X.IsSymm ∧ ‖X‖ ≤ R}
  have hKc : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_eq (continuous_id.matrix_transpose) continuous_id).inter
      (isClosed_le continuous_norm continuous_const))
    (isBounded_iff_forall_norm_le.mpr ⟨R, fun _ h => h.2⟩)
  have hexp_cont : Continuous (NormedSpace.exp : Matrix (Fin m) (Fin m) ℝ → _) :=
    NormedSpace.exp_continuous
  let fK : K → Matrix (Fin m) (Fin m) ℝ := fun X => NormedSpace.exp X.1
  have hfK_inj : Function.Injective fK := fun X₁ X₂ h =>
    Subtype.ext (exp_injective_on_isSymm X₁.2.1 X₂.2.1 h)
  have hfK_emb : Topology.IsClosedEmbedding fK := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
    exact (hexp_cont.comp continuous_subtype_val).isClosedEmbedding hfK_inj
  have hmemK : ∀ Q : {Q : Matrix (Fin m) (Fin m) ℝ // Q.PosDef},
      dist Q P₀ < δ → symLog Q.1 Q.2 ∈ K := fun Q hQ => by
    refine ⟨symLog_isSymm Q.2, ?_⟩
    have hnorm : ‖Q.1 - P₀.1‖ < δ := by rwa [Subtype.dist_eq, dist_eq_norm] at hQ
    have hbd : (m : ℝ) ^ 2 * ‖Q.1 - P₀.1‖ ≤ c₀ / 2 := by
      have h1 : (m : ℝ) ^ 2 * ‖Q.1 - P₀.1‖ ≤ (m : ℝ) ^ 2 * δ :=
        mul_le_mul_of_nonneg_left hnorm.le (sq_nonneg _)
      have h2 : (m : ℝ) ^ 2 * δ ≤ c₀ / 2 := by
        have hpos : (0 : ℝ) < 2 * ((m : ℝ) ^ 2 + 1) := by positivity
        change (m : ℝ) ^ 2 * (c₀ / (2 * ((m : ℝ) ^ 2 + 1))) ≤ c₀ / 2
        rw [← mul_div_assoc, div_le_div_iff₀ hpos zero_lt_two]
        nlinarith [sq_nonneg (m : ℝ)]
      exact h1.trans h2
    have heig : ∀ i, a ≤ Q.2.1.eigenvalues i ∧ Q.2.1.eigenvalues i ≤ b := fun i => by
      let U : Matrix (Fin m) (Fin m) ℝ := Q.2.1.eigenvectorUnitary
      obtain ⟨hUt, _⟩ := orth_of_eigenvectorUnitary Q.2.1
      let v : Fin m → ℝ := fun k => U k i
      have hvS : v ∈ S := by
        have h1 : (U.transpose * U) i i = 1 := by rw [hUt, Matrix.one_apply_eq]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq] at h1
        exact h1
      have hqv : v ⬝ᵥ Q.1.mulVec v = Q.2.1.eigenvalues i := by
        have hsp : Q.1 = U * Matrix.diagonal Q.2.1.eigenvalues * U.transpose := spectral_real Q.2.1
        have hUv : U.transpose.mulVec v = Pi.single i 1 := by
          ext k
          have hk : (U.transpose * U) k i = (1 : Matrix (Fin m) (Fin m) ℝ) k i := by rw [hUt]
          simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
            Pi.single_apply, Matrix.mulVec, dotProduct, v] using hk
        have hmv : Q.1.mulVec v = Q.2.1.eigenvalues i • v := by
          calc Q.1.mulVec v
              = (U * Matrix.diagonal Q.2.1.eigenvalues * U.transpose).mulVec v :=
                  congr_arg (fun M => M.mulVec v) hsp
            _ = U.mulVec ((Matrix.diagonal Q.2.1.eigenvalues).mulVec (U.transpose.mulVec v)) := by
                  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
            _ = U.mulVec (Pi.single i (Q.2.1.eigenvalues i)) := by
                  rw [hUv]; congr 1; ext k
                  simp only [Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
                  split_ifs with h <;> simp [h]
            _ = Q.2.1.eigenvalues i • v := by
                  ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, v, mul_comm]
        rw [hmv, dotProduct_smul, smul_eq_mul]
        have hs : v ⬝ᵥ v = 1 := by
          change ∑ k : Fin m, v k * v k = 1
          have hvS' : ∑ k : Fin m, (v k) ^ 2 = 1 := hvS
          simpa [sq] using hvS'
        rw [hs, mul_one]
      have hd := (hquad_diff Q.1 v hvS).trans hbd
      rw [hqv, abs_le] at hd
      exact ⟨by dsimp [a]; linarith [show c₀ ≤ v ⬝ᵥ P₀.1.mulVec v from hmin hvS],
             by dsimp [b]; linarith [show v ⬝ᵥ P₀.1.mulVec v ≤ C₀ from hmax hvS]⟩
    have hfr := frob_sq_symLog_le Q.2 (half_pos hc₀)
      (fun i => (heig i).1) (fun i => (heig i).2)
    have hnorm_eq : ‖symLog Q.1 Q.2‖ =
        Real.sqrt (((symLog Q.1 Q.2).transpose * symLog Q.1 Q.2).trace) := by
      rw [Matrix.frobenius_norm_def]
      have hsum : (∑ i : Fin m, ∑ j : Fin m, ‖symLog Q.1 Q.2 i j‖ ^ (2 : ℝ)) =
          ((symLog Q.1 Q.2).transpose * symLog Q.1 Q.2).trace := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Real.norm_eq_abs, Real.rpow_two, sq_abs]
        simp_rw [sq]
        exact Finset.sum_comm
      rw [hsum, Real.sqrt_eq_rpow]
    rw [hnorm_eq]
    linarith [Real.sqrt_le_sqrt hfr]
  let B : Set {Q : Matrix (Fin m) (Fin m) ℝ // Q.PosDef} := {Q | ‖Q.1 - P₀.1‖ < δ}
  have hBo : IsOpen B := isOpen_lt
    (continuous_norm.comp (continuous_subtype_val.sub continuous_const)) continuous_const
  have hP₀B : P₀ ∈ B := by change ‖P₀.1 - P₀.1‖ < δ; simpa using hδ
  let g : B → K := fun Q => ⟨symLog Q.1.1 Q.1.2, hmemK Q.1 (by
    rw [Subtype.dist_eq, dist_eq_norm]; exact Q.2)⟩
  have hfg : Continuous (fK ∘ g) := by
    have : fK ∘ g = fun Q : B => Q.1.1 := funext fun Q => exp_symLog Q.1.2
    rw [this]; exact continuous_subtype_val.comp continuous_subtype_val
  have hg : Continuous g := hfK_emb.isEmbedding.continuous_iff.mpr hfg
  have hcontOn : ContinuousOn (fun Q : {Q // Q.PosDef} => symLog Q.1 Q.2) B :=
    continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg)
  exact hcontOn.continuousAt (hBo.mem_nhds hP₀B)

/-! #### Cartan Identification `SymSpace n ≃ₜ SPD₁ n` and Trace-Minimization Geodesic Slice -/

abbrev SPD1 (n : ℕ) : Type :=
  {P : Mat n // P.PosDef ∧ P.det = 1}

lemma g_gt_posDef {n : ℕ} (g : SL n) : ((g : Mat n) * (g : Mat n).transpose).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨isHermitian_of_isSymm (by
      simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]),
    fun v hv => ?_⟩
  let w : Fin (n + 1) → ℝ := (g : Mat n).transpose.mulVec v
  have hw : w ≠ 0 := fun h0 => hv (by
    have hdet : IsUnit (g : Mat n).transpose.det := by
      rw [Matrix.det_transpose, g.2]; exact isUnit_one
    exact Matrix.eq_zero_of_mulVec_eq_zero hdet.ne_zero h0)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  have hval : star v ⬝ᵥ ((g : Mat n) * (g : Mat n).transpose).mulVec v = ∑ k, (w k) ^ 2 := by
    have hvg : Matrix.vecMul v (g : Mat n) = w := by
      ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, w, mul_comm]
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvg]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  rw [hval]
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ i))

lemma expSL_inv_coe {n : ℕ} (X : Mat n) (hX : X ∈ cartanP n) :
    (((expSL X hX)⁻¹ : SL n) : Mat n) = NormedSpace.exp (-X) := by
  refine left_inv_eq_right_inv
    (by rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one]) ?_
  change NormedSpace.exp X * NormedSpace.exp (-X) = 1
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl X).neg_right, add_neg_cancel,
    NormedSpace.exp_zero]

noncomputable def spd1Sqrt {n : ℕ} (P : SPD1 n) : SL n :=
  expSL ((1 / 2 : ℝ) • symLog P.1 P.2.1)
    ⟨by simp [Matrix.IsSymm, (symLog_isSymm P.2.1).eq],
     by simp [trace_symLog P.2.1, P.2.2]⟩

lemma spd1Sqrt_mul_self {n : ℕ} (P : SPD1 n) :
    ((spd1Sqrt P : Mat n) * (spd1Sqrt P : Mat n).transpose) = P.1 := by
  have hs : (spd1Sqrt P : Mat n).IsSymm :=
    exp_isSymm (by simp [Matrix.IsSymm, (symLog_isSymm P.2.1).eq])
  rw [hs.eq]
  change NormedSpace.exp ((1 / 2 : ℝ) • symLog P.1 P.2.1) *
    NormedSpace.exp ((1 / 2 : ℝ) • symLog P.1 P.2.1) = P.1
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _)]
  have h1 : (1 / 2 : ℝ) • symLog P.1 P.2.1 + (1 / 2 : ℝ) • symLog P.1 P.2.1 =
      symLog P.1 P.2.1 := by ext i j; simp; ring
  rw [h1, exp_symLog]

lemma spd1Sqrt_inv_mul_orth {n : ℕ} (P : SPD1 n) (g : SL n)
    (hg : (g : Mat n) * (g : Mat n).transpose = P.1) :
    (((spd1Sqrt P)⁻¹ * g : SL n) : Mat n).transpose *
      (((spd1Sqrt P)⁻¹ * g : SL n) : Mat n) = 1 := by
  refine mul_eq_one_comm.mp ?_
  let L : Mat n := symLog P.1 P.2.1
  have hinv : (((spd1Sqrt P)⁻¹ : SL n) : Mat n) = NormedSpace.exp (-((1 / 2 : ℝ) • L)) :=
    expSL_inv_coe _ _
  have hsym : (((spd1Sqrt P)⁻¹ : SL n) : Mat n).IsSymm := by
    rw [hinv]; exact exp_isSymm (by simp [L, Matrix.IsSymm, (symLog_isSymm P.2.1).eq])
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, hsym.eq, Matrix.mul_assoc,
    ← Matrix.mul_assoc (g : Mat n), hg, hinv]
  have hPeq : P.1 = NormedSpace.exp L := (exp_symLog P.2.1).symm
  have hcomm1 : Commute L (-((1 / 2 : ℝ) • L)) := ((Commute.refl L).smul_right _).neg_right
  have hsum1 : L + -((1 / 2 : ℝ) • L) = (1 / 2 : ℝ) • L := by ext i j; simp; ring
  have hcomm2 : Commute (-((1 / 2 : ℝ) • L)) ((1 / 2 : ℝ) • L) := (Commute.refl _).neg_left
  calc NormedSpace.exp (-((1 / 2 : ℝ) • L)) * (P.1 * NormedSpace.exp (-((1 / 2 : ℝ) • L)))
      = NormedSpace.exp (-((1 / 2 : ℝ) • L)) *
          (NormedSpace.exp L * NormedSpace.exp (-((1 / 2 : ℝ) • L))) := by
            conv_lhs => arg 2; arg 1; rw [hPeq]
    _ = NormedSpace.exp (-((1 / 2 : ℝ) • L)) * NormedSpace.exp ((1 / 2 : ℝ) • L) := by
          rw [← Matrix.exp_add_of_commute _ _ hcomm1, hsum1]
    _ = 1 := by
          rw [← Matrix.exp_add_of_commute _ _ hcomm2, neg_add_cancel, NormedSpace.exp_zero]

lemma continuous_mat_exp (m : ℕ) :
    Continuous (fun A : Matrix (Fin m) (Fin m) ℝ => NormedSpace.exp A) := by
  have hc : @Continuous (Matrix (Fin m) (Fin m) ℝ) (Matrix (Fin m) (Fin m) ℝ)
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace NormedSpace.exp :=
    NormedSpace.exp_continuous
  have hdom : (PseudoMetricSpace.toUniformSpace.toTopologicalSpace :
      TopologicalSpace (Matrix (Fin m) (Fin m) ℝ)) = instTopologicalSpaceMatrix := rfl
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hij : @Continuous (Matrix (Fin m) (Fin m) ℝ) ℝ
      PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (fun A => NormedSpace.exp A i j) := by
    have hproj : @Continuous (Matrix (Fin m) (Fin m) ℝ) ℝ
        PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ (fun B => B i j) := by
      rw [hdom]; exact (continuous_apply j).comp (continuous_apply i)
    exact hproj.comp hc
  rwa [hdom] at hij

lemma continuous_mat_smul {X : Type} [TopologicalSpace X] {m : ℕ}
    {c : X → ℝ} {f : X → Matrix (Fin m) (Fin m) ℝ} (hc : Continuous c) (hf : Continuous f) :
    Continuous (fun x => c x • f x) :=
  continuous_pi fun i => continuous_pi fun j =>
    hc.mul ((continuous_apply j).comp ((continuous_apply i).comp hf))

lemma continuous_symLog_comp {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : X → Matrix (Fin m) (Fin m) ℝ} (hf : Continuous f) (hP : ∀ x, (f x).PosDef) :
    Continuous (fun x => symLog (f x) (hP x)) :=
  continuous_pi fun i => continuous_pi fun j => by
    let S := @Subtype (Matrix (Fin m) (Fin m) ℝ) Matrix.PosDef
    let tS : TopologicalSpace S := @instTopologicalSpaceSubtype _ _ instTopologicalSpaceMatrix
    have hpij : @Continuous (Matrix (Fin m) (Fin m) ℝ) ℝ instTopologicalSpaceMatrix _
        (fun M => M i j) := (continuous_apply j).comp (continuous_apply i)
    have h1 : @Continuous S ℝ tS _ (fun Q => symLog Q.1 Q.2 i j) :=
      @Continuous.comp S (Matrix (Fin m) (Fin m) ℝ) ℝ tS instTopologicalSpaceMatrix _
        _ _ hpij (continuous_symLog m)
    rw [continuous_def]
    intro u hu
    rcases isOpen_induced_iff.mp (h1.isOpen_preimage u hu) with ⟨v, hv, hvu⟩
    have heq : (fun x => symLog (f x) (hP x) i j) ⁻¹' u = f ⁻¹' v := by
      ext x; exact (Set.ext_iff.mp hvu ⟨f x, hP x⟩).symm
    rw [heq]; exact hv.preimage hf

lemma continuous_mat_exp_comp {X : Type} [TopologicalSpace X] {m : ℕ}
    {f : X → Matrix (Fin m) (Fin m) ℝ} (hf : Continuous f) :
    Continuous (fun x => NormedSpace.exp (f x)) :=
  @Continuous.comp X (Matrix (Fin m) (Fin m) ℝ) (Matrix (Fin m) (Fin m) ℝ)
    _ instTopologicalSpaceMatrix instTopologicalSpaceMatrix _ _ (continuous_mat_exp m) hf

lemma continuous_spd1Sqrt (n : ℕ) : Continuous (spd1Sqrt (n := n)) := by
  refine continuous_induced_rng.mpr ?_
  have hlog : Continuous (fun P : SPD1 n => symLog P.1 P.2.1) :=
    continuous_symLog_comp continuous_subtype_val fun P : SPD1 n => P.2.1
  exact continuous_mat_exp_comp (continuous_mat_smul continuous_const hlog)

noncomputable def spd1OfSL {n : ℕ} (g : SL n) : SPD1 n :=
  ⟨(g : Mat n) * (g : Mat n).transpose, g_gt_posDef g, by
    rw [Matrix.det_mul, Matrix.det_transpose, g.2, one_mul]⟩

noncomputable def cartanHomeo (n : ℕ) : SymSpace n ≃ₜ SPD1 n where
  toFun := Quotient.lift (spd1OfSL (n := n)) (fun a b hab => Subtype.ext (by
    change (a : Mat n) * (a : Mat n).transpose = (b : Mat n) * (b : Mat n).transpose
    have hk : ((a⁻¹ * b : SL n) : Mat n).transpose * ((a⁻¹ * b : SL n) : Mat n) = 1 :=
      QuotientGroup.leftRel_apply.mp hab
    have hk' : ((a⁻¹ * b : SL n) : Mat n) * ((a⁻¹ * b : SL n) : Mat n).transpose = 1 :=
      mul_eq_one_comm.mpr hk
    have hb : (b : Mat n) = (a : Mat n) * ((a⁻¹ * b : SL n) : Mat n) := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    rw [hb, Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((a⁻¹ * b : SL n) : Mat n), hk', one_mul]))
  invFun P := symCoset (spd1Sqrt P)
  left_inv q := Quotient.inductionOn q fun g =>
    Quotient.sound (QuotientGroup.leftRel_apply.mpr (spd1Sqrt_inv_mul_orth (spd1OfSL g) g rfl))
  right_inv P := Subtype.ext (spd1Sqrt_mul_self P)
  continuous_toFun := continuous_quot_lift _
    (Continuous.subtype_mk
      (continuous_induced_dom.mul continuous_induced_dom.matrix_transpose) _)
  continuous_invFun := continuous_coinduced_rng.comp (continuous_spd1Sqrt n)

lemma smul_conj {n : ℕ} (c : ℝ) (K A B : Mat n) :
    c • (K * A * B) = K * (c • A) * B := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

/-! #### Trace-Minimization Slice Homeomorphism `Slice n ≃ₜ OrientedGeodesics n` -/

abbrev UnitSphereP (n : ℕ) : Type :=
  {A : Mat n // A ∈ cartanP n ∧ killingForm n A A = 1}

lemma unitSphereP_ne_zero {n : ℕ} (A : UnitSphereP n) : A.1 ≠ 0 := by
  intro h0
  have hk := A.2.2
  simp [killingForm, h0] at hk

noncomputable def tracePsi {n : ℕ} (P : Mat n) (A : Mat n) (t : ℝ) : ℝ :=
  (P * NormedSpace.exp ((2 * t) • A) * A).trace

lemma continuous_tracePsi {n : ℕ} {X : Type} [TopologicalSpace X]
    {P A : X → Mat n} {t : X → ℝ}
    (hP : Continuous P) (hA : Continuous A) (ht : Continuous t) :
    Continuous (fun x => tracePsi (P x) (A x) (t x)) := by
  have hexp : Continuous (fun x => NormedSpace.exp ((2 * t x) • A x)) :=
    continuous_mat_exp_comp (continuous_mat_smul (continuous_const.mul ht) hA)
  have hmul : ∀ {F G : X → Mat n}, Continuous F → Continuous G →
      Continuous (fun x => F x * G x) := fun {F G} hF hG =>
    continuous_pi fun i => continuous_pi fun j => by
      show Continuous fun x => ∑ k : Fin (n + 1), F x i k * G x k j
      exact continuous_finsetSum Finset.univ fun k _ =>
        ((continuous_apply k).comp ((continuous_apply i).comp hF)).mul
          ((continuous_apply j).comp ((continuous_apply k).comp hG))
  have hprod := hmul (hmul hP hexp) hA
  show Continuous fun x => ∑ i : Fin (n + 1), (P x * NormedSpace.exp ((2 * t x) • A x) * A x) i i
  exact continuous_finsetSum Finset.univ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hprod)

lemma tracePsi_spectral {n : ℕ} (P : Mat n) (A : Mat n) (hA : A.IsSymm) (t : ℝ) :
    let hH := isHermitian_of_isSymm hA
    let U : Mat n := hH.eigenvectorUnitary
    tracePsi P A t =
      ∑ i : Fin (n + 1), (U.transpose * P * U) i i *
        Real.exp (2 * t * hH.eigenvalues i) * hH.eigenvalues i := by
  intro hH U
  obtain ⟨hUt, hU⟩ := orth_of_eigenvectorUnitary hH
  have hsp : A = U * Matrix.diagonal hH.eigenvalues * U.transpose := spectral_real hH
  have hexp : NormedSpace.exp ((2 * t) • A) =
      U * Matrix.diagonal (fun i => Real.exp (2 * t * hH.eigenvalues i)) * U.transpose := by
    have hsm : (2 * t) • A =
        U * Matrix.diagonal (fun i => 2 * t * hH.eigenvalues i) * U.transpose := by
      conv_lhs => rw [hsp]
      ext i j; simp [Matrix.mul_apply, Matrix.diagonal, Finset.mul_sum, mul_assoc, mul_left_comm]
    rw [hsm, exp_conj_orth U _ hU hUt, exp_diagonal_real]
  dsimp only [tracePsi]
  conv_lhs => arg 1; arg 2; rw [hsp]
  rw [hexp]
  have hprod : P * (U * Matrix.diagonal (fun i => Real.exp (2 * t * hH.eigenvalues i)) *
        U.transpose) * (U * Matrix.diagonal hH.eigenvalues * U.transpose) =
      (P * U) * (Matrix.diagonal (fun i => Real.exp (2 * t * hH.eigenvalues i) *
        hH.eigenvalues i) * U.transpose) := by
    have hmid : U.transpose * U = 1 := hUt
    calc P * (U * Matrix.diagonal (fun i => Real.exp (2 * t * hH.eigenvalues i)) * U.transpose) *
            (U * Matrix.diagonal hH.eigenvalues * U.transpose)
        = P * U * (Matrix.diagonal (fun i => Real.exp (2 * t * hH.eigenvalues i)) *
            ((U.transpose * U) * Matrix.diagonal hH.eigenvalues) * U.transpose) := by
              simp only [Matrix.mul_assoc]
      _ = (P * U) * (Matrix.diagonal (fun i => Real.exp (2 * t * hH.eigenvalues i) *
            hH.eigenvalues i) * U.transpose) := by
              rw [hmid, one_mul, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_comm]
  have hassoc : Matrix.diagonal (fun i => Real.exp (2 * t * hH.eigenvalues i) *
      hH.eigenvalues i) * U.transpose * (P * U) =
      Matrix.diagonal (fun i => Real.exp (2 * t * hH.eigenvalues i) * hH.eigenvalues i) *
        (U.transpose * P * U) := by simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_mul_comm]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, mul_assoc]

lemma orth_diag_pos {n : ℕ} {P : Mat n} (hP : P.PosDef) {U : Mat n}
    (hUt : U.transpose * U = 1) (i : Fin (n + 1)) :
    0 < (U.transpose * P * U) i i := by
  let v : Fin (n + 1) → ℝ := fun k => U k i
  have hv : v ≠ 0 := fun h0 => by
    have h1 : (U.transpose * U) i i = 1 := by rw [hUt, Matrix.one_apply_eq]
    have h2 : ∀ k, U k i = 0 := fun k => congr_fun h0 k
    simp [Matrix.mul_apply, h2] at h1
  have hpos : 0 < v ⬝ᵥ P.mulVec v := by
    simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 hv
  have heq : (U.transpose * P * U) i i = v ⬝ᵥ P.mulVec v := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, v,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rwa [heq]

lemma tracePsi_strictMono {n : ℕ} (P : SPD1 n) (A : UnitSphereP n) :
    StrictMono (tracePsi P.1 A.1) := by
  intro t₁ t₂ ht
  let hH := isHermitian_of_isSymm A.2.1.1
  let U : Mat n := hH.eigenvectorUnitary
  obtain ⟨hUt, _⟩ := orth_of_eigenvectorUnitary hH
  rw [tracePsi_spectral P.1 A.1 A.2.1.1 t₁, tracePsi_spectral P.1 A.1 A.2.1.1 t₂]
  have hc : ∀ i, 0 < (U.transpose * P.1 * U) i i := orth_diag_pos P.2.1 hUt
  have hterm_lt : ∀ i, hH.eigenvalues i ≠ 0 →
      (U.transpose * P.1 * U) i i * Real.exp (2 * t₁ * hH.eigenvalues i) * hH.eigenvalues i <
      (U.transpose * P.1 * U) i i * Real.exp (2 * t₂ * hH.eigenvalues i) * hH.eigenvalues i :=
    fun i hne => by
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have hexp : Real.exp (2 * t₂ * hH.eigenvalues i) < Real.exp (2 * t₁ * hH.eigenvalues i) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        exact mul_lt_mul_of_neg_right (mul_lt_mul_of_pos_left hexp (hc i)) hneg
      · have hexp : Real.exp (2 * t₁ * hH.eigenvalues i) < Real.exp (2 * t₂ * hH.eigenvalues i) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hexp (hc i)) hpos
  have hle : ∀ i, (U.transpose * P.1 * U) i i * Real.exp (2 * t₁ * hH.eigenvalues i) *
      hH.eigenvalues i ≤
      (U.transpose * P.1 * U) i i * Real.exp (2 * t₂ * hH.eigenvalues i) *
      hH.eigenvalues i := fun i =>
    if h0 : hH.eigenvalues i = 0 then by simp [h0] else (hterm_lt i h0).le
  have hex : ∃ i, hH.eigenvalues i ≠ 0 := by
    by_contra hall
    have h0 : hH.eigenvalues = 0 := funext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩
    apply unitSphereP_ne_zero A
    have hsp := spectral_real hH
    simp [h0] at hsp; exact hsp
  obtain ⟨i₀, hi₀⟩ := hex
  exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hterm_lt i₀ hi₀⟩

lemma tracePsi_large_pos {m : ℕ} (c lam : Fin m → ℝ) (hc : ∀ i, 0 < c i)
    (ip : Fin m) (hip : 0 < lam ip) :
    ∃ T : ℝ, 1 ≤ T ∧ 0 < ∑ i : Fin m, c i * Real.exp (2 * T * lam i) * lam i := by
  let B : ℝ := ∑ i : Fin m, c i * |lam i|
  let T : ℝ := max 1 ((B + 1) / (2 * (c ip * (lam ip) ^ 2)))
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 ≤ T := zero_le_one.trans hT1
  refine ⟨T, hT1, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ip)]
  have hrest : -B ≤ ∑ i ∈ Finset.univ.erase ip, c i * Real.exp (2 * T * lam i) * lam i := by
    have hsub : ∑ i ∈ Finset.univ.erase ip, c i * |lam i| ≤ B :=
      Finset.sum_le_univ_sum_of_nonneg fun i => mul_nonneg (hc i).le (abs_nonneg _)
    have hterm : -(∑ i ∈ Finset.univ.erase ip, c i * |lam i|) ≤
        ∑ i ∈ Finset.univ.erase ip, c i * Real.exp (2 * T * lam i) * lam i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : 0 ≤ lam i
      · exact (neg_nonpos.mpr (mul_nonneg (hc i).le (abs_nonneg _))).trans
          (mul_nonneg (mul_nonneg (hc i).le (Real.exp_pos _).le) hi)
      · have hneg : lam i < 0 := not_le.mp hi
        have hexp : Real.exp (2 * T * lam i) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        rw [abs_of_neg hneg]
        have := mul_le_mul_of_nonneg_left (show lam i ≤ Real.exp (2 * T * lam i) * lam i by
          nlinarith) (hc i).le
        linarith
    linarith
  have hmain : B + 1 ≤ c ip * Real.exp (2 * T * lam ip) * lam ip := by
    have hexp : 2 * T * lam ip ≤ Real.exp (2 * T * lam ip) := by
      linarith [Real.add_one_le_exp (2 * T * lam ip)]
    have hden : 0 < 2 * (c ip * (lam ip) ^ 2) :=
      mul_pos zero_lt_two (mul_pos (hc ip) (sq_pos_of_pos hip))
    have h1 : B + 1 ≤ T * (2 * (c ip * (lam ip) ^ 2)) :=
      (div_le_iff₀ hden).mp (le_max_right _ _)
    have h2 : c ip * (2 * T * lam ip) * lam ip ≤ c ip * Real.exp (2 * T * lam ip) * lam ip :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (hc ip).le) hip.le
    linarith [show T * (2 * (c ip * (lam ip) ^ 2)) = c ip * (2 * T * lam ip) * lam ip by ring]
  linarith

lemma tracePsi_exists_zero {n : ℕ} (P : SPD1 n) (A : UnitSphereP n) :
    ∃ t : ℝ, tracePsi P.1 A.1 t = 0 := by
  let hH := isHermitian_of_isSymm A.2.1.1
  let U : Mat n := hH.eigenvectorUnitary
  obtain ⟨hUt, _⟩ := orth_of_eigenvectorUnitary hH
  have hc : ∀ i, 0 < (U.transpose * P.1 * U) i i := orth_diag_pos P.2.1 hUt
  have hsum0 : ∑ i, hH.eigenvalues i = 0 := by
    have htr : A.1.trace = ∑ i, hH.eigenvalues i := by
      conv_lhs => rw [spectral_real hH]
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hUt, one_mul, Matrix.trace_diagonal]
    rw [← htr, A.2.1.2]
  have hex_ne : ∃ i, hH.eigenvalues i ≠ 0 := by
    by_contra hall
    have h0 : hH.eigenvalues = 0 := funext fun i => Classical.not_not.mp fun h => hall ⟨i, h⟩
    have hsp := spectral_real hH; simp [h0] at hsp; exact unitSphereP_ne_zero A hsp
  obtain ⟨i₀, hi₀⟩ := hex_ne
  have hex_pos : ∃ i, 0 < hH.eigenvalues i := by
    by_contra hno
    have hle : ∀ i, hH.eigenvalues i ≤ 0 := fun i => not_lt.mp fun h => hno ⟨i, h⟩
    have hlt : hH.eigenvalues i₀ < 0 := lt_of_le_of_ne (hle i₀) hi₀
    have : 0 < ∑ i, -hH.eigenvalues i :=
      Finset.sum_pos' (fun i _ => neg_nonneg.mpr (hle i))
        ⟨i₀, Finset.mem_univ i₀, neg_pos.mpr hlt⟩
    rw [Finset.sum_neg_distrib] at this; linarith
  have hex_neg : ∃ i, hH.eigenvalues i < 0 := by
    by_contra hno
    have hge : ∀ i, 0 ≤ hH.eigenvalues i := fun i => not_lt.mp fun h => hno ⟨i, h⟩
    have hgt : 0 < hH.eigenvalues i₀ := lt_of_le_of_ne (hge i₀) hi₀.symm
    have : 0 < ∑ i, hH.eigenvalues i :=
      Finset.sum_pos' (fun i _ => hge i) ⟨i₀, Finset.mem_univ i₀, hgt⟩
    linarith
  obtain ⟨ip, hip⟩ := hex_pos
  obtain ⟨im, him⟩ := hex_neg
  obtain ⟨T₂, hT₂, hpos⟩ := tracePsi_large_pos (fun i => (U.transpose * P.1 * U) i i)
    hH.eigenvalues hc ip hip
  obtain ⟨S, hS, hneg'⟩ := tracePsi_large_pos (fun i => (U.transpose * P.1 * U) i i)
    (fun i => -hH.eigenvalues i) hc im (neg_pos.mpr him)
  have hpos_tp : 0 < tracePsi P.1 A.1 T₂ := by
    rw [tracePsi_spectral P.1 A.1 A.2.1.1 T₂]; exact hpos
  have hneg_tm : tracePsi P.1 A.1 (-S) < 0 := by
    rw [tracePsi_spectral P.1 A.1 A.2.1.1 (-S)]
    have heq : (∑ i, (U.transpose * P.1 * U) i i *
        Real.exp (2 * S * -hH.eigenvalues i) * -hH.eigenvalues i) =
        -(∑ i, (U.transpose * P.1 * U) i i *
          Real.exp (2 * (-S) * hH.eigenvalues i) * hH.eigenvalues i) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [show 2 * S * -hH.eigenvalues i = 2 * (-S) * hH.eigenvalues i by ring]; ring
    linarith
  have hcont : Continuous (tracePsi P.1 A.1) :=
    continuous_tracePsi continuous_const continuous_const continuous_id
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc (by linarith : -S ≤ T₂)
    hcont.continuousOn ⟨hneg_tm.le, hpos_tp.le⟩
  exact ⟨t, ht⟩

noncomputable def tStar {n : ℕ} (P : SPD1 n) (A : UnitSphereP n) : ℝ :=
  Classical.choose (tracePsi_exists_zero P A)

lemma tStar_spec {n : ℕ} (P : SPD1 n) (A : UnitSphereP n) :
    tracePsi P.1 A.1 (tStar P A) = 0 :=
  Classical.choose_spec (tracePsi_exists_zero P A)

lemma tStar_eq_of_zero {n : ℕ} (P : SPD1 n) (A : UnitSphereP n) {t : ℝ}
    (ht : tracePsi P.1 A.1 t = 0) : t = tStar P A :=
  (tracePsi_strictMono P A).injective (ht.trans (tStar_spec P A).symm)

lemma continuous_tStar {n : ℕ} {X : Type} [TopologicalSpace X]
    {fP : X → SPD1 n} {fA : X → UnitSphereP n}
    (hfP : Continuous fP) (hfA : Continuous fA) :
    Continuous (fun x => tStar (fP x) (fA x)) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rw [ContinuousAt, tendsto_order]; refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hlo : tracePsi (fP x₀).1 (fA x₀).1 a < 0 := by
      rw [← tStar_spec (fP x₀) (fA x₀)]; exact tracePsi_strictMono (fP x₀) (fA x₀) ha
    have hc1 : Continuous (fun x : X => tracePsi (fP x).1 (fA x).1 a) :=
      continuous_tracePsi (continuous_subtype_val.comp hfP)
        (continuous_subtype_val.comp hfA) continuous_const
    refine Filter.mem_of_superset ((isOpen_lt hc1 continuous_const).mem_nhds hlo)
      fun x (hp : tracePsi (fP x).1 (fA x).1 a < 0) => ?_
    by_contra hge
    have := (tracePsi_strictMono (fP x) (fA x)).monotone (not_lt.mp hge)
    rw [tStar_spec] at this; linarith
  · have hhi : 0 < tracePsi (fP x₀).1 (fA x₀).1 b := by
      rw [← tStar_spec (fP x₀) (fA x₀)]; exact tracePsi_strictMono (fP x₀) (fA x₀) hb
    have hc2 : Continuous (fun x : X => tracePsi (fP x).1 (fA x).1 b) :=
      continuous_tracePsi (continuous_subtype_val.comp hfP)
        (continuous_subtype_val.comp hfA) continuous_const
    refine Filter.mem_of_superset ((isOpen_lt continuous_const hc2).mem_nhds hhi)
      fun x (hp : 0 < tracePsi (fP x).1 (fA x).1 b) => ?_
    by_contra hle
    have := (tracePsi_strictMono (fP x) (fA x)).monotone (not_lt.mp hle)
    rw [tStar_spec] at this; linarith

/-- Trace-minimization slice `Slice n` for oriented unit-speed geodesics in `𝕏_n`. -/
abbrev Slice (n : ℕ) : Type :=
  {p : Mat n × Mat n //
    p.1 ∈ cartanP n ∧ p.2 ∈ cartanP n ∧ killingForm n p.2 p.2 = 1 ∧
    (NormedSpace.exp ((2 : ℝ) • p.1) * p.2).trace = 0}

noncomputable def geodCurve {n : ℕ} (g : SL n) (A : Mat n) (hA : A ∈ cartanP n) :
    C(ℝ, SymSpace n) :=
  ⟨fun t => symCoset (g * expSL (t • A) (smul_mem_cartanP hA t)),
   continuous_coinduced_rng.comp (continuous_const.mul
     (continuous_induced_rng.mpr ((continuous_mat_exp (n + 1)).comp
       (continuous_mat_smul continuous_id continuous_const))))⟩

lemma geodCurve_isUnit {n : ℕ} (g : SL n) (A : Mat n) (hA : A ∈ cartanP n)
    (hk : killingForm n A A = 1) : IsUnitGeodesic (geodCurve g A hA) :=
  ⟨g, A, hA, hk, fun t => ⟨expSL (t • A) (smul_mem_cartanP hA t), rfl, rfl⟩⟩

noncomputable def sliceToUnit {n : ℕ} (p : Slice n) : UnitGeodesic n :=
  ⟨geodCurve (expSL p.1.1 p.2.1) p.1.2 p.2.2.1,
   geodCurve_isUnit (expSL p.1.1 p.2.1) p.1.2 p.2.2.1 p.2.2.2.1⟩

noncomputable def sliceToGeod {n : ℕ} (p : Slice n) : OrientedGeodesics n :=
  Quotient.mk (orientedGeodSetoid n) (sliceToUnit p)

lemma continuous_sliceToGeod (n : ℕ) : Continuous (sliceToGeod (n := n)) := by
  have hcur : Continuous (fun p : Slice n => (sliceToUnit p).1) := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have hg : Continuous (fun q : Slice n × ℝ => expSL q.1.1.1 q.1.2.1) :=
      continuous_induced_rng.mpr ((continuous_mat_exp (n + 1)).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))
    have he : Continuous (fun q : Slice n × ℝ =>
        expSL (q.2 • q.1.1.2) (smul_mem_cartanP q.1.2.2.1 q.2)) :=
      continuous_induced_rng.mpr ((continuous_mat_exp (n + 1)).comp
        (continuous_mat_smul continuous_snd
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))
    exact continuous_coinduced_rng.comp (hg.mul he)
  exact continuous_coinduced_rng.comp (Continuous.subtype_mk hcur _)

lemma orth_conj_cartanP {n : ℕ} {k A : Mat n} (hkt : k.transpose * k = 1)
    (hA : A ∈ cartanP n) : k * A * k.transpose ∈ cartanP n :=
  ⟨by simp [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose, hA.1.eq,
       Matrix.mul_assoc],
   by rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hkt, one_mul, hA.2]⟩

lemma orth_conj_killing {n : ℕ} {k A : Mat n} (hkt : k.transpose * k = 1) :
    killingForm n (k * A * k.transpose) (k * A * k.transpose) = killingForm n A A := by
  simp only [killingForm]
  congr 1
  have hmul : (k * A * k.transpose) * (k * A * k.transpose) = k * (A * A) * k.transpose := by
    calc (k * A * k.transpose) * (k * A * k.transpose)
        = k * (A * ((k.transpose * k) * A)) * k.transpose := by simp only [Matrix.mul_assoc]
      _ = k * (A * A) * k.transpose := by rw [hkt, one_mul]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hkt, one_mul]

lemma exp_two_smul {m : ℕ} (Y : Matrix (Fin m) (Fin m) ℝ) :
    NormedSpace.exp ((2 : ℝ) • Y) = NormedSpace.exp Y * NormedSpace.exp Y := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl Y), two_smul]

lemma sliceToGeod_injective (n : ℕ) : Function.Injective (sliceToGeod (n := n)) := by
  intro p₁ p₂ heq
  obtain ⟨s, hs⟩ := Quotient.exact heq
  have hmat : ∀ t : ℝ,
      NormedSpace.exp p₂.1.1 * NormedSpace.exp ((2 * t) • p₂.1.2) * NormedSpace.exp p₂.1.1 =
      NormedSpace.exp p₁.1.1 * NormedSpace.exp ((2 * (t + s)) • p₁.1.2) *
        NormedSpace.exp p₁.1.1 := fun t => by
    have ht := congr_arg (fun x => (cartanHomeo n x).1) (hs t)
    change ((expSL p₂.1.1 p₂.2.1 * expSL (t • p₂.1.2) _) : Mat n) *
        ((expSL p₂.1.1 p₂.2.1 * expSL (t • p₂.1.2) _) : Mat n).transpose =
      ((expSL p₁.1.1 p₁.2.1 * expSL ((t + s) • p₁.1.2) _) : Mat n) *
        ((expSL p₁.1.1 p₁.2.1 * expSL ((t + s) • p₁.1.2) _) : Mat n).transpose at ht
    simp only [Matrix.transpose_mul, expSL,
      (exp_isSymm p₂.2.1.1).eq, (exp_isSymm p₁.2.1.1).eq,
      (exp_isSymm (smul_mem_cartanP p₂.2.2.1 t).1).eq,
      (exp_isSymm (smul_mem_cartanP p₁.2.2.1 (t + s)).1).eq] at ht
    have hsq : ∀ (r : ℝ) (B : Mat n),
        NormedSpace.exp (r • B) * NormedSpace.exp (r • B) = NormedSpace.exp ((2 * r) • B) :=
      fun r B => by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, two_mul]
    simpa only [Matrix.mul_assoc, ← Matrix.mul_assoc (NormedSpace.exp (t • p₂.1.2)),
      ← Matrix.mul_assoc (NormedSpace.exp ((t + s) • p₁.1.2)), hsq] using ht
  let E₁ : Mat n := NormedSpace.exp p₁.1.1
  let E₂ : Mat n := NormedSpace.exp p₂.1.1
  let E₂i : Mat n := NormedSpace.exp (-p₂.1.1)
  have hE₂i : E₂i * E₂ = 1 ∧ E₂ * E₂i = 1 := by
    constructor
    · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl p₂.1.1).neg_left, neg_add_cancel,
        NormedSpace.exp_zero]
    · rw [← Matrix.exp_add_of_commute _ _ (Commute.refl p₂.1.1).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
  let g₁ : Mat n := E₁ * NormedSpace.exp (s • p₁.1.2)
  have hg₁t : g₁.transpose = NormedSpace.exp (s • p₁.1.2) * E₁ := by
    dsimp only [g₁, E₁]
    rw [Matrix.transpose_mul, (exp_isSymm p₁.2.1.1).eq,
      (exp_isSymm (smul_mem_cartanP p₁.2.2.1 s).1).eq]
  have h0 : E₂ * E₂ = g₁ * g₁.transpose := by
    have := hmat 0
    simp only [mul_zero, zero_smul, NormedSpace.exp_zero, mul_one, zero_add] at this
    rw [this, hg₁t]
    have : NormedSpace.exp (s • p₁.1.2) * NormedSpace.exp (s • p₁.1.2) =
        NormedSpace.exp ((2 * s) • p₁.1.2) := by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, two_mul]
    simp only [g₁, Matrix.mul_assoc]; rw [← Matrix.mul_assoc (NormedSpace.exp (s • p₁.1.2)), this]
  let k : Mat n := E₂i * g₁
  have hkt_eq : k.transpose = g₁.transpose * E₂i := by
    dsimp only [k, E₂i]
    rw [Matrix.transpose_mul, (exp_isSymm (show (-p₂.1.1).IsSymm by
      rw [Matrix.IsSymm, Matrix.transpose_neg, p₂.2.1.1.eq])).eq]
  have hkR : k * k.transpose = 1 := by
    rw [hkt_eq]; dsimp only [k]
    calc E₂i * g₁ * (g₁.transpose * E₂i)
        = E₂i * (g₁ * g₁.transpose) * E₂i := by simp only [Matrix.mul_assoc]
      _ = (E₂i * E₂) * (E₂ * E₂i) := by rw [← h0]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hE₂i.1, hE₂i.2, one_mul]
  have hkL : k.transpose * k = 1 := mul_eq_one_comm.mpr hkR
  have hhalf : NormedSpace.exp p₂.1.2 = k * NormedSpace.exp p₁.1.2 * k.transpose := by
    have hh := hmat (1 / 2)
    have h2h : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h2hs : ((2 * (1 / 2 + s)) : ℝ) • p₁.1.2 =
        s • p₁.1.2 + (p₁.1.2 + s • p₁.1.2) := by
      conv_rhs => arg 2; arg 1; rw [← one_smul ℝ p₁.1.2]
      rw [← add_smul, ← add_smul]; congr 1; ring
    have hcs : Commute (s • p₁.1.2) (p₁.1.2 + s • p₁.1.2) :=
      ((Commute.refl p₁.1.2).smul_left s).add_right
        (((Commute.refl p₁.1.2).smul_left s).smul_right s)
    rw [h2h, one_smul, h2hs, Matrix.exp_add_of_commute _ _ hcs,
      Matrix.exp_add_of_commute _ _ ((Commute.refl p₁.1.2).smul_right s)] at hh
    have hconj := congr_arg (fun M => E₂i * M * E₂i) hh
    calc NormedSpace.exp p₂.1.2
        = E₂i * (E₂ * NormedSpace.exp p₂.1.2 * E₂) * E₂i := by
            simp only [Matrix.mul_assoc, hE₂i.2, mul_one]
            rw [← Matrix.mul_assoc, hE₂i.1, one_mul]
      _ = E₂i * (E₁ * (NormedSpace.exp (s • p₁.1.2) *
            (NormedSpace.exp p₁.1.2 * NormedSpace.exp (s • p₁.1.2))) * E₁) * E₂i := hconj
      _ = k * NormedSpace.exp p₁.1.2 * k.transpose := by
            rw [hkt_eq, hg₁t]; simp only [k, g₁, Matrix.mul_assoc]
  rw [← exp_conj_orth k p₁.1.2 hkR hkL] at hhalf
  have hA2 : p₂.1.2 = k * p₁.1.2 * k.transpose :=
    exp_injective_on_isSymm p₂.2.2.1.1 (orth_conj_cartanP hkL p₁.2.2.1).1 hhalf
  have hpsi_s : tracePsi (NormedSpace.exp ((2 : ℝ) • p₁.1.1)) p₁.1.2 s = 0 := by
    have htr2 := p₂.2.2.2.2
    rw [exp_two_smul, hA2] at htr2
    have hgk : E₂ * k = g₁ := by
      dsimp only [k]; rw [← Matrix.mul_assoc, hE₂i.2, one_mul]
    have hrew : (E₂ * E₂ * (k * p₁.1.2 * k.transpose)).trace =
        (g₁.transpose * g₁ * p₁.1.2).trace := by
      calc (E₂ * E₂ * (k * p₁.1.2 * k.transpose)).trace
          = (k.transpose * (E₂ * E₂ * (k * p₁.1.2))).trace := by
              rw [Matrix.trace_mul_comm k.transpose]; simp only [Matrix.mul_assoc]
        _ = ((E₂ * k).transpose * (E₂ * k) * p₁.1.2).trace := by
              have hE₂t : E₂.transpose = E₂ := (exp_isSymm p₂.2.1.1).eq
              rw [Matrix.transpose_mul (M := E₂) (N := k), hE₂t]
              simp only [Matrix.mul_assoc]
        _ = (g₁.transpose * g₁ * p₁.1.2).trace := by rw [hgk]
    rw [hrew] at htr2
    have hrew2 : (g₁.transpose * g₁ * p₁.1.2).trace =
        tracePsi (NormedSpace.exp ((2 : ℝ) • p₁.1.1)) p₁.1.2 s := by
      have hcomm : NormedSpace.exp (s • p₁.1.2) * p₁.1.2 =
          p₁.1.2 * NormedSpace.exp (s • p₁.1.2) :=
        ((Commute.refl p₁.1.2).smul_left s).exp_left
      have hsq : NormedSpace.exp (s • p₁.1.2) * NormedSpace.exp (s • p₁.1.2) =
          NormedSpace.exp ((2 * s) • p₁.1.2) := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, two_mul]
      rw [hg₁t]; dsimp only [g₁, tracePsi]
      calc (NormedSpace.exp (s • p₁.1.2) * E₁ * (E₁ * NormedSpace.exp (s • p₁.1.2)) *
              p₁.1.2).trace
          = (E₁ * E₁ * (NormedSpace.exp (s • p₁.1.2) *
              (p₁.1.2 * NormedSpace.exp (s • p₁.1.2)))).trace := by
                simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (NormedSpace.exp (s • p₁.1.2))]
                simp only [Matrix.mul_assoc]
        _ = (NormedSpace.exp ((2 : ℝ) • p₁.1.1) * NormedSpace.exp ((2 * s) • p₁.1.2) *
              p₁.1.2).trace := by
                rw [← hcomm, ← Matrix.mul_assoc (NormedSpace.exp (s • p₁.1.2)), hsq,
                  ← exp_two_smul, Matrix.mul_assoc]
    rwa [← hrew2]
  let P₁ : SPD1 n := ⟨NormedSpace.exp ((2 : ℝ) • p₁.1.1),
    exp_posDef (smul_mem_cartanP p₁.2.1 2).1,
    (det_exp_of_isSymm (smul_mem_cartanP p₁.2.1 2).1).trans
      (by rw [(smul_mem_cartanP p₁.2.1 2).2, Real.exp_zero])⟩
  let A₁ : UnitSphereP n := ⟨p₁.1.2, p₁.2.2.1, p₁.2.2.2.1⟩
  have hpsi_0 : tracePsi P₁.1 A₁.1 0 = 0 := by
    simpa [tracePsi, NormedSpace.exp_zero] using p₁.2.2.2.2
  have hs0 : s = 0 := (tracePsi_strictMono P₁ A₁).injective (hpsi_s.trans hpsi_0.symm)
  subst hs0
  have hY : p₂.1.1 = p₁.1.1 := by
    have h2 : NormedSpace.exp ((2 : ℝ) • p₂.1.1) = NormedSpace.exp ((2 : ℝ) • p₁.1.1) := by
      rw [exp_two_smul, exp_two_smul]
      change E₂ * E₂ = E₁ * E₁
      rw [h0, hg₁t]; simp [g₁, zero_smul, NormedSpace.exp_zero]
    have h2' := exp_injective_on_isSymm (smul_mem_cartanP p₂.2.1 2).1
      (smul_mem_cartanP p₁.2.1 2).1 h2
    exact smul_right_injective (Mat n) two_ne_zero h2'
  have hk1 : k = 1 := by
    dsimp only [k, g₁, E₁, E₂i]
    simp only [zero_smul, NormedSpace.exp_zero, mul_one, ← hY]
    exact hE₂i.1
  rw [hk1, one_mul, Matrix.transpose_one, mul_one] at hA2
  exact Subtype.ext (Prod.ext hY.symm hA2.symm)

/-- Continuous recovery of `(Y, A') ∈ Slice n` from a unit-speed geodesic `γ : UnitGeodesic n`. -/
lemma unit_recover_A0 {n : ℕ} (γ : UnitGeodesic n) :
    let P₀ : SPD1 n := cartanHomeo n (γ.1 0)
    let P₁ : SPD1 n := cartanHomeo n (γ.1 (1 / 2))
    let h₀ : SL n := spd1Sqrt P₀
    let R : Mat n := ((h₀⁻¹ : SL n) : Mat n) * P₁.1 * ((h₀⁻¹ : SL n) : Mat n)
    ∃ hR : R.PosDef,
      symLog R hR ∈ cartanP n ∧
      killingForm n (symLog R hR) (symLog R hR) = 1 ∧
      ∀ t : ℝ, γ.1 t = symCoset (h₀ * expSL (t • symLog R hR)
        (smul_mem_cartanP ⟨symLog_isSymm hR, by
          have hdetR : R.det = 1 := by
            dsimp only [R]
            rw [Matrix.det_mul, Matrix.det_mul, P₁.2.2,
              Matrix.SpecialLinearGroup.det_coe, mul_one, mul_one]
          rw [trace_symLog hR, hdetR, Real.log_one]⟩ t)) := by
  intro P₀ P₁ h₀ R
  obtain ⟨g, X, hX, hkX, hγ⟩ := γ.2
  have hP₀ : P₀.1 = (g : Mat n) * (g : Mat n).transpose := by
    obtain ⟨e0, he0, ht0⟩ := hγ 0
    rw [zero_smul, NormedSpace.exp_zero] at he0
    have he1 : e0 = 1 := Subtype.ext he0
    simp only [P₀, ht0, he1, mul_one]; rfl
  let k₀ : Mat n := (((h₀⁻¹ * g : SL n) : Mat n))
  have hk₀t : k₀.transpose * k₀ = 1 := spd1Sqrt_inv_mul_orth P₀ g hP₀.symm
  have hk₀ : k₀ * k₀.transpose = 1 := mul_eq_one_comm.mpr hk₀t
  have hinv_sym : ((h₀⁻¹ : SL n) : Mat n).IsSymm := by
    have hcoe : ((h₀⁻¹ : SL n) : Mat n) = NormedSpace.exp (-((1 / 2 : ℝ) • symLog P₀.1 P₀.2.1)) :=
      expSL_inv_coe _ _
    rw [hcoe]
    exact exp_isSymm (by
      rw [Matrix.IsSymm, Matrix.transpose_neg, Matrix.transpose_smul, (symLog_isSymm P₀.2.1).eq])
  have hR_eq : R = NormedSpace.exp (k₀ * X * k₀.transpose) := by
    obtain ⟨e1, he1, ht1⟩ := hγ (1 / 2)
    have hP₁ : P₁.1 = (g : Mat n) * NormedSpace.exp X * (g : Mat n).transpose := by
      have : P₁.1 = ((g * e1 : SL n) : Mat n) * ((g * e1 : SL n) : Mat n).transpose := by
        simp only [P₁, ht1]; rfl
      rw [this, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, he1,
        (exp_isSymm (smul_mem_cartanP hX (1 / 2)).1).eq]
      have hsq : NormedSpace.exp ((1 / 2 : ℝ) • X) * NormedSpace.exp ((1 / 2 : ℝ) • X) =
          NormedSpace.exp X := by
        rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (NormedSpace.exp _), hsq]
    rw [exp_conj_orth k₀ X hk₀ hk₀t]
    dsimp only [R, k₀]
    rw [hP₁, Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, hinv_sym.eq]
    simp only [Matrix.mul_assoc]
  have hA₀c : k₀ * X * k₀.transpose ∈ cartanP n := orth_conj_cartanP hk₀t hX
  have hR : R.PosDef := hR_eq ▸ exp_posDef hA₀c.1
  have hlog : symLog R hR = k₀ * X * k₀.transpose :=
    exp_injective_on_isSymm (symLog_isSymm hR) hA₀c.1 ((exp_symLog hR).trans hR_eq)
  refine ⟨hR, hlog ▸ hA₀c, hlog ▸ (orth_conj_killing hk₀t).trans hkX, fun t => ?_⟩
  obtain ⟨et, het, htt⟩ := hγ t
  rw [htt]
  refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
  let kSL : SL n := h₀⁻¹ * g
  have hkSL_mem : kSL ∈ specialOrthogonal n := hk₀t
  have hconj_et : (h₀ * expSL (t • symLog R hR) (smul_mem_cartanP (hlog.symm ▸ hA₀c) t) : SL n) = g * et * kSL⁻¹ := by
    apply Subtype.ext
    have hki : ((kSL⁻¹ : SL n) : Mat n) = k₀.transpose :=
      (left_inv_eq_right_inv hk₀t (by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one])).symm
    have hg_eq : (g : Mat n) = (h₀ : Mat n) * k₀ := by
      change (g : Mat n) = (h₀ : Mat n) * ((h₀⁻¹ * g : SL n) : Mat n)
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
    change (h₀ : Mat n) * NormedSpace.exp (t • symLog R hR) =
      (g : Mat n) * (et : Mat n) * ((kSL⁻¹ : SL n) : Mat n)
    rw [hlog, smul_conj, exp_conj_orth k₀ (t • X) hk₀ hk₀t, het, hki, hg_eq]
    simp only [Matrix.mul_assoc]
  have hrel : (g * et)⁻¹ * (g * et * kSL⁻¹) = kSL⁻¹ := by group
  rw [hconj_et, hrel]
  exact (specialOrthogonal n).inv_mem hkSL_mem

noncomputable def unitToSlice {n : ℕ} (γ : UnitGeodesic n) : Slice n :=
  let P₀ : SPD1 n := cartanHomeo n (γ.1 0)
  let h₀ : SL n := spd1Sqrt P₀
  let recA := unit_recover_A0 γ
  let hR := Classical.choose recA
  let hspec := Classical.choose_spec recA
  let A₀ : UnitSphereP n := ⟨symLog _ hR, hspec.1, hspec.2.1⟩
  let t0 : ℝ := tStar P₀ A₀
  let g₁ : SL n := h₀ * expSL (t0 • A₀.1) (smul_mem_cartanP A₀.2.1 t0)
  let Pstar : SPD1 n := spd1OfSL g₁
  let Y : Mat n := (1 / 2 : ℝ) • symLog Pstar.1 Pstar.2.1
  let k : Mat n := (((spd1Sqrt Pstar)⁻¹ * g₁ : SL n) : Mat n)
  let A' : Mat n := k * A₀.1 * k.transpose
  have hkt : k.transpose * k = 1 := spd1Sqrt_inv_mul_orth Pstar g₁ rfl
  have hYc : Y ∈ cartanP n :=
    ⟨by simp [Y, Matrix.IsSymm, (symLog_isSymm Pstar.2.1).eq],
     by simp [Y, trace_symLog Pstar.2.1, Pstar.2.2]⟩
  ⟨(Y, A'), hYc, orth_conj_cartanP hkt A₀.2.1,
   (orth_conj_killing hkt).trans A₀.2.2,
   by
     have hexp2Y : NormedSpace.exp ((2 : ℝ) • Y) = Pstar.1 := by
       simp only [Y, smul_smul]; norm_num; exact exp_symLog Pstar.2.1
     have hhk : (spd1Sqrt Pstar : Mat n) * k = (g₁ : Mat n) := by
       dsimp only [k]; rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
     have hsymS : (spd1Sqrt Pstar : Mat n).IsSymm :=
       exp_isSymm (by simp [Matrix.IsSymm, (symLog_isSymm Pstar.2.1).eq])
     have hPeq : Pstar.1 = (spd1Sqrt Pstar : Mat n) * (spd1Sqrt Pstar : Mat n) := by
       have hms := spd1Sqrt_mul_self Pstar; rw [hsymS.eq] at hms; exact hms.symm
     have h1 : (NormedSpace.exp ((2 : ℝ) • Y) * A').trace =
         ((g₁ : Mat n).transpose * (g₁ : Mat n) * A₀.1).trace := by
       rw [hexp2Y, hPeq]; dsimp only [A']
       calc ((spd1Sqrt Pstar : Mat n) * (spd1Sqrt Pstar : Mat n) *
               (k * A₀.1 * k.transpose)).trace
           = (k.transpose * ((spd1Sqrt Pstar : Mat n) *
               ((spd1Sqrt Pstar : Mat n) * k) * A₀.1)).trace := by
                 rw [Matrix.trace_mul_comm k.transpose]; simp only [Matrix.mul_assoc]
         _ = ((g₁ : Mat n).transpose * (g₁ : Mat n) * A₀.1).trace := by
                 rw [← hhk, Matrix.transpose_mul, hsymS.eq]; simp only [Matrix.mul_assoc]
     rw [h1]
     have hh₀s : (h₀ : Mat n).IsSymm :=
       exp_isSymm (by simp [Matrix.IsSymm, (symLog_isSymm P₀.2.1).eq])
     have hh₀2 : (h₀ : Mat n) * (h₀ : Mat n) = P₀.1 := by
       have := spd1Sqrt_mul_self P₀; rwa [hh₀s.eq] at this
     have hcomm : NormedSpace.exp (t0 • A₀.1) * A₀.1 = A₀.1 * NormedSpace.exp (t0 • A₀.1) :=
       ((Commute.refl A₀.1).smul_left t0).exp_left
     have hsq : NormedSpace.exp (t0 • A₀.1) * NormedSpace.exp (t0 • A₀.1) =
         NormedSpace.exp ((2 * t0) • A₀.1) := by
       rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, two_mul]
     dsimp only [g₁]
     rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, hh₀s.eq]
     change ((NormedSpace.exp (t0 • A₀.1)).transpose * (h₀ : Mat n) *
       ((h₀ : Mat n) * NormedSpace.exp (t0 • A₀.1)) * A₀.1).trace = 0
     rw [(exp_isSymm (smul_mem_cartanP A₀.2.1 t0).1).eq]
     calc (NormedSpace.exp (t0 • A₀.1) * (h₀ : Mat n) *
             ((h₀ : Mat n) * NormedSpace.exp (t0 • A₀.1)) * A₀.1).trace
         = (((h₀ : Mat n) * (h₀ : Mat n)) * (NormedSpace.exp (t0 • A₀.1) *
             (A₀.1 * NormedSpace.exp (t0 • A₀.1)))).trace := by
               simp only [Matrix.mul_assoc]; rw [Matrix.trace_mul_comm (NormedSpace.exp (t0 • A₀.1))]
               simp only [Matrix.mul_assoc]
       _ = tracePsi P₀.1 A₀.1 t0 := by
               rw [hh₀2, ← hcomm, ← Matrix.mul_assoc (NormedSpace.exp (t0 • A₀.1)), hsq,
                 ← Matrix.mul_assoc]; rfl
       _ = 0 := tStar_spec P₀ A₀⟩

lemma sliceToGeod_unitToSlice {n : ℕ} (γ : UnitGeodesic n) :
    sliceToGeod (unitToSlice γ) = Quotient.mk (orientedGeodSetoid n) γ := by
  symm; apply Quotient.sound
  let P₀ : SPD1 n := cartanHomeo n (γ.1 0)
  let h₀ : SL n := spd1Sqrt P₀
  let recA := unit_recover_A0 γ
  let hR := Classical.choose recA
  let hspec := Classical.choose_spec recA
  let A₀ : UnitSphereP n := ⟨symLog _ hR, hspec.1, hspec.2.1⟩
  let t0 : ℝ := tStar P₀ A₀
  let g₁ : SL n := h₀ * expSL (t0 • A₀.1) (smul_mem_cartanP A₀.2.1 t0)
  let Pstar : SPD1 n := spd1OfSL g₁
  let kSL : SL n := (spd1Sqrt Pstar)⁻¹ * g₁
  have hkt : (kSL : Mat n).transpose * (kSL : Mat n) = 1 :=
    spd1Sqrt_inv_mul_orth Pstar g₁ rfl
  have hk : (kSL : Mat n) * (kSL : Mat n).transpose = 1 := mul_eq_one_comm.mpr hkt
  refine ⟨t0, fun t => ?_⟩
  rw [hspec.2.2 (t + t0)]
  change symCoset (spd1Sqrt Pstar * expSL (t • ((kSL : Mat n) * A₀.1 * (kSL : Mat n).transpose)) _) =
    symCoset (h₀ * expSL ((t + t0) • A₀.1) _)
  refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
  have hmul_exp : expSL ((t + t0) • A₀.1) (smul_mem_cartanP A₀.2.1 (t + t0)) =
      expSL (t0 • A₀.1) (smul_mem_cartanP A₀.2.1 t0) *
      expSL (t • A₀.1) (smul_mem_cartanP A₀.2.1 t) := Subtype.ext (by
    simp only [expSL, add_comm t t0, add_smul]
    exact Matrix.exp_add_of_commute _ _ (((Commute.refl A₀.1).smul_left t0).smul_right t))
  have hconj_gen : ∀ (S G K : SL n) (A : Mat n) (hA : A ∈ cartanP n)
      (hKt : (K : Mat n).transpose * (K : Mat n) = 1) (hG : G = S * K),
      S * expSL (t • ((K : Mat n) * A * (K : Mat n).transpose))
        (smul_mem_cartanP (orth_conj_cartanP hKt hA) t) =
      G * expSL (t • A) (smul_mem_cartanP hA t) * K⁻¹ :=
    fun S G K A hA hKt hG => Subtype.ext (by
      have hK : (K : Mat n) * (K : Mat n).transpose = 1 := mul_eq_one_comm.mpr hKt
      have hKi : ((K⁻¹ : SL n) : Mat n) = (K : Mat n).transpose :=
        (left_inv_eq_right_inv hKt (by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one])).symm
      change (S : Mat n) * NormedSpace.exp (t • ((K : Mat n) * A * (K : Mat n).transpose)) =
        (G : Mat n) * NormedSpace.exp (t • A) * ((K⁻¹ : SL n) : Mat n)
      have hGm : (G : Mat n) = (S : Mat n) * (K : Mat n) := by rw [hG]; rfl
      rw [smul_conj, exp_conj_orth (K : Mat n) (t • A) hK hKt, hGm, hKi]
      simp only [Matrix.mul_assoc])
  have hconj := hconj_gen (spd1Sqrt Pstar) g₁ kSL A₀.1 A₀.2.1 hkt (by dsimp only [kSL]; rw [mul_inv_cancel_left])
  rw [hmul_exp, ← mul_assoc h₀, hconj]
  have hrel : ∀ (u v : SL n), (u * v⁻¹)⁻¹ * u = v := fun u v => by
    rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
  change (g₁ * expSL (t • A₀.1) (smul_mem_cartanP A₀.2.1 t) * kSL⁻¹)⁻¹ *
    (g₁ * expSL (t • A₀.1) (smul_mem_cartanP A₀.2.1 t)) ∈ specialOrthogonal n
  rw [hrel]; exact hkt

lemma continuous_unitToSlice (n : ℕ) : Continuous (unitToSlice (n := n)) := by
  have hcP₀ : Continuous (fun γ : UnitGeodesic n => cartanHomeo n (γ.1 0)) :=
    (cartanHomeo n).continuous.comp
      ((continuous_eval_const (0 : ℝ)).comp continuous_subtype_val)
  have hcP₁ : Continuous (fun γ : UnitGeodesic n => cartanHomeo n (γ.1 (1 / 2))) :=
    (cartanHomeo n).continuous.comp
      ((continuous_eval_const (1 / 2 : ℝ)).comp continuous_subtype_val)
  have hch₀ : Continuous (fun γ : UnitGeodesic n => spd1Sqrt (cartanHomeo n (γ.1 0))) :=
    (continuous_spd1Sqrt n).comp hcP₀
  have hch₀i : Continuous (fun γ : UnitGeodesic n =>
      (((spd1Sqrt (cartanHomeo n (γ.1 0)))⁻¹ : SL n) : Mat n)) := by
    have heq : (fun γ : UnitGeodesic n =>
        (((spd1Sqrt (cartanHomeo n (γ.1 0)))⁻¹ : SL n) : Mat n)) =
        fun γ => NormedSpace.exp (-((1 / 2 : ℝ) •
          symLog (cartanHomeo n (γ.1 0)).1 (cartanHomeo n (γ.1 0)).2.1)) :=
      funext fun γ => expSL_inv_coe _ _
    rw [heq]
    exact continuous_mat_exp_comp ((continuous_mat_smul continuous_const
      (continuous_symLog_comp (continuous_subtype_val.comp hcP₀)
        fun γ => (cartanHomeo n (γ.1 0)).2.1)).neg)
  have hcA₀m : Continuous (fun γ : UnitGeodesic n =>
      symLog _ (Classical.choose (unit_recover_A0 γ))) :=
    continuous_symLog_comp ((hch₀i.mul (continuous_subtype_val.comp hcP₁)).mul hch₀i)
      fun γ => Classical.choose (unit_recover_A0 γ)
  have hcA₀ : Continuous (fun γ : UnitGeodesic n =>
      (⟨symLog _ (Classical.choose (unit_recover_A0 γ)),
        (Classical.choose_spec (unit_recover_A0 γ)).1,
        (Classical.choose_spec (unit_recover_A0 γ)).2.1⟩ : UnitSphereP n)) :=
    Continuous.subtype_mk hcA₀m _
  have hct0 : Continuous (fun γ : UnitGeodesic n =>
      tStar (cartanHomeo n (γ.1 0))
        ⟨symLog _ (Classical.choose (unit_recover_A0 γ)),
          (Classical.choose_spec (unit_recover_A0 γ)).1,
          (Classical.choose_spec (unit_recover_A0 γ)).2.1⟩) :=
    continuous_tStar hcP₀ hcA₀
  let g₁m : UnitGeodesic n → Mat n := fun γ =>
    (spd1Sqrt (cartanHomeo n (γ.1 0)) : Mat n) *
      NormedSpace.exp (tStar (cartanHomeo n (γ.1 0))
        ⟨symLog _ (Classical.choose (unit_recover_A0 γ)),
          (Classical.choose_spec (unit_recover_A0 γ)).1,
          (Classical.choose_spec (unit_recover_A0 γ)).2.1⟩ •
        symLog _ (Classical.choose (unit_recover_A0 γ)))
  have hmmul : ∀ {F G : UnitGeodesic n → Mat n}, Continuous F → Continuous G →
      Continuous (fun γ => F γ * G γ) := fun {F G} hF hG =>
    continuous_pi fun i => continuous_pi fun j => by
      show Continuous fun γ => ∑ k : Fin (n + 1), F γ i k * G γ k j
      exact continuous_finsetSum Finset.univ fun k _ =>
        ((continuous_apply k).comp ((continuous_apply i).comp hF)).mul
          ((continuous_apply j).comp ((continuous_apply k).comp hG))
  have hcg₁m : Continuous g₁m :=
    hmmul (continuous_induced_dom.comp hch₀)
      (continuous_mat_exp_comp (continuous_mat_smul hct0 hcA₀m))
  have hcPs : Continuous (fun γ : UnitGeodesic n =>
      spd1OfSL (spd1Sqrt (cartanHomeo n (γ.1 0)) *
        expSL (tStar (cartanHomeo n (γ.1 0))
          ⟨symLog _ (Classical.choose (unit_recover_A0 γ)),
            (Classical.choose_spec (unit_recover_A0 γ)).1,
            (Classical.choose_spec (unit_recover_A0 γ)).2.1⟩ •
          symLog _ (Classical.choose (unit_recover_A0 γ)))
          (smul_mem_cartanP (Classical.choose_spec (unit_recover_A0 γ)).1 _))) :=
    Continuous.subtype_mk (hmmul hcg₁m hcg₁m.matrix_transpose) _
  have hcY : Continuous (fun γ : UnitGeodesic n => (unitToSlice γ).1.1) :=
    continuous_mat_smul continuous_const (continuous_symLog_comp
      (continuous_subtype_val.comp hcPs) fun γ =>
        (spd1OfSL (spd1Sqrt (cartanHomeo n (γ.1 0)) *
          expSL (tStar (cartanHomeo n (γ.1 0))
            ⟨symLog _ (Classical.choose (unit_recover_A0 γ)),
              (Classical.choose_spec (unit_recover_A0 γ)).1,
              (Classical.choose_spec (unit_recover_A0 γ)).2.1⟩ •
            symLog _ (Classical.choose (unit_recover_A0 γ)))
            (smul_mem_cartanP (Classical.choose_spec (unit_recover_A0 γ)).1 _))).2.1)
  have hcPsi : Continuous (fun γ : UnitGeodesic n =>
      NormedSpace.exp (-((unitToSlice γ).1.1))) :=
    (continuous_mat_exp (n + 1)).comp hcY.neg
  have hck : Continuous (fun γ : UnitGeodesic n =>
      NormedSpace.exp (-((unitToSlice γ).1.1)) * g₁m γ) :=
    hcPsi.mul hcg₁m
  have hcA' : Continuous (fun γ : UnitGeodesic n => (unitToSlice γ).1.2) := by
    refine ((hck.mul hcA₀m).mul hck.matrix_transpose).congr fun γ => ?_
    have hinv_gen : ∀ (Q : SPD1 n) (G : SL n),
        NormedSpace.exp (-((1 / 2 : ℝ) • symLog Q.1 Q.2.1)) * (G : Mat n) =
          (((spd1Sqrt Q)⁻¹ * G : SL n) : Mat n) := fun Q G => by
      change _ = (((spd1Sqrt Q)⁻¹ : SL n) : Mat n) * (G : Mat n)
      rw [← expSL_inv_coe ((1 / 2 : ℝ) • symLog Q.1 Q.2.1)
        (smul_mem_cartanP ⟨symLog_isSymm Q.2.1,
          by rw [trace_symLog Q.2.1, Q.2.2, Real.log_one]⟩ (1 / 2))]
      rfl
    let hR := Classical.choose (unit_recover_A0 γ)
    let hsp := Classical.choose_spec (unit_recover_A0 γ)
    let g₁ : SL n := spd1Sqrt (cartanHomeo n (γ.1 0)) *
      expSL (tStar (cartanHomeo n (γ.1 0)) ⟨symLog _ hR, hsp.1, hsp.2.1⟩ • symLog _ hR)
        (smul_mem_cartanP hsp.1 _)
    have hkeq := hinv_gen (spd1OfSL g₁) g₁
    exact congr_arg₂ (fun A B => A * B) (congr_arg (fun K => K * symLog _ hR) hkeq)
      (congr_arg Matrix.transpose hkeq)
  exact Continuous.subtype_mk (Continuous.prodMk hcY hcA') _

noncomputable def sliceHomeo (n : ℕ) : Slice n ≃ₜ OrientedGeodesics n where
  toFun := sliceToGeod
  invFun := Quotient.lift unitToSlice fun a b hab =>
    sliceToGeod_injective n ((sliceToGeod_unitToSlice a).trans
      ((Quotient.sound hab).trans (sliceToGeod_unitToSlice b).symm))
  left_inv p := sliceToGeod_injective n (sliceToGeod_unitToSlice (sliceToUnit p))
  right_inv c := Quotient.inductionOn c fun γ => sliceToGeod_unitToSlice γ
  continuous_toFun := continuous_sliceToGeod n
  continuous_invFun := continuous_quot_lift _ (continuous_unitToSlice n)

instance instT2OrientedGeodesics (n : ℕ) : T2Space (OrientedGeodesics n) := by
  let f := (sliceHomeo n).symm
  have hsep : ∀ {x y : OrientedGeodesics n} (g : OrientedGeodesics n → ℝ),
      Continuous g → g x ≠ g y →
      ∃ u v : Set (OrientedGeodesics n), IsOpen u ∧ IsOpen v ∧ x ∈ u ∧ y ∈ v ∧ Disjoint u v :=
    fun {x y} g hg hne => by
      let d : ℝ := |g x - g y| / 2
      have hd0 : 0 < d := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      let u := Metric.ball (g x) d; let v := Metric.ball (g y) d
      have hu : IsOpen u := Metric.isOpen_ball; have hv : IsOpen v := Metric.isOpen_ball
      have hxu : g x ∈ u := Metric.mem_ball_self hd0; have hyv : g y ∈ v := Metric.mem_ball_self hd0
      have hd : Disjoint u v := Set.disjoint_left.mpr fun z hzu hzv => by
        have h1 : |z - g x| < d := Metric.mem_ball.mp hzu
        have h2 : |z - g y| < d := Metric.mem_ball.mp hzv
        have h3 : |g x - g y| ≤ |z - g x| + |z - g y| := by
          rw [abs_sub_comm z (g x)]; exact abs_sub_le (g x) z (g y)
        linarith [show 2 * d = |g x - g y| by dsimp [d]; ring]
      exact ⟨g ⁻¹' u, g ⁻¹' v, hu.preimage hg, hv.preimage hg, hxu, hyv, hd.preimage g⟩
  refine ⟨fun x y hxy => ?_⟩
  have hne : (f x).1 ≠ (f y).1 := fun h => hxy (f.injective (Subtype.ext h))
  by_cases h1 : (f x).1.1 ≠ (f y).1.1
  · have ⟨i, j, hij⟩ : ∃ i j, (f x).1.1 i j ≠ (f y).1.1 i j := by
      by_contra hall; exact h1 (Matrix.ext fun i j => Classical.not_not.mp fun h => hall ⟨i, j, h⟩)
    exact hsep (fun z => (f z).1.1 i j)
      (by
        have hfc : Continuous (fun z : OrientedGeodesics n => (f z).1.1) :=
          continuous_fst.comp (continuous_subtype_val.comp f.continuous)
        exact (continuous_apply j).comp ((continuous_apply i).comp hfc)) hij
  · have h2 : (f x).1.2 ≠ (f y).1.2 := fun h => hne (Prod.ext (Classical.not_not.mp h1) h)
    have ⟨i, j, hij⟩ : ∃ i j, (f x).1.2 i j ≠ (f y).1.2 i j := by
      by_contra hall; exact h2 (Matrix.ext fun i j => Classical.not_not.mp fun h => hall ⟨i, j, h⟩)
    exact hsep (fun z => (f z).1.2 i j)
      (by
        have hfc : Continuous (fun z : OrientedGeodesics n => (f z).1.2) :=
          continuous_snd.comp (continuous_subtype_val.comp f.continuous)
        exact (continuous_apply j).comp ((continuous_apply i).comp hfc)) hij

instance instT1SingularGeodesics (n : ℕ) : T1Space (SingularGeodesics n) :=
  ⟨fun s => by
    have : ({s} : Set (SingularGeodesics n)) = {t | t.1 = s.1} := by
      ext t; simp [Subtype.ext_iff]
    rw [this]; exact isClosed_eq continuous_subtype_val continuous_const⟩

/-! #### Eberlein Regularity Criterion and Non-Homogeneity of `SingularGeodesics 3` -/

lemma geodSmul_mk {n : ℕ} (g h : SL n) (A : Mat n) (hA : A ∈ cartanP n)
    (hk : killingForm n A A = 1) :
    geodSmul g (Quotient.mk (orientedGeodSetoid n)
      ⟨geodCurve h A hA, geodCurve_isUnit h A hA hk⟩) =
    Quotient.mk (orientedGeodSetoid n)
      ⟨geodCurve (g * h) A hA, geodCurve_isUnit (g * h) A hA hk⟩ := by
  apply Quotient.sound
  exact ⟨0, fun t => by simp [smulCurve, geodCurve, symCoset, mul_assoc]⟩

lemma isMaximalFlat_smul {n : ℕ} (g : SL n) (F : Set (SymSpace n)) :
    IsMaximalFlat n ((fun x : SymSpace n => g • x) '' F) ↔ IsMaximalFlat n F := by
  have himg : ∀ (k : SL n) {G : Set (SymSpace n)}, IsMaximalFlat n G →
      IsMaximalFlat n ((fun x : SymSpace n => k • x) '' G) := fun k {G} hG => by
    obtain ⟨h, a, haP, haC, haR, rfl⟩ := hG
    refine ⟨k * h, a, haP, haC, haR, ?_⟩
    ext x; constructor
    · rintro ⟨_, ⟨X, hXa, e, he, rfl⟩, rfl⟩
      exact ⟨X, hXa, e, he, by simp [symCoset, mul_assoc]⟩
    · rintro ⟨X, hXa, e, he, rfl⟩
      exact ⟨symCoset (h * e), ⟨X, hXa, e, he, rfl⟩, by simp [symCoset, mul_assoc]⟩
  refine ⟨fun h => ?_, himg g⟩
  have h' := himg g⁻¹ h
  have hcomp : (fun x : SymSpace n => g⁻¹ • x) '' ((fun x : SymSpace n => g • x) '' F) = F := by
    ext x; simp [inv_smul_smul]
  rwa [hcomp] at h'

lemma isRegularGeodesic_geodSmul {n : ℕ} (g : SL n) (c : OrientedGeodesics n) :
    IsRegularGeodesic (geodSmul g c) ↔ IsRegularGeodesic c := by
  have hcont : ∀ (k : SL n) (d : OrientedGeodesics n) (F : Set (SymSpace n)),
      GeodContainedIn d F →
      GeodContainedIn (geodSmul k d) ((fun x : SymSpace n => k • x) '' F) := by
    intro k d F hd
    refine Quotient.inductionOn d (fun γ hd γ' hγ' => ?_) hd
    obtain ⟨s, hs⟩ := Quotient.exact hγ'.symm
    rintro _ ⟨t, rfl⟩
    rw [hs t]
    exact ⟨γ.1 (t + s), hd γ rfl ⟨t + s, rfl⟩, rfl⟩
  have hsmul_inv : ∀ (k : SL n) (d : OrientedGeodesics n),
      geodSmul k⁻¹ (geodSmul k d) = d := fun k d =>
    Quotient.inductionOn d fun γ => Quotient.sound ⟨0, fun t => by simp [smulCurve]⟩
  have hfwd : ∀ (k : SL n) (d : OrientedGeodesics n),
      IsRegularGeodesic d → IsRegularGeodesic (geodSmul k d) := fun k d ⟨F, ⟨hFm, hFc⟩, hFu⟩ => by
    refine ⟨(fun x => k • x) '' F, ⟨(isMaximalFlat_smul k F).mpr hFm, hcont k d F hFc⟩, ?_⟩
    intro G ⟨hGm, hGc⟩
    have hpre : (fun x => k⁻¹ • x) '' G = F := hFu _ ⟨(isMaximalFlat_smul k⁻¹ G).mpr hGm, by
      have := hcont k⁻¹ (geodSmul k d) G hGc; rwa [hsmul_inv] at this⟩
    rw [← hpre]; ext x; simp [smul_inv_smul]
  exact ⟨fun h => by have := hfwd g⁻¹ _ h; rwa [hsmul_inv] at this, hfwd g c⟩

/-- Every real symmetric `(n + 1) × (n + 1)` matrix (`n ≥ 1`) is `SO(n + 1)`-conjugate to its
eigenvalue diagonal matrix `Matrix.diagonal hH.eigenvalues`. -/
lemma exists_SO_diag {n : ℕ} (_hn : 1 ≤ n) (A : Mat n) (hA : A.IsSymm) :
    let hH := isHermitian_of_isSymm hA
    ∃ k : SL n, k ∈ specialOrthogonal n ∧
      (k : Mat n) * Matrix.diagonal hH.eigenvalues * (k : Mat n).transpose = A := by
  intro hH
  let U : Mat n := hH.eigenvectorUnitary
  obtain ⟨hUt, hU⟩ := orth_of_eigenvectorUnitary hH
  have hsp : A = U * Matrix.diagonal hH.eigenvalues * U.transpose := spectral_real hH
  have hdet_sq : U.det ^ 2 = 1 := by
    calc U.det ^ 2 = U.transpose.det * U.det := by rw [sq, Matrix.det_transpose]
      _ = (U.transpose * U).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [hUt, Matrix.det_one]
  rcases sq_eq_one_iff.mp hdet_sq with hd1 | hdm1
  · exact ⟨⟨U, hd1⟩, hUt, hsp.symm⟩
  · -- Flip sign of column 0 of U using diag(-1, 1, ..., 1)
    let J : Mat n := Matrix.diagonal fun i : Fin (n + 1) => if i = 0 then (-1 : ℝ) else 1
    have hJt : J.transpose = J := Matrix.diagonal_transpose _
    have hJ2 : J * J = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hi : i = 0 <;> simp [Matrix.diagonal, Matrix.one_apply, hi]
    have hdetJ : J.det = -1 := by
      rw [Matrix.det_diagonal, Fin.prod_univ_succ]; simp
    have hdetUJ : (U * J).det = 1 := by rw [Matrix.det_mul, hdm1, hdetJ]; ring
    have hUJt : (U * J).transpose * (U * J) = 1 := by
      rw [Matrix.transpose_mul, hJt, Matrix.mul_assoc, ← Matrix.mul_assoc U.transpose, hUt,
        one_mul, hJ2]
    have hJD : J * Matrix.diagonal hH.eigenvalues * J = Matrix.diagonal hH.eigenvalues := by
      simp only [J, Matrix.diagonal_mul_diagonal]
      congr 1; funext i; by_cases hi : i = 0 <;> simp [hi]
    refine ⟨⟨U * J, hdetUJ⟩, hUJt, ?_⟩
    change U * J * Matrix.diagonal hH.eigenvalues * (U * J).transpose = A
    rw [Matrix.transpose_mul, hJt]
    calc U * J * Matrix.diagonal hH.eigenvalues * (J * U.transpose)
        = U * (J * Matrix.diagonal hH.eigenvalues * J) * U.transpose := by
            simp only [Matrix.mul_assoc]
      _ = A := by rw [hJD, ← hsp]

/-- Diagonal traceless matrices form an `n`-dimensional abelian subspace of `cartanP n`. -/
def diagCartanSub (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {X | (∀ i j, i ≠ j → X i j = 0) ∧ X.trace = 0}
  zero_mem' := ⟨fun _ _ _ => rfl, Matrix.trace_zero _ _⟩
  add_mem' {X Y} hX hY :=
    ⟨fun i j hij => by simp [hX.1 i j hij, hY.1 i j hij], by simp [hX.2, hY.2]⟩
  smul_mem' c {X} hX :=
    ⟨fun i j hij => by simp [hX.1 i j hij], by simp [hX.2]⟩

lemma diagCartanSub_eq_diagonal {n : ℕ} {X : Mat n} (hX : X ∈ diagCartanSub n) :
    X = Matrix.diagonal (Matrix.diag X) := by
  ext i j; by_cases h : i = j
  · subst h; simp
  · simp [Matrix.diagonal, h, hX.1 i j h]

lemma diagCartanSub_subset {n : ℕ} : (diagCartanSub n : Set (Mat n)) ⊆ cartanP n := fun X hX =>
  ⟨by rw [diagCartanSub_eq_diagonal hX]; exact Matrix.diagonal_transpose _, hX.2⟩

lemma diagCartanSub_comm {n : ℕ} :
    ∀ X ∈ diagCartanSub n, ∀ Y ∈ diagCartanSub n, X * Y = Y * X := fun X hX Y hY => by
  rw [diagCartanSub_eq_diagonal hX, diagCartanSub_eq_diagonal hY,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; exact mul_comm _ _

lemma finrank_diagCartanSub (n : ℕ) : Module.finrank ℝ (diagCartanSub n) = n := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] diagCartanSub n :=
    { toFun := fun v =>
        ⟨Matrix.diagonal (Fin.snoc v (-(∑ i : Fin n, v i))),
         fun i j hij => by simp [Matrix.diagonal, hij],
         by rw [Matrix.trace_diagonal, Fin.sum_univ_castSucc]; simp⟩
      map_add' := fun u v => Subtype.ext (by
        ext i j; by_cases h : i = j
        · subst h; rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
          · simp
          · simp [Finset.sum_add_distrib, add_comm]
        · simp [Matrix.diagonal, h])
      map_smul' := fun c v => Subtype.ext (by
        ext i j; by_cases h : i = j
        · subst h; rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
          · simp
          · simp [Finset.mul_sum]
        · simp [Matrix.diagonal, h])
      invFun := fun X k => X.1 k.castSucc k.castSucc
      left_inv := fun v => funext fun k => by simp
      right_inv := fun X => Subtype.ext (by
        ext i j; by_cases h : i = j
        · subst h; rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
          · simp
          · simp only [Matrix.diagonal_apply_eq, Fin.snoc_last]
            have htr := X.2.2
            simp only [Matrix.trace, Matrix.diag] at htr
            rw [Fin.sum_univ_castSucc] at htr; linarith
        · simp [Matrix.diagonal, h, X.2.1 i j h]) }
  rw [e.symm.finrank_eq, Module.finrank_fin_fun]

noncomputable def flatSet {n : ℕ} (g : SL n) (a : Submodule ℝ (Mat n)) : Set (SymSpace n) :=
  {x | ∃ X ∈ a, ∃ e : SL n, (e : Mat n) = NormedSpace.exp X ∧ x = symCoset (g * e)}

lemma mem_flatSet_one_iff {n : ℕ} {a : Submodule ℝ (Mat n)} (ha : (a : Set (Mat n)) ⊆ cartanP n)
    {Y : Mat n} (hY : Y ∈ cartanP n) :
    symCoset (expSL Y hY) ∈ flatSet 1 a ↔ Y ∈ a := by
  constructor
  · rintro ⟨X, hXa, e, he, heq⟩
    have h1 := congr_arg (fun x => (cartanHomeo n x).1) heq
    simp only [one_mul] at h1
    change (expSL Y hY : Mat n) * (expSL Y hY : Mat n).transpose =
      (e : Mat n) * (e : Mat n).transpose at h1
    simp only [expSL, he, (exp_isSymm hY.1).eq, (exp_isSymm (ha hXa).1).eq,
      ← exp_two_smul] at h1
    have h2 := exp_injective_on_isSymm (smul_mem_cartanP hY 2).1 (smul_mem_cartanP (ha hXa) 2).1 h1
    have hYX : Y = X := smul_right_injective (Mat n) two_ne_zero h2
    rwa [hYX]
  · intro hYa
    exact ⟨Y, hYa, expSL Y hY, rfl, by simp⟩

lemma flat_through_origin_reduce {n : ℕ} {F : Set (SymSpace n)} (hF : IsMaximalFlat n F)
    (h0 : symCoset (1 : SL n) ∈ F) :
    ∃ a : Submodule ℝ (Mat n),
      (a : Set (Mat n)) ⊆ cartanP n ∧
      (∀ X ∈ a, ∀ Y ∈ a, X * Y = Y * X) ∧
      Module.finrank ℝ a = n ∧
      F = flatSet 1 a := by
  obtain ⟨g, a₀, haP, haC, haR, rfl⟩ := hF
  obtain ⟨X₀, hX₀, e₀, he₀, h1eq⟩ := h0
  have hk_mem : g * e₀ ∈ specialOrthogonal n := by
    have := QuotientGroup.eq.mp h1eq
    simpa using this
  let k : Mat n := ((g * e₀ : SL n) : Mat n)
  have hkt : k.transpose * k = 1 := hk_mem
  have hk : k * k.transpose = 1 := mul_eq_one_comm.mpr hkt
  let conjL : Mat n ≃ₗ[ℝ] Mat n :=
    { toFun := fun X => k * X * k.transpose
      map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => (smul_conj c k X k.transpose).symm
      invFun := fun Y => k.transpose * Y * k
      left_inv := fun X => by
        calc k.transpose * (k * X * k.transpose) * k
            = (k.transpose * k) * X * (k.transpose * k) := by simp only [Matrix.mul_assoc]
          _ = X := by rw [hkt, one_mul, mul_one]
      right_inv := fun Y => by
        calc k * (k.transpose * Y * k) * k.transpose
            = (k * k.transpose) * Y * (k * k.transpose) := by simp only [Matrix.mul_assoc]
          _ = Y := by rw [hk, one_mul, mul_one] }
  let a : Submodule ℝ (Mat n) := a₀.map conjL.toLinearMap
  have haP' : (a : Set (Mat n)) ⊆ cartanP n := by
    rintro _ ⟨X, hX, rfl⟩; exact orth_conj_cartanP hkt (haP hX)
  have haC' : ∀ X ∈ a, ∀ Y ∈ a, X * Y = Y * X := by
    rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
    change (k * X * k.transpose) * (k * Y * k.transpose) =
      (k * Y * k.transpose) * (k * X * k.transpose)
    have hmul : ∀ A B : Mat n,
        (k * A * k.transpose) * (k * B * k.transpose) = k * (A * B) * k.transpose := fun A B => by
      calc (k * A * k.transpose) * (k * B * k.transpose)
          = k * (A * ((k.transpose * k) * B)) * k.transpose := by simp only [Matrix.mul_assoc]
        _ = k * (A * B) * k.transpose := by rw [hkt, one_mul]
    rw [hmul, hmul, haC X hX Y hY]
  have haR' : Module.finrank ℝ a = n := by
    rw [(a₀.equivMapOfInjective conjL.toLinearMap conjL.injective).symm.finrank_eq, haR]
  have hcoset : ∀ (X : Mat n) (hXa : X ∈ a₀),
      symCoset (g * expSL X (haP hXa)) =
      symCoset (1 * expSL (conjL (X - X₀)) (haP' ⟨X - X₀, a₀.sub_mem hXa hX₀, rfl⟩)) := by
    intro X hXa
    have he₀_eq : e₀ = expSL X₀ (haP hX₀) := Subtype.ext he₀
    have hexp_split : expSL X (haP hXa) =
        e₀ * expSL (X - X₀) (haP (a₀.sub_mem hXa hX₀)) := Subtype.ext (by
      rw [he₀_eq, Matrix.SpecialLinearGroup.coe_mul]
      change NormedSpace.exp X = NormedSpace.exp X₀ * NormedSpace.exp (X - X₀)
      have hcomm : Commute X₀ (X - X₀) := by
        change X₀ * (X - X₀) = (X - X₀) * X₀
        simp [Matrix.mul_sub, Matrix.sub_mul, haC X₀ hX₀ X hXa]
      rw [← Matrix.exp_add_of_commute _ _ hcomm, add_sub_cancel])
    have hconj_e : (g * e₀) * expSL (X - X₀) (haP (a₀.sub_mem hXa hX₀)) * (g * e₀)⁻¹ =
        expSL (conjL (X - X₀)) (haP' ⟨X - X₀, a₀.sub_mem hXa hX₀, rfl⟩) := Subtype.ext (by
      have hki : (((g * e₀)⁻¹ : SL n) : Mat n) = k.transpose :=
        (left_inv_eq_right_inv hkt (by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one])).symm
      simp only [Matrix.SpecialLinearGroup.coe_mul, expSL, hki, conjL, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      exact (exp_conj_orth k (X - X₀) hk hkt).symm)
    rw [hexp_split, ← mul_assoc g e₀, one_mul, ← hconj_e]
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
    have hgrp : (g * e₀ * expSL (X - X₀) (haP (a₀.sub_mem hXa hX₀)))⁻¹ *
        (g * e₀ * expSL (X - X₀) (haP (a₀.sub_mem hXa hX₀)) * (g * e₀)⁻¹) = (g * e₀)⁻¹ := by
      group
    rw [hgrp]; exact (specialOrthogonal n).inv_mem hk_mem
  refine ⟨a, haP', haC', haR', ?_⟩
  ext x; constructor
  · rintro ⟨X, hXa, e, he, rfl⟩
    have hee : e = expSL X (haP hXa) := Subtype.ext he
    rw [hee, hcoset X hXa]
    exact ⟨conjL (X - X₀), ⟨X - X₀, a₀.sub_mem hXa hX₀, rfl⟩, _, rfl, rfl⟩
  · rintro ⟨_, ⟨Y, hYa, rfl⟩, e, he, rfl⟩
    have hee : e = expSL (conjL Y) (haP' ⟨Y, hYa, rfl⟩) := Subtype.ext he
    have hsub : Y + X₀ - X₀ = Y := add_sub_cancel_right Y X₀
    refine ⟨Y + X₀, a₀.add_mem hYa hX₀, expSL (Y + X₀) (haP (a₀.add_mem hYa hX₀)), rfl, ?_⟩
    rw [hee, hcoset (Y + X₀) (a₀.add_mem hYa hX₀)]
    simp only [hsub]

lemma isRegularGeodesic_diag_iff {n : ℕ} (_hn : 1 ≤ n) (d : Fin (n + 1) → ℝ)
    (hd : Matrix.diagonal d ∈ cartanP n)
    (hk : killingForm n (Matrix.diagonal d) (Matrix.diagonal d) = 1) :
    IsRegularGeodesic (Quotient.mk (orientedGeodSetoid n)
      ⟨geodCurve 1 (Matrix.diagonal d) hd, geodCurve_isUnit 1 (Matrix.diagonal d) hd hk⟩) ↔
    Function.Injective d := by
  let c := Quotient.mk (orientedGeodSetoid n)
    ⟨geodCurve 1 (Matrix.diagonal d) hd, geodCurve_isUnit 1 (Matrix.diagonal d) hd hk⟩
  have hdiag_mem : Matrix.diagonal d ∈ diagCartanSub n :=
    ⟨fun i j hij => by simp [Matrix.diagonal, hij], hd.2⟩
  have hF₀_flat : IsMaximalFlat n (flatSet 1 (diagCartanSub n)) :=
    ⟨1, diagCartanSub n, diagCartanSub_subset, diagCartanSub_comm, finrank_diagCartanSub n, rfl⟩
  have hF₀_cont : GeodContainedIn c (flatSet 1 (diagCartanSub n)) := by
    rintro γ hγ _ ⟨t, rfl⟩
    obtain ⟨s, hs⟩ := Quotient.exact hγ.symm
    rw [hs t]
    exact ⟨(t + s) • Matrix.diagonal d, (diagCartanSub n).smul_mem (t + s) hdiag_mem,
      expSL ((t + s) • Matrix.diagonal d) (smul_mem_cartanP hd (t + s)), rfl, rfl⟩
  constructor
  · rintro ⟨F, _, hFu⟩
    by_contra hnotinj
    have hex : ∃ i j : Fin (n + 1), i ≠ j ∧ d i = d j := by
      by_contra hall
      exact hnotinj fun i j hij => Classical.not_not.mp fun hne => hall ⟨i, j, hne, hij⟩
    obtain ⟨i, j, hij, hdij⟩ := hex
    -- Orthogonal rotation by π/4 in the (i, j)-plane, identity elsewhere
    let r : ℝ := 1 / Real.sqrt 2
    have hr2 : r ^ 2 + r ^ 2 = 1 := by
      dsimp [r]; rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num
    let R : Mat n := fun a b =>
      if a = i ∧ b = i then r
      else if a = i ∧ b = j then -r
      else if a = j ∧ b = i then r
      else if a = j ∧ b = j then r
      else if a = b then 1 else 0
    have hRtR : R.transpose * R = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply]
      by_cases ha : a = i
      · subst ha
        by_cases hb : b = a
        · rw [hb]
          have hpair : ∑ x : Fin (n + 1), R x a * R x a = R a a * R a a + R j a * R j a := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
            have hz : ∑ x ∈ (Finset.univ.erase a).erase j, R x a * R x a = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hx1 : x ≠ j := (Finset.mem_erase.mp hx).1
                have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                simp [R, hx1, hx2]
            rw [hz, add_zero]
          rw [hpair]; simp only [R, hij, hij.symm, and_self, false_and, ↓reduceIte]
          linarith [hr2]
        · by_cases hbj : b = j
          · subst hbj
            have hpair : ∑ x : Fin (n + 1), R x a * R x b = R a a * R a b + R b a * R b b := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ b⟩)]
              have hz : ∑ x ∈ (Finset.univ.erase a).erase b, R x a * R x b = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  have hx1 : x ≠ b := (Finset.mem_erase.mp hx).1
                  have hx2 : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                  simp [R, hx1, hx2]
              rw [hz, add_zero]
            rw [hpair]; simp only [R, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte]
            ring
          · simp only [Ne.symm hb, ↓reduceIte]
            exact Finset.sum_eq_zero fun x _ => by
              by_cases hxi : x = a
              · subst hxi; simp [R, hb, hbj, Ne.symm hb]
              · by_cases hxj : x = j
                · subst hxj; simp [R, hxi, hb, hbj, Ne.symm hbj]
                · simp [R, hxi, hxj]
      · by_cases haj : a = j
        · rw [haj]
          by_cases hb : b = i
          · rw [hb]
            have hpair : ∑ x : Fin (n + 1), R x j * R x i = R i j * R i i + R j j * R j i := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
              have hz : ∑ x ∈ (Finset.univ.erase i).erase j, R x j * R x i = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  have hx1 : x ≠ j := (Finset.mem_erase.mp hx).1
                  have hx2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                  simp [R, hx1, hx2]
              rw [hz, add_zero]
            rw [hpair]; simp only [R, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte]
            ring
          · by_cases hbj : b = j
            · rw [hbj]
              have hpair : ∑ x : Fin (n + 1), R x j * R x j = R i j * R i j + R j j * R j j := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
                  ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
                have hz : ∑ x ∈ (Finset.univ.erase i).erase j, R x j * R x j = 0 :=
                  Finset.sum_eq_zero fun x hx => by
                    have hx1 : x ≠ j := (Finset.mem_erase.mp hx).1
                    have hx2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                    simp [R, hx1, hx2]
                rw [hz, add_zero]
              rw [hpair]; simp only [R, hij.symm, and_self, and_false, false_and, ↓reduceIte]
              linarith [hr2]
            · simp only [Ne.symm hbj, ↓reduceIte]
              exact Finset.sum_eq_zero fun x _ => by
                by_cases hxi : x = i
                · subst hxi; simp [R, hb, hbj, Ne.symm hb]
                · by_cases hxj : x = j
                  · subst hxj; simp [R, hxi, hb, hbj, Ne.symm hbj]
                  · simp [R, hxi, hxj]
        · rw [Finset.sum_eq_single a]
          · simp [R, ha, haj]
          · intro x _ hxa; simp [R, ha, haj, hxa]
          · intro h; exact absurd (Finset.mem_univ a) h
    have hRRt : R * R.transpose = 1 := mul_eq_one_comm.mpr hRtR
    let conjR : Mat n ≃ₗ[ℝ] Mat n :=
      { toFun := fun X => R * X * R.transpose
        map_add' := fun X Y => by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun s X => (smul_conj s R X R.transpose).symm
        invFun := fun Y => R.transpose * Y * R
        left_inv := fun X => by
          calc R.transpose * (R * X * R.transpose) * R
              = (R.transpose * R) * X * (R.transpose * R) := by simp only [Matrix.mul_assoc]
            _ = X := by rw [hRtR, one_mul, mul_one]
        right_inv := fun Y => by
          calc R * (R.transpose * Y * R) * R.transpose
              = (R * R.transpose) * Y * (R * R.transpose) := by simp only [Matrix.mul_assoc]
            _ = Y := by rw [hRRt, one_mul, mul_one] }
    have hRd : conjR (Matrix.diagonal d) = Matrix.diagonal d := by
      suffices R * Matrix.diagonal d = Matrix.diagonal d * R by
        change R * Matrix.diagonal d * R.transpose = Matrix.diagonal d
        rw [this, Matrix.mul_assoc, hRRt, mul_one]
      ext a b
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      dsimp only [R]
      split_ifs with h1 h2 h3 h4 h5
      · rw [h1.1, h1.2, mul_comm]
      · rw [h2.1, h2.2, hdij, mul_comm]
      · rw [h3.1, h3.2, hdij, mul_comm]
      · rw [h4.1, h4.2, mul_comm]
      · rw [h5, mul_comm]
      · simp
    let a₁ : Submodule ℝ (Mat n) := (diagCartanSub n).map conjR.toLinearMap
    have ha₁P : (a₁ : Set (Mat n)) ⊆ cartanP n := by
      rintro _ ⟨X, hX, rfl⟩; exact orth_conj_cartanP hRtR (diagCartanSub_subset hX)
    have ha₁C : ∀ X ∈ a₁, ∀ Y ∈ a₁, X * Y = Y * X := by
      rintro _ ⟨X, hX, rfl⟩ _ ⟨Y, hY, rfl⟩
      have hmul : ∀ A B : Mat n,
          conjR.toLinearMap A * conjR.toLinearMap B = conjR.toLinearMap (A * B) := fun A B => by
        change (R * A * R.transpose) * (R * B * R.transpose) = R * (A * B) * R.transpose
        calc (R * A * R.transpose) * (R * B * R.transpose)
            = R * (A * ((R.transpose * R) * B)) * R.transpose := by simp only [Matrix.mul_assoc]
          _ = R * (A * B) * R.transpose := by rw [hRtR, one_mul]
      rw [hmul, hmul, diagCartanSub_comm X hX Y hY]
    have ha₁R : Module.finrank ℝ a₁ = n := by
      rw [← LinearEquiv.finrank_eq ((diagCartanSub n).equivMapOfInjective conjR.toLinearMap conjR.injective),
        finrank_diagCartanSub]
    have hF₁_flat : IsMaximalFlat n (flatSet 1 a₁) := ⟨1, a₁, ha₁P, ha₁C, ha₁R, rfl⟩
    have hd_a₁ : Matrix.diagonal d ∈ a₁ := ⟨Matrix.diagonal d, hdiag_mem, hRd⟩
    have hF₁_cont : GeodContainedIn c (flatSet 1 a₁) := by
      rintro γ hγ _ ⟨t, rfl⟩
      obtain ⟨s, hs⟩ := Quotient.exact hγ.symm
      rw [hs t]
      exact ⟨(t + s) • Matrix.diagonal d, a₁.smul_mem (t + s) hd_a₁,
        expSL ((t + s) • Matrix.diagonal d) (smul_mem_cartanP hd (t + s)), rfl,
        by simp [geodCurve, one_mul]⟩
    have hFeq : flatSet 1 a₁ = flatSet 1 (diagCartanSub n) :=
      (hFu _ ⟨hF₁_flat, hF₁_cont⟩).trans (hFu _ ⟨hF₀_flat, hF₀_cont⟩).symm
    -- Off-diagonal witness: E = diag(e_i - e_j) ∈ diagCartanSub n, conjR E has (i, j)-entry r² = 1/2 ≠ 0
    let E : Mat n := Matrix.diagonal fun k => if k = i then (1 : ℝ) else if k = j then -1 else 0
    have hEmem : E ∈ diagCartanSub n :=
      ⟨fun a b hab => by simp [E, Matrix.diagonal, hab],
       by
         rw [Matrix.trace_diagonal, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
           ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
         have hz : ∑ x ∈ (Finset.univ.erase i).erase j,
             (if x = i then (1 : ℝ) else if x = j then -1 else 0) = 0 :=
           Finset.sum_eq_zero fun x hx => by
             have hx1 : x ≠ j := (Finset.mem_erase.mp hx).1
             have hx2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
             simp [hx1, hx2]
         simp [hij.symm, hz]⟩
    have hRE_a₁ : conjR E ∈ a₁ := ⟨E, hEmem, rfl⟩
    have hRE_F₁ : symCoset (expSL (conjR E) (ha₁P hRE_a₁)) ∈ flatSet 1 a₁ :=
      (mem_flatSet_one_iff ha₁P (ha₁P hRE_a₁)).mpr hRE_a₁
    rw [hFeq] at hRE_F₁
    have hRE_diag : conjR E ∈ diagCartanSub n :=
      (mem_flatSet_one_iff diagCartanSub_subset (ha₁P hRE_a₁)).mp hRE_F₁
    have h0ij : (conjR E) i j = 0 := hRE_diag.1 i j hij
    have hneij : (conjR E) i j = 1 := by
      change (R * E * R.transpose) i j = 1
      simp only [E, Matrix.mul_apply, Matrix.transpose_apply]
      have hsum : (∑ x : Fin (n + 1),
          R i x * (if x = i then (1 : ℝ) else if x = j then -1 else 0) * R j x) =
          R i i * 1 * R j i + (R i j * (-1) * R j j +
            ∑ x ∈ (Finset.univ.erase i).erase j,
              R i x * (if x = i then (1 : ℝ) else if x = j then -1 else 0) * R j x) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        simp [hij.symm]
      have hz : ∑ x ∈ (Finset.univ.erase i).erase j,
          R i x * (if x = i then (1 : ℝ) else if x = j then -1 else 0) * R j x = 0 :=
        Finset.sum_eq_zero fun x hx => by
          have hx1 : x ≠ j := (Finset.mem_erase.mp hx).1
          have hx2 : x ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          simp [hx1, hx2]
      rw [show (∑ x : Fin (n + 1), (∑ y : Fin (n + 1), R i y * Matrix.diagonal (fun k => if k = i then (1 : ℝ) else if k = j then -1 else 0) y x) * R j x) = ∑ x : Fin (n + 1), R i x * (if x = i then (1 : ℝ) else if x = j then -1 else 0) * R j x from Finset.sum_congr rfl fun x _ => by rw [Finset.sum_eq_single x (fun y _ hy => by simp [Matrix.diagonal, hy]) (fun h => absurd (Finset.mem_univ x) h)]; simp [Matrix.diagonal], hsum, hz, add_zero]
      dsimp only [R]
      simp only [hij, hij.symm, and_self, and_false, false_and, ↓reduceIte]
      linarith [hr2]
    linarith
  · intro hinj
    refine ⟨flatSet 1 (diagCartanSub n), ⟨hF₀_flat, hF₀_cont⟩, ?_⟩
    intro F ⟨hFm, hFc⟩
    have h0F : symCoset (1 : SL n) ∈ F := by
      have := hFc ⟨geodCurve 1 (Matrix.diagonal d) hd, geodCurve_isUnit 1 (Matrix.diagonal d) hd hk⟩
        rfl ⟨0, rfl⟩
      have he0 : geodCurve 1 (Matrix.diagonal d) hd 0 = symCoset (1 : SL n) := by
        change symCoset (1 * expSL ((0 : ℝ) • Matrix.diagonal d) (smul_mem_cartanP hd 0)) = _
        congr 1; rw [one_mul]; apply Subtype.ext; simp [expSL, NormedSpace.exp_zero]
      rwa [he0] at this
    obtain ⟨a, haP, haC, haR, rfl⟩ := flat_through_origin_reduce hFm h0F
    have hd_a : Matrix.diagonal d ∈ a := by
      have h1F : symCoset (expSL (Matrix.diagonal d) hd) ∈ flatSet 1 a := by
        have := hFc ⟨geodCurve 1 (Matrix.diagonal d) hd,
          geodCurve_isUnit 1 (Matrix.diagonal d) hd hk⟩ rfl ⟨1, rfl⟩
        simpa [geodCurve, one_smul] using this
      exact (mem_flatSet_one_iff haP hd).mp h1F
    have hle : a ≤ diagCartanSub n := fun X hXa => by
      refine ⟨fun i j hij => ?_, (haP hXa).2⟩
      have hcomm := congr_fun (congr_fun (haC X hXa (Matrix.diagonal d) hd_a) i) j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hcomm
      have hne : d j - d i ≠ 0 := sub_ne_zero.mpr fun h => hij (hinj h.symm)
      exact mul_right_cancel₀ hne (by linarith)
    have : Module.Finite ℝ (diagCartanSub n) := inferInstance
    have heq_a : a = diagCartanSub n :=
      Submodule.eq_of_le_of_finrank_eq hle (haR.trans (finrank_diagCartanSub n).symm)
    rw [heq_a]

/-- Eberlein's criterion on `Slice n`: for `n ≥ 1`, `sliceHomeo n p` is regular iff the eigenvalues
of `p.1.2` are pairwise distinct. -/
lemma isRegularGeodesic_slice_iff {n : ℕ} (hn : 1 ≤ n) (p : Slice n) :
    IsRegularGeodesic (sliceHomeo n p) ↔
      Function.Injective (isHermitian_of_isSymm p.2.2.1.1).eigenvalues := by
  let hH := isHermitian_of_isSymm p.2.2.1.1
  obtain ⟨k, hkSO, hkA⟩ := exists_SO_diag hn p.1.2 p.2.2.1.1
  have hkt : (k : Mat n).transpose * (k : Mat n) = 1 := hkSO
  have hk : (k : Mat n) * (k : Mat n).transpose = 1 := mul_eq_one_comm.mpr hkt
  let D : Mat n := Matrix.diagonal hH.eigenvalues
  have hDc : D ∈ cartanP n := by
    have hDeq : D = (k : Mat n).transpose * p.1.2 * (k : Mat n) := by
      rw [← hkA]
      symm
      calc (k : Mat n).transpose * ((k : Mat n) * D * (k : Mat n).transpose) * (k : Mat n)
          = (k : Mat n).transpose * ((k : Mat n) * (D * ((k : Mat n).transpose * (k : Mat n)))) := by
              simp only [Matrix.mul_assoc]
        _ = (k : Mat n).transpose * ((k : Mat n) * D) := by rw [hkt, mul_one]
        _ = ((k : Mat n).transpose * (k : Mat n)) * D := (Matrix.mul_assoc _ _ _).symm
        _ = D := by rw [hkt, one_mul]
    rw [hDeq]
    have hkk : (k : Mat n).transpose.transpose * (k : Mat n).transpose = 1 := by
      rwa [Matrix.transpose_transpose]
    have hcc := orth_conj_cartanP (k := (k : Mat n).transpose) hkk p.2.2.1
    rwa [Matrix.transpose_transpose] at hcc
  have hDk : killingForm n D D = 1 := by
    have hck : killingForm n ((k : Mat n) * D * (k : Mat n).transpose)
        ((k : Mat n) * D * (k : Mat n).transpose) = killingForm n D D := orth_conj_killing hkt
    rw [hkA] at hck; exact hck.symm.trans p.2.2.2.1
  let g : SL n := expSL p.1.1 p.2.1 * k
  have hsmul : sliceHomeo n p = geodSmul g (Quotient.mk (orientedGeodSetoid n)
      ⟨geodCurve 1 D hDc, geodCurve_isUnit 1 D hDc hDk⟩) := by
    change sliceToGeod p = _
    rw [geodSmul_mk g 1 D hDc hDk, mul_one]
    apply Quotient.sound
    refine ⟨0, fun t => ?_⟩
    simp only [add_zero, geodCurve]
    refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
    have hconj : expSL p.1.1 p.2.1 * expSL (t • p.1.2) (smul_mem_cartanP p.2.2.1 t) =
        g * expSL (t • D) (smul_mem_cartanP hDc t) * k⁻¹ := Subtype.ext (by
      have hki : ((k⁻¹ : SL n) : Mat n) = (k : Mat n).transpose :=
        (left_inv_eq_right_inv hkt (by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one])).symm
      have hsm : t • p.1.2 = (k : Mat n) * (t • D) * (k : Mat n).transpose := by
        rw [← hkA]; exact smul_conj _ _ _ _
      change NormedSpace.exp p.1.1 * NormedSpace.exp (t • p.1.2) =
        (NormedSpace.exp p.1.1 * (k : Mat n)) * NormedSpace.exp (t • D) * ((k⁻¹ : SL n) : Mat n)
      rw [hki, hsm, exp_conj_orth (k : Mat n) (t • D) hk hkt]
      simp only [Matrix.mul_assoc])
    have hgrp : (g * expSL (t • D) (smul_mem_cartanP hDc t))⁻¹ *
        (expSL p.1.1 p.2.1 * expSL (t • p.1.2) (smul_mem_cartanP p.2.2.1 t)) = k⁻¹ := by
      rw [hconj]; group
    rw [hgrp]; exact (specialOrthogonal n).inv_mem hkSO
  rw [hsmul, isRegularGeodesic_geodSmul]
  exact isRegularGeodesic_diag_iff hn hH.eigenvalues hDc hDk

/-- A symmetric matrix with `k` equal eigenvalues (`k ≥ 2`), i.e., two distinct indices sharing
the same eigenvalue, is not regular. More generally, `A.IsSymm` has non-injective eigenvalues iff
it is orthogonally conjugate to a diagonal matrix with two equal diagonal entries. -/
lemma eigenvalues_injective_of_orth_diag {m : ℕ} {A Q : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsSymm) {d : Fin m → ℝ} (hQt : Q.transpose * Q = 1) (hQ : Q * Q.transpose = 1)
    (heq : A = Q * Matrix.diagonal d * Q.transpose) :
    Function.Injective (isHermitian_of_isSymm hA).eigenvalues ↔ Function.Injective d := by
  let hH := isHermitian_of_isSymm hA
  let U : Matrix (Fin m) (Fin m) ℝ := hH.eigenvectorUnitary
  obtain ⟨hUt, hU⟩ := orth_of_eigenvectorUnitary hH
  -- For every r : ℝ, (A - r • 1) is invertible iff r is not in range of d (resp. eigenvalues)
  have hspec_eq : ∀ (V : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
      V.transpose * V = 1 → V * V.transpose = 1 →
      A = V * Matrix.diagonal v * V.transpose →
      ∀ i j : Fin m, i ≠ j → v i = v j →
        ∃ w₁ w₂ : Fin m → ℝ, A.mulVec w₁ = v i • w₁ ∧ A.mulVec w₂ = v i • w₂ ∧
          w₁ ⬝ᵥ w₁ = 1 ∧ w₂ ⬝ᵥ w₂ = 1 ∧ w₁ ⬝ᵥ w₂ = 0 := by
    intro V v hVt _ hAv i j hij hvij
    let w₁ : Fin m → ℝ := fun k => V k i
    let w₂ : Fin m → ℝ := fun k => V k j
    have hdot : ∀ a b : Fin m, (fun k => V k a) ⬝ᵥ (fun k => V k b) = if a = b then 1 else 0 :=
      fun a b => by
        have := congr_fun (congr_fun hVt a) b
        simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct] using this
    have heig : ∀ a : Fin m, A.mulVec (fun k => V k a) = v a • (fun k => V k a) := fun a => by
      have hVa : V.transpose.mulVec (fun k => V k a) = Pi.single a 1 := by
        ext k; simpa [Matrix.mulVec, Pi.single_apply] using hdot k a
      rw [hAv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVa]
      have hd : (Matrix.diagonal v).mulVec (Pi.single a 1) = Pi.single a (v a) := by
        ext k; simp only [Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
        split_ifs with h <;> simp [h]
      rw [hd]; ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
    exact ⟨w₁, w₂, heig i, hvij ▸ heig j, by simp [w₁, hdot], by simp [w₂, hdot],
      by simp [w₁, w₂, hdot, hij]⟩
  have hnot_inj : ∀ (V : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ),
      V.transpose * V = 1 → V * V.transpose = 1 →
      A = V * Matrix.diagonal v * V.transpose →
      (∃ (r : ℝ) (w₁ w₂ : Fin m → ℝ), A.mulVec w₁ = r • w₁ ∧ A.mulVec w₂ = r • w₂ ∧
        w₁ ⬝ᵥ w₁ = 1 ∧ w₂ ⬝ᵥ w₂ = 1 ∧ w₁ ⬝ᵥ w₂ = 0) →
      ¬ Function.Injective v := by
    intro V v hVt hV hAv ⟨r, w₁, w₂, hw1, hw2, hn1, hn2, ho⟩ hinj
    let z₁ := V.transpose.mulVec w₁
    let z₂ := V.transpose.mulVec w₂
    have heq_z : ∀ (w : Fin m → ℝ), A.mulVec w = r • w →
        ∀ k, v k ≠ r → (V.transpose.mulVec w) k = 0 := fun w hw k hkr => by
      have h1 := congr_arg V.transpose.mulVec hw
      rw [hAv, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hVt, Matrix.one_mulVec, Matrix.mulVec_smul] at h1
      have hk := congr_fun h1 k
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hk
      exact mul_right_cancel₀ (sub_ne_zero.mpr hkr) (by linarith)
    have hdot_pres : ∀ a b : Fin m → ℝ,
        (V.transpose.mulVec a) ⬝ᵥ (V.transpose.mulVec b) = a ⬝ᵥ b := fun a b => by
      have hva : Matrix.vecMul a V = V.transpose.mulVec a := by
        ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      rw [← hva, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec]
    have hz1_ne : ∃ k₀, z₁ k₀ ≠ 0 := by
      by_contra hall
      have hz0 : z₁ = 0 := funext fun k => Classical.not_not.mp fun h => hall ⟨k, h⟩
      have := hdot_pres w₁ w₁; rw [show V.transpose.mulVec w₁ = z₁ from rfl, hz0,
        zero_dotProduct, hn1] at this; norm_num at this
    obtain ⟨k₀, hk₀⟩ := hz1_ne
    have hvk₀ : v k₀ = r := Classical.not_not.mp fun hne => hk₀ (heq_z w₁ hw1 k₀ hne)
    have hother : ∀ k, k ≠ k₀ → v k ≠ r := fun k hk hvr => hk (hinj (hvr.trans hvk₀.symm))
    have h12 : z₁ ⬝ᵥ z₂ = 0 := (hdot_pres w₁ w₂).trans ho
    rw [dotProduct, Finset.sum_eq_single k₀
      (fun k _ hk => by simp [z₁, heq_z w₁ hw1 k (hother k hk)])
      (fun h => absurd (Finset.mem_univ k₀) h)] at h12
    have hz2_k0 : z₂ k₀ = 0 := (mul_eq_zero.mp h12).resolve_left hk₀
    have hz2_all : z₂ = 0 := funext fun k =>
      if hk : k = k₀ then hk ▸ hz2_k0 else heq_z w₂ hw2 k (hother k hk)
    have := hdot_pres w₂ w₂
    rw [show V.transpose.mulVec w₂ = z₂ from rfl, hz2_all, zero_dotProduct, hn2] at this
    norm_num at this
  constructor
  · intro hinj a b hab
    by_contra hne
    exact hnot_inj U hH.eigenvalues hUt hU (spectral_real hH)
      ⟨d a, hspec_eq Q d hQt hQ heq a b hne hab⟩ hinj
  · intro hinj a b hab
    by_contra hne
    exact hnot_inj Q d hQt hQ heq
      ⟨hH.eigenvalues a, hspec_eq U hH.eigenvalues hUt hU (spectral_real hH) a b hne hab⟩ hinj

/-- The determinant of the velocity component `p.1.2` on `Slice n` is invariant under the left
action `geodSmul g` of `SL(n + 1, ℝ)`. -/
lemma slice_det_geodSmul {n : ℕ} (g : SL n) (c : OrientedGeodesics n) :
    ((sliceHomeo n).symm (geodSmul g c)).1.2.det = ((sliceHomeo n).symm c).1.2.det := by
  let p₁ : Slice n := (sliceHomeo n).symm c
  let p₂ : Slice n := (sliceHomeo n).symm (geodSmul g c)
  have hc₁ : sliceHomeo n p₁ = c := (sliceHomeo n).apply_symm_apply c
  have hc₂ : sliceHomeo n p₂ = geodSmul g (sliceHomeo n p₁) := by
    rw [hc₁]; exact (sliceHomeo n).apply_symm_apply _
  change p₂.1.2.det = p₁.1.2.det
  have hgeod : sliceHomeo n p₂ = Quotient.mk (orientedGeodSetoid n)
      ⟨geodCurve (g * expSL p₁.1.1 p₁.2.1) p₁.1.2 p₁.2.2.1,
       geodCurve_isUnit _ _ p₁.2.2.1 p₁.2.2.2.1⟩ :=
    hc₂.trans (geodSmul_mk g (expSL p₁.1.1 p₁.2.1) p₁.1.2 p₁.2.2.1 p₁.2.2.2.1)
  obtain ⟨s, hs⟩ := Quotient.exact hgeod.symm
  let g₁ : SL n := g * expSL p₁.1.1 p₁.2.1 * expSL (s • p₁.1.2) (smul_mem_cartanP p₁.2.2.1 s)
  have h0 : (expSL p₂.1.1 p₂.2.1 : Mat n) * (expSL p₂.1.1 p₂.2.1 : Mat n).transpose =
      (g₁ : Mat n) * (g₁ : Mat n).transpose := by
    have ht0 : (spd1OfSL (expSL p₂.1.1 p₂.2.1 *
        expSL ((0 : ℝ) • p₂.1.2) (smul_mem_cartanP p₂.2.2.1 0))).1 =
      (spd1OfSL (g * expSL p₁.1.1 p₁.2.1 *
        expSL ((0 + s) • p₁.1.2) (smul_mem_cartanP p₁.2.2.1 (0 + s)))).1 :=
      congr_arg (fun x => (cartanHomeo n x).1) (hs 0)
    have he0 : expSL ((0 : ℝ) • p₂.1.2) (smul_mem_cartanP p₂.2.2.1 0) = 1 :=
      Subtype.ext (by simp [expSL, NormedSpace.exp_zero])
    rw [he0, mul_one] at ht0
    have h0s : (0 : ℝ) + s = s := zero_add s
    simpa only [spd1OfSL, h0s, g₁] using ht0
  let E₂ : Mat n := NormedSpace.exp p₂.1.1
  let E₂i : Mat n := NormedSpace.exp (-p₂.1.1)
  have hE₂i : E₂i * E₂ = 1 ∧ E₂ * E₂i = 1 :=
    ⟨by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl p₂.1.1).neg_left, neg_add_cancel,
          NormedSpace.exp_zero],
     by rw [← Matrix.exp_add_of_commute _ _ (Commute.refl p₂.1.1).neg_right, add_neg_cancel,
          NormedSpace.exp_zero]⟩
  let k : Mat n := E₂i * (g₁ : Mat n)
  have hkt_eq : k.transpose = (g₁ : Mat n).transpose * E₂i := by
    dsimp only [k, E₂i]
    rw [Matrix.transpose_mul, (exp_isSymm (show (-p₂.1.1).IsSymm by
      rw [Matrix.IsSymm, Matrix.transpose_neg, p₂.2.1.1.eq])).eq]
  have hkR : k * k.transpose = 1 := by
    rw [hkt_eq]; dsimp only [k]
    have h0' : (g₁ : Mat n) * (g₁ : Mat n).transpose = E₂ * E₂ := by
      rw [← h0]; simp [E₂, expSL, (exp_isSymm p₂.2.1.1).eq]
    calc E₂i * (g₁ : Mat n) * ((g₁ : Mat n).transpose * E₂i)
        = E₂i * ((g₁ : Mat n) * (g₁ : Mat n).transpose) * E₂i := by simp only [Matrix.mul_assoc]
      _ = (E₂i * E₂) * (E₂ * E₂i) := by rw [h0']; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hE₂i.1, hE₂i.2, one_mul]
  have hkL : k.transpose * k = 1 := mul_eq_one_comm.mpr hkR
  have hhalf : NormedSpace.exp p₂.1.2 = k * NormedSpace.exp p₁.1.2 * k.transpose := by
    have ht : (spd1OfSL (expSL p₂.1.1 p₂.2.1 *
        expSL ((1 / 2 : ℝ) • p₂.1.2) (smul_mem_cartanP p₂.2.2.1 (1 / 2)))).1 =
      (spd1OfSL (g * expSL p₁.1.1 p₁.2.1 *
        expSL ((1 / 2 + s) • p₁.1.2) (smul_mem_cartanP p₁.2.2.1 (1 / 2 + s)))).1 :=
      congr_arg (fun x => (cartanHomeo n x).1) (hs (1 / 2))
    have hsplit : expSL ((1 / 2 + s) • p₁.1.2) (smul_mem_cartanP p₁.2.2.1 (1 / 2 + s)) =
        expSL (s • p₁.1.2) (smul_mem_cartanP p₁.2.2.1 s) *
        expSL ((1 / 2 : ℝ) • p₁.1.2) (smul_mem_cartanP p₁.2.2.1 (1 / 2)) := Subtype.ext (by
      simp only [expSL, add_comm (1 / 2 : ℝ) s, add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl p₁.1.2).smul_left s).smul_right _))
    have hsq : ∀ B : Mat n,
        NormedSpace.exp ((1 / 2 : ℝ) • B) * NormedSpace.exp ((1 / 2 : ℝ) • B) =
          NormedSpace.exp B := fun B => by
      rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]; norm_num
    have hmat : E₂ * NormedSpace.exp p₂.1.2 * E₂ =
        (g₁ : Mat n) * NormedSpace.exp p₁.1.2 * (g₁ : Mat n).transpose := by
      rw [hsplit, ← mul_assoc (g * expSL p₁.1.1 p₁.2.1)] at ht
      change (E₂ * NormedSpace.exp ((1 / 2 : ℝ) • p₂.1.2)) *
          (E₂ * NormedSpace.exp ((1 / 2 : ℝ) • p₂.1.2)).transpose =
        ((g₁ : Mat n) * NormedSpace.exp ((1 / 2 : ℝ) • p₁.1.2)) *
          ((g₁ : Mat n) * NormedSpace.exp ((1 / 2 : ℝ) • p₁.1.2)).transpose at ht
      rw [Matrix.transpose_mul, Matrix.transpose_mul,
        (exp_isSymm p₂.2.1.1).eq, (exp_isSymm (smul_mem_cartanP p₂.2.2.1 (1 / 2)).1).eq,
        (exp_isSymm (smul_mem_cartanP p₁.2.2.1 (1 / 2)).1).eq] at ht
      simp only [Matrix.mul_assoc] at ht
      rw [← Matrix.mul_assoc (NormedSpace.exp ((1 / 2 : ℝ) • p₂.1.2)), hsq,
        ← Matrix.mul_assoc (NormedSpace.exp ((1 / 2 : ℝ) • p₁.1.2)), hsq] at ht
      simpa only [E₂, g₁, Matrix.mul_assoc] using ht
    calc NormedSpace.exp p₂.1.2
        = E₂i * (E₂ * NormedSpace.exp p₂.1.2 * E₂) * E₂i := by
            simp only [Matrix.mul_assoc, hE₂i.2, mul_one]
            rw [← Matrix.mul_assoc, hE₂i.1, one_mul]
      _ = E₂i * ((g₁ : Mat n) * NormedSpace.exp p₁.1.2 * (g₁ : Mat n).transpose) * E₂i := by
            rw [hmat]
      _ = k * NormedSpace.exp p₁.1.2 * k.transpose := by
            rw [hkt_eq]; simp only [k, Matrix.mul_assoc]
  rw [← exp_conj_orth k p₁.1.2 hkR hkL] at hhalf
  have hA : p₂.1.2 = k * p₁.1.2 * k.transpose :=
    exp_injective_on_isSymm p₂.2.2.1.1 (orth_conj_cartanP hkL p₁.2.2.1).1 hhalf
  have hdetk : k.det * k.transpose.det = 1 := by rw [← Matrix.det_mul, hkR, Matrix.det_one]
  rw [hA, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetk, one_mul]

/-- The singular basepoint velocity `A₀ = (1 / √32) • diag(1, 1, -1, -1) ∈ cartanP 3`. -/
noncomputable def baseA0 : Mat 3 :=
  Matrix.diagonal fun i : Fin 4 =>
    if i.1 < 2 then 1 / Real.sqrt 32 else -(1 / Real.sqrt 32)

lemma baseA0_mem_cartanP : baseA0 ∈ cartanP 3 :=
  ⟨Matrix.diagonal_transpose _, by
    rw [baseA0, Matrix.trace_diagonal, Fin.sum_univ_four]
    dsimp; ring⟩

lemma baseA0_killing : killingForm 3 baseA0 baseA0 = 1 := by
  rw [killingForm, baseA0, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_four]
  dsimp
  have hsq : (1 / Real.sqrt 32) * (1 / Real.sqrt 32) = (1 / 32 : ℝ) := by
    rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  simp only [neg_mul_neg]; linarith [hsq]

noncomputable def baseSlice0 : Slice 3 :=
  ⟨(0, baseA0), ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩,
   baseA0_mem_cartanP, baseA0_killing,
   by simp [NormedSpace.exp_zero, baseA0_mem_cartanP.2]⟩

lemma baseSlice0_not_regular : ¬ IsRegularGeodesic (sliceHomeo 3 baseSlice0) := by
  rw [isRegularGeodesic_slice_iff (by omega)]
  have hiff := eigenvalues_injective_of_orth_diag (Q := 1) baseA0_mem_cartanP.1
    (d := fun i : Fin 4 => if i.1 < 2 then 1 / Real.sqrt 32 else -(1 / Real.sqrt 32))
    (by simp) (by simp) (by simp [baseA0])
  intro hreg
  have hinj := hiff.mp hreg
  have : (0 : Fin 4) = 1 := hinj (by dsimp)
  exact absurd this (by norm_num)

/-- Disproof of the second disjunct at `n = 3`: `SingularGeodesics 3` is not a homogeneous space
`SL(4, ℝ) / H` (indeed `SL(4, ℝ)` has singular orbits with positive and negative `det A`). -/
theorem not_isHomogeneousSpaceOfSL_three : ¬ IsHomogeneousSpaceOfSL 3 := by
  rintro ⟨H, e, heq⟩
  let d₁ : Fin 4 → ℝ := fun i =>
    if i.1 < 3 then 1 / Real.sqrt 96 else -(3 / Real.sqrt 96)
  let A₁ : Mat 3 := Matrix.diagonal d₁
  have hA₁c : A₁ ∈ cartanP 3 :=
    ⟨Matrix.diagonal_transpose _, by
      rw [Matrix.trace_diagonal, Fin.sum_univ_four]; dsimp [d₁]; ring⟩
  have hA₁k : killingForm 3 A₁ A₁ = 1 := by
    rw [killingForm, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Fin.sum_univ_four]
    dsimp [d₁]
    have h1 : (1 / Real.sqrt 96) * (1 / Real.sqrt 96) = (1 / 96 : ℝ) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have h3 : (3 / Real.sqrt 96) * (3 / Real.sqrt 96) = (9 / 96 : ℝ) := by
      rw [← sq, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simp only [neg_mul_neg]; linarith [h1, h3]
  let p₁ : Slice 3 :=
    ⟨(0, A₁), ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩, hA₁c, hA₁k,
     by simp [NormedSpace.exp_zero, hA₁c.2]⟩
  have hp₁_sing : ¬ IsRegularGeodesic (sliceHomeo 3 p₁) := by
    rw [isRegularGeodesic_slice_iff (by omega)]
    rw [eigenvalues_injective_of_orth_diag (Q := 1) hA₁c.1 (d := d₁)
      (by simp) (by simp) (by simp [A₁])]
    intro hinj
    exact absurd (hinj (show d₁ 0 = d₁ 1 by simp [d₁])) (by norm_num)
  let s₀ : SingularGeodesics 3 := ⟨sliceHomeo 3 baseSlice0, baseSlice0_not_regular⟩
  let s₁ : SingularGeodesics 3 := ⟨sliceHomeo 3 p₁, hp₁_sing⟩
  let q₀ : SL 3 ⧸ H := e.symm s₀
  let q₁ : SL 3 ⧸ H := e.symm s₁
  obtain ⟨g₀, hg₀⟩ := Quotient.exists_rep q₀
  obtain ⟨g₁, hg₁⟩ := Quotient.exists_rep q₁
  let g : SL 3 := g₁ * g₀⁻¹
  have htrans : g • q₀ = q₁ := by
    rw [← hg₀, ← hg₁]; change QuotientGroup.mk (g * g₀) = QuotientGroup.mk g₁
    simp [g]
  have hsmul : s₁.1 = geodSmul g s₀.1 := by
    have := heq g q₀
    rw [htrans, e.apply_symm_apply, e.apply_symm_apply] at this
    exact this
  have hdet_eq : p₁.1.2.det = baseSlice0.1.2.det := by
    have := slice_det_geodSmul g s₀.1
    rw [← hsmul] at this
    simpa [s₀, s₁, (sliceHomeo 3).symm_apply_apply] using this
  have hdet0 : 0 < baseSlice0.1.2.det := by
    change 0 < baseA0.det
    rw [baseA0, Matrix.det_diagonal, Fin.prod_univ_four]; dsimp
    have hpos : (0 : ℝ) < 1 / Real.sqrt 32 := by positivity
    have hsq : 0 < (1 / Real.sqrt 32) * (1 / Real.sqrt 32) *
        (1 / Real.sqrt 32) * (1 / Real.sqrt 32) := by positivity
    linarith
  have hdet1 : p₁.1.2.det < 0 := by
    change A₁.det < 0
    rw [Matrix.det_diagonal, Fin.prod_univ_four]; dsimp [d₁]
    have : 0 < (1 / Real.sqrt 96) * (1 / Real.sqrt 96) * (1 / Real.sqrt 96) *
        (3 / Real.sqrt 96) := by positivity
    linarith
  linarith

/-! ### Section 3: Local `CrossSpace` Chart on `SingularGeodesics 3` and Main Disproof -/

abbrev Mat2 : Type :=
  Matrix (Fin 2) (Fin 2) ℝ

lemma abs_entry_le_frob {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    |M i j| ≤ ‖M‖ := by
  have hrc : ∀ r c : Fin m, ‖M r c‖ ^ (2 : ℝ) = |M r c| ^ 2 := fun r c => by
    rw [Real.norm_eq_abs, Real.rpow_two]
  have ha : |M i j| ^ 2 ≤ ∑ c : Fin m, |M i c| ^ 2 :=
    Finset.single_le_sum (f := fun c => |M i c| ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hb : ∑ c : Fin m, |M i c| ^ 2 ≤ ∑ r : Fin m, ∑ c : Fin m, |M r c| ^ 2 :=
    Finset.single_le_sum (f := fun r => ∑ c : Fin m, |M r c| ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, ← Real.sqrt_sq (abs_nonneg _)]
  simp_rw [hrc]
  exact Real.sqrt_le_sqrt (ha.trans hb)

lemma abs_trace_le_frob {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    |M.trace| ≤ (m : ℝ) * ‖M‖ := by
  calc |∑ i : Fin m, M i i|
      ≤ ∑ i : Fin m, |M i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, ‖M‖ := Finset.sum_le_sum fun i _ => abs_entry_le_frob M i i
    _ = (m : ℝ) * ‖M‖ := by simp

lemma frob_sq_eq_trace {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ‖M‖ ^ 2 = (M.transpose * M).trace := by
  have hsum : (∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ ^ (2 : ℝ)) = (M.transpose * M).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Real.norm_eq_abs, Real.rpow_two, sq_abs]
    simp_rw [sq]; exact Finset.sum_comm
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt hnn, hsum]

lemma unitSphereP3_frob_le (A : UnitSphereP 3) : ‖A.1‖ ≤ 1 / 2 := by
  have hsq : ‖A.1‖ ^ 2 = 1 / 8 := by
    rw [frob_sq_eq_trace, A.2.1.1.eq]
    have hk := A.2.2; simp only [killingForm] at hk; norm_num at hk; linarith
  nlinarith [norm_nonneg A.1]

lemma baseA0_frob_le : ‖baseA0‖ ≤ 1 / 2 :=
  unitSphereP3_frob_le ⟨baseA0, baseA0_mem_cartanP, baseA0_killing⟩

lemma baseA0_sq_trace : (baseA0 * baseA0).trace = 1 / 8 := by
  have hk := baseA0_killing; simp only [killingForm] at hk; norm_num at hk; linarith

/-! #### Block-Orthogonal Parameterization near `baseA0` in `UnitSphereP 3` -/

lemma one_add_tr_mul_posDef (L : Mat2) : (1 + L.transpose * L).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨isHermitian_of_isSymm (by
       simp [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
         Matrix.transpose_transpose]),
     fun v hv => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hv2 : 0 < v ⬝ᵥ v := lt_of_lt_of_le (by simpa [sq] using sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (f := fun k => v k * v k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ i))
  have hLv : 0 ≤ v ⬝ᵥ (L.transpose * L).mulVec v := by
    have hvec : Matrix.vecMul v L.transpose = L.mulVec v := by
      ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    exact Finset.sum_nonneg fun k _ => mul_self_nonneg _
  rw [star_trivial, Matrix.add_mulVec, dotProduct_add, Matrix.one_mulVec]
  linarith

noncomputable def invSqrt2 (P : Mat2) (hP : P.PosDef) : Mat2 :=
  NormedSpace.exp (-((1 / 2 : ℝ) • symLog P hP))

lemma invSqrt2_isSymm {P : Mat2} (hP : P.PosDef) : (invSqrt2 P hP).IsSymm :=
  exp_isSymm (by simp [Matrix.IsSymm, (symLog_isSymm hP).eq])

lemma invSqrt2_conj {P : Mat2} (hP : P.PosDef) :
    invSqrt2 P hP * P * invSqrt2 P hP = 1 := by
  let S := symLog P hP
  have hPeq : P = NormedSpace.exp S := (exp_symLog hP).symm
  have hc1 : Commute (-((1 / 2 : ℝ) • S)) S := ((Commute.refl S).smul_left _).neg_left
  have hs1 : -((1 / 2 : ℝ) • S) + S = (1 / 2 : ℝ) • S := by ext i j; simp; ring
  have hc2 : Commute ((1 / 2 : ℝ) • S) (-((1 / 2 : ℝ) • S)) := (Commute.refl _).neg_right
  calc invSqrt2 P hP * P * invSqrt2 P hP
      = (NormedSpace.exp (-((1 / 2 : ℝ) • S)) * NormedSpace.exp S) *
          NormedSpace.exp (-((1 / 2 : ℝ) • S)) := by
            dsimp only [invSqrt2, S]; conv_lhs => arg 1; arg 2; rw [hPeq]
    _ = NormedSpace.exp ((1 / 2 : ℝ) • S) * NormedSpace.exp (-((1 / 2 : ℝ) • S)) := by
          rw [← Matrix.exp_add_of_commute _ _ hc1, hs1]
    _ = 1 := by rw [← Matrix.exp_add_of_commute _ _ hc2, add_neg_cancel, NormedSpace.exp_zero]

lemma invSqrt2_inv_mul {P : Mat2} (hP : P.PosDef) :
    NormedSpace.exp ((1 / 2 : ℝ) • symLog P hP) * invSqrt2 P hP = 1 ∧
    invSqrt2 P hP * NormedSpace.exp ((1 / 2 : ℝ) • symLog P hP) = 1 :=
  ⟨by dsimp [invSqrt2]; rw [← Matrix.exp_add_of_commute _ _
        (Commute.refl ((1 / 2 : ℝ) • symLog P hP)).neg_right, add_neg_cancel, NormedSpace.exp_zero],
   by dsimp [invSqrt2]; rw [← Matrix.exp_add_of_commute _ _
        (Commute.refl ((1 / 2 : ℝ) • symLog P hP)).neg_left, neg_add_cancel, NormedSpace.exp_zero]⟩

lemma invSqrt2_one (h1 : (1 : Mat2).PosDef) : invSqrt2 1 h1 = 1 := by
  have hlog : symLog 1 h1 = 0 :=
    exp_injective_on_isSymm (symLog_isSymm h1) Matrix.transpose_zero
      ((exp_symLog h1).trans NormedSpace.exp_zero.symm)
  simp [invSqrt2, hlog, NormedSpace.exp_zero]

def fsf22 : Fin 2 ⊕ Fin 2 ≃ Fin (3 + 1) := @finSumFinEquiv 2 2

lemma fsf22_symm_0 : fsf22.symm 0 = Sum.inl 0 := fsf22.injective (by rw [fsf22.apply_symm_apply]; exact Fin.ext rfl)
lemma fsf22_symm_1 : fsf22.symm 1 = Sum.inl 1 := fsf22.injective (by rw [fsf22.apply_symm_apply]; exact Fin.ext rfl)
lemma fsf22_symm_2 : fsf22.symm 2 = Sum.inr 0 := fsf22.injective (by rw [fsf22.apply_symm_apply]; exact Fin.ext rfl)
lemma fsf22_symm_3 : fsf22.symm 3 = Sum.inr 1 := fsf22.injective (by rw [fsf22.apply_symm_apply]; exact Fin.ext rfl)

noncomputable def blockReindex (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) : Mat 3 :=
  Matrix.reindex fsf22 fsf22 M

lemma blockReindex_mul (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    blockReindex (M * N) = blockReindex M * blockReindex N := by
  ext i j; simp [blockReindex, Matrix.mul_apply, ← Equiv.sum_comp fsf22]

lemma blockReindex_transpose (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    (blockReindex M).transpose = blockReindex M.transpose := by
  ext i j; simp [blockReindex]

lemma blockReindex_one : blockReindex 1 = (1 : Mat 3) := by
  ext i j; simp [blockReindex, Matrix.one_apply]

noncomputable def graphQ (L : Mat2) : Mat 3 :=
  let S := invSqrt2 (1 + L.transpose * L) (one_add_tr_mul_posDef L)
  let T := invSqrt2 (1 + L * L.transpose)
    (by simpa [Matrix.transpose_transpose] using one_add_tr_mul_posDef L.transpose)
  blockReindex (Matrix.fromBlocks S (-L.transpose * T) (L * S) T)

lemma graphQ_orth (L : Mat2) :
    (graphQ L).transpose * graphQ L = 1 ∧ graphQ L * (graphQ L).transpose = 1 := by
  have hL : (graphQ L).transpose * graphQ L = 1 := by
    let hP1 := one_add_tr_mul_posDef L
    let hP2 : (1 + L * L.transpose).PosDef := by
      simpa [Matrix.transpose_transpose] using one_add_tr_mul_posDef L.transpose
    let S := invSqrt2 (1 + L.transpose * L) hP1
    let T := invSqrt2 (1 + L * L.transpose) hP2
    have hS : S.transpose = S := invSqrt2_isSymm hP1
    have hT : T.transpose = T := invSqrt2_isSymm hP2
    dsimp only [graphQ]
    rw [blockReindex_transpose, ← blockReindex_mul, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    simp only [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg]
    rw [hS, hT]
    have h11 : S * S + S * L.transpose * (L * S) = 1 := by
      have he : S * S + S * L.transpose * (L * S) = S * (1 + L.transpose * L) * S := by
        simp [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      rw [he]; exact invSqrt2_conj hP1
    have h12 : -(S * (L.transpose * T)) + S * L.transpose * T = 0 := by
      simp [Matrix.mul_assoc]
    have h21 : -(T * L * S) + T * (L * S) = 0 := by
      simp [Matrix.mul_assoc]
    have h22 : T * L * (L.transpose * T) + T * T = 1 := by
      have he : T * L * (L.transpose * T) + T * T = T * (1 + L * L.transpose) * T := by
        rw [Matrix.mul_add, Matrix.add_mul, mul_one, add_comm]; simp only [Matrix.mul_assoc]
      rw [he]; exact invSqrt2_conj hP2
    dsimp only [S, T] at h11 h12 h21 h22
    rw [neg_neg]
    simp only [Matrix.mul_assoc] at h11 h12 h21 h22 ⊢
    rw [h11, h12, h21, h22, Matrix.fromBlocks_one, blockReindex_one]
  exact ⟨hL, mul_eq_one_comm.mpr hL⟩

lemma graphQ_zero : graphQ 0 = 1 := by
  have h1p : (1 : Mat2).PosDef := by simpa using one_add_tr_mul_posDef 0
  have hgen : ∀ (P : Mat2) (hP : P.PosDef), P = 1 → invSqrt2 P hP = 1 :=
    fun P hP h => by subst h; exact invSqrt2_one hP
  have hS : invSqrt2 (1 + (0 : Mat2).transpose * 0) (one_add_tr_mul_posDef 0) = 1 :=
    hgen _ _ (by simp)
  have hT : invSqrt2 (1 + (0 : Mat2) * (0 : Mat2).transpose)
      (by simpa [Matrix.transpose_transpose] using one_add_tr_mul_posDef (0 : Mat2).transpose) = 1 :=
    hgen _ _ (by simp)
  dsimp only [graphQ]; rw [hS, hT]
  simp only [Matrix.transpose_zero, neg_zero, zero_mul, Matrix.fromBlocks_one, blockReindex_one]

lemma continuous_graphQ : Continuous graphQ := by
  have hcS : Continuous (fun L : Mat2 =>
      invSqrt2 (1 + L.transpose * L) (one_add_tr_mul_posDef L)) :=
    continuous_mat_exp_comp ((continuous_mat_smul continuous_const
      (continuous_symLog_comp (continuous_const.add
        (continuous_id.matrix_transpose.mul continuous_id)) _)).neg)
  have hcT : Continuous (fun L : Mat2 =>
      invSqrt2 (1 + L * L.transpose)
        (by simpa [Matrix.transpose_transpose] using one_add_tr_mul_posDef L.transpose)) :=
    continuous_mat_exp_comp ((continuous_mat_smul continuous_const
      (continuous_symLog_comp (continuous_const.add
        (continuous_id.mul continuous_id.matrix_transpose)) _)).neg)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  dsimp only [graphQ, blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases fsf22.symm i <;> cases fsf22.symm j <;>
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
  · exact (continuous_apply _).comp ((continuous_apply _).comp hcS)
  · exact (continuous_apply _).comp ((continuous_apply _).comp
      ((continuous_id.matrix_transpose.neg).mul hcT))
  · exact (continuous_apply _).comp ((continuous_apply _).comp (continuous_id.mul hcS))
  · exact (continuous_apply _).comp ((continuous_apply _).comp hcT)

def mat2OfVec (v : Fin 4 → ℝ) : Mat2 :=
  fun i j => v ⟨2 * i.1 + j.1, by omega⟩

noncomputable def symBlock2 (c : ℝ) (x : Fin 2 → ℝ) : Mat2 :=
  fun i j =>
    if i = 0 ∧ j = 0 then c + x 0
    else if i = 1 ∧ j = 1 then c - x 0
    else x 1

lemma symBlock2_isSymm (c : ℝ) (x : Fin 2 → ℝ) : (symBlock2 c x).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symBlock2]

lemma symBlock2_orth_diag (c : ℝ) (x : Fin 2 → ℝ) :
    let ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
    ∃ R : Mat2, R.transpose * R = 1 ∧ R * R.transpose = 1 ∧
      symBlock2 c x = R * Matrix.diagonal (fun i : Fin 2 => if i = 0 then c + ρ else c - ρ) *
        R.transpose := by
  intro ρ
  have hρ2 : ρ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)
  by_cases hx : x 0 = 0 ∧ x 1 = 0
  · have hρ0 : ρ = 0 := by simp [ρ, hx.1, hx.2]
    refine ⟨1, by simp, by simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [symBlock2, hx.1, hx.2, hρ0]
  · have hρpos : 0 < ρ := Real.sqrt_pos.mpr (by
      by_contra hle
      exact hx ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]),
        sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])⟩)
    have hvec : ∃ v₀ v₁ : ℝ, v₀ ^ 2 + v₁ ^ 2 = 1 ∧
        x 0 * v₀ + x 1 * v₁ = ρ * v₀ ∧ x 1 * v₀ - x 0 * v₁ = ρ * v₁ := by
      by_cases ha : 0 ≤ x 0
      · let t := Real.sqrt ((ρ + x 0) ^ 2 + x 1 ^ 2)
        have ht2 : t ^ 2 = 2 * ρ * (ρ + x 0) := by
          dsimp [t]; rw [Real.sq_sqrt (by positivity)]; linarith [hρ2]
        have htpos : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
        refine ⟨(ρ + x 0) / t, x 1 / t, ?_, ?_, ?_⟩
        · field_simp [htpos.ne']; linarith [Real.sq_sqrt (show 0 ≤ (ρ + x 0) ^ 2 + x 1 ^ 2 by positivity)]
        · field_simp [htpos.ne']; linarith [hρ2]
        · field_simp [htpos.ne']; ring
      · have han : x 0 < 0 := not_le.mp ha
        let t := Real.sqrt (x 1 ^ 2 + (ρ - x 0) ^ 2)
        have htpos : 0 < t := Real.sqrt_pos.mpr (by nlinarith)
        refine ⟨x 1 / t, (ρ - x 0) / t, ?_, ?_, ?_⟩
        · field_simp [htpos.ne']; linarith [Real.sq_sqrt (show 0 ≤ x 1 ^ 2 + (ρ - x 0) ^ 2 by positivity)]
        · field_simp [htpos.ne']; ring
        · field_simp [htpos.ne']; linarith [hρ2]
    obtain ⟨v₀, v₁, hvn, he1, he2⟩ := hvec
    let R : Mat2 := fun i j =>
      if i = 0 ∧ j = 0 then v₀ else if i = 0 ∧ j = 1 then -v₁
      else if i = 1 ∧ j = 0 then v₁ else v₀
    have hRt : R.transpose * R = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      have hvn' : v₀ * v₀ + v₁ * v₁ = 1 := by simpa only [sq] using hvn
      fin_cases i <;> fin_cases j
      · change v₀ * v₀ + v₁ * v₁ = 1; exact hvn'
      · change v₀ * -v₁ + v₁ * v₀ = 0; ring
      · change -v₁ * v₀ + v₀ * v₁ = 0; ring
      · change -v₁ * -v₁ + v₀ * v₀ = 1; linarith [hvn']
    refine ⟨R, hRt, mul_eq_one_comm.mpr hRt, ?_⟩
    have h1 : (v₀ ^ 2 - v₁ ^ 2) * ρ = x 0 := by
      calc (v₀ ^ 2 - v₁ ^ 2) * ρ = v₀ * (ρ * v₀) - v₁ * (ρ * v₁) := by ring
        _ = v₀ * (x 0 * v₀ + x 1 * v₁) - v₁ * (x 1 * v₀ - x 0 * v₁) := by rw [← he1, ← he2]
        _ = x 0 * (v₀ ^ 2 + v₁ ^ 2) := by ring
        _ = x 0 := by rw [hvn, mul_one]
    have h2 : 2 * v₀ * v₁ * ρ = x 1 := by
      calc 2 * v₀ * v₁ * ρ = v₁ * (ρ * v₀) + v₀ * (ρ * v₁) := by ring
        _ = v₁ * (x 0 * v₀ + x 1 * v₁) + v₀ * (x 1 * v₀ - x 0 * v₁) := by rw [← he1, ← he2]
        _ = x 1 * (v₀ ^ 2 + v₁ ^ 2) := by ring
        _ = x 1 := by rw [hvn, mul_one]
    ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (simp only [symBlock2, R, Fin.isValue, Fin.zero_eta, Fin.mk_one, one_ne_zero,
        zero_ne_one, and_self, and_false, false_and, ↓reduceIte];
       linarith [hvn, h1, h2, show (v₀ ^ 2 + v₁ ^ 2) * c = c by rw [hvn, one_mul]])

noncomputable def uCoord (x y : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (1 / 32 - (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2))

noncomputable def diagBlock4 (x y : Fin 2 → ℝ) : Mat 3 :=
  let u := uCoord x y
  blockReindex (Matrix.fromBlocks (symBlock2 u x) 0 0 (symBlock2 (-u) y))

noncomputable def velMap (wL : Fin 4 → ℝ) (x y : Fin 2 → ℝ) : Mat 3 :=
  graphQ (mat2OfVec wL) * diagBlock4 x y * (graphQ (mat2OfVec wL)).transpose

lemma velMap_mem_sphere {wL : Fin 4 → ℝ} {x y : Fin 2 → ℝ}
    (hxy : x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2) :
    velMap wL x y ∈ cartanP 3 ∧ killingForm 3 (velMap wL x y) (velMap wL x y) = 1 := by
  have hu_nn : 0 ≤ 1 / 32 - (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2) := by linarith
  have hu2 : (uCoord x y) ^ 2 = 1 / 32 - (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2) :=
    Real.sq_sqrt hu_nn
  have hDc : diagBlock4 x y ∈ cartanP 3 := by
    refine ⟨?_, ?_⟩
    · dsimp only [diagBlock4]
      rw [Matrix.IsSymm, blockReindex_transpose, Matrix.fromBlocks_transpose,
        (symBlock2_isSymm _ x).eq, (symBlock2_isSymm _ y).eq, Matrix.transpose_zero]
    · simp only [diagBlock4, blockReindex, Matrix.trace, Matrix.diag,
        ← Equiv.sum_comp fsf22, Fintype.sum_sum_type, Fin.sum_univ_two,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, symBlock2]
      simp
  have hDk : killingForm 3 (diagBlock4 x y) (diagBlock4 x y) = 1 := by
    simp only [killingForm, diagBlock4]
    rw [← blockReindex_mul, Matrix.fromBlocks_multiply]
    simp only [mul_zero, zero_mul, add_zero, zero_add, blockReindex, Matrix.trace, Matrix.diag,
      ← Equiv.sum_comp fsf22, Fintype.sum_sum_type, Fin.sum_univ_two,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂, Matrix.mul_apply, symBlock2]
    norm_num; linarith [hu2]
  obtain ⟨hQt, _⟩ := graphQ_orth (mat2OfVec wL)
  exact ⟨orth_conj_cartanP hQt hDc, (orth_conj_killing hQt).trans hDk⟩

lemma velMap_zero : velMap 0 0 0 = baseA0 := by
  have hm0 : mat2OfVec 0 = 0 := by ext i j; rfl
  have hu0 : uCoord 0 0 = 1 / Real.sqrt 32 := by
    dsimp [uCoord]; norm_num
  simp only [velMap, hm0, graphQ_zero, one_mul, Matrix.transpose_one, mul_one]
  ext i j
  simp only [diagBlock4, hu0, blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    baseA0, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, fsf22_symm_0, fsf22_symm_1,
      fsf22_symm_2, fsf22_symm_3, symBlock2]

lemma velMap_not_inj_iff {wL : Fin 4 → ℝ} {x y : Fin 2 → ℝ}
    (hxy : x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2) :
    ¬ Function.Injective
      (isHermitian_of_isSymm (velMap_mem_sphere (wL := wL) hxy).1.1).eigenvalues ↔
    (x = 0 ∨ y = 0) := by
  set u := uCoord x y
  have hu2 : u ^ 2 = 1 / 32 - (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2) :=
    Real.sq_sqrt (by linarith)
  have hu_gt : 1 / 8 < u := by
    have : (1 / 8 : ℝ) ^ 2 < u ^ 2 := by linarith
    have hunn : 0 ≤ u := Real.sqrt_nonneg _; nlinarith
  set ρx := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  set ρy := Real.sqrt (y 0 ^ 2 + y 1 ^ 2)
  have hρx : ρx ≤ 1 / 16 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 16 by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
  have hρy : ρy ≤ 1 / 16 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 1 / 16 by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  obtain ⟨R₁, hR₁t, hR₁, hM₁⟩ := symBlock2_orth_diag u x
  obtain ⟨R₂, hR₂t, hR₂, hM₂⟩ := symBlock2_orth_diag (-u) y
  let R4 : Mat 3 := blockReindex (Matrix.fromBlocks R₁ 0 0 R₂)
  have hR4t : R4.transpose * R4 = 1 := by
    dsimp [R4]; rw [blockReindex_transpose, ← blockReindex_mul, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    simp [hR₁t, hR₂t, Matrix.fromBlocks_one, blockReindex_one]
  let W : Mat 3 := graphQ (mat2OfVec wL) * R4
  obtain ⟨hQt, _⟩ := graphQ_orth (mat2OfVec wL)
  have hWt : W.transpose * W = 1 := by
    dsimp [W]; rw [Matrix.transpose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (graphQ _).transpose, hQt, one_mul, hR4t]
  let d : Fin 4 → ℝ := fun k =>
    if k = 0 then u + ρx else if k = 1 then u - ρx else if k = 2 then -u + ρy else -u - ρy
  have hdiag : velMap wL x y = W * Matrix.diagonal d * W.transpose := by
    have hD : diagBlock4 x y = R4 * Matrix.diagonal d * R4.transpose := by
      have hMd : Matrix.diagonal d = blockReindex (Matrix.fromBlocks
          (Matrix.diagonal fun i : Fin 2 => if i = 0 then u + ρx else u - ρx) 0 0
          (Matrix.diagonal fun i : Fin 2 => if i = 0 then -u + ρy else -u - ρy)) := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [d, blockReindex, Matrix.diagonal, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
            fsf22_symm_0, fsf22_symm_1, fsf22_symm_2, fsf22_symm_3]
      rw [hMd]; dsimp [diagBlock4, R4]
      rw [blockReindex_transpose, ← blockReindex_mul, ← blockReindex_mul,
        Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp only [Matrix.transpose_zero, mul_zero, zero_mul, add_zero, zero_add]
      rw [← hM₁, ← hM₂]
    dsimp [velMap, W]; rw [hD, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
  rw [eigenvalues_injective_of_orth_diag (velMap_mem_sphere hxy).1.1 hWt
    (mul_eq_one_comm.mpr hWt) hdiag]
  have hρx0 : ρx = 0 ↔ x = 0 := by
    refine ⟨fun h => ?_, fun h => by simp [ρx, h]⟩
    have h0 : x 0 ^ 2 + x 1 ^ 2 = 0 := by
      have := congr_arg (· ^ 2) h; rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
    ext i; fin_cases i <;> exact sq_eq_zero_iff.mp (by dsimp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
  have hρy0 : ρy = 0 ↔ y = 0 := by
    refine ⟨fun h => ?_, fun h => by simp [ρy, h]⟩
    have h0 : y 0 ^ 2 + y 1 ^ 2 = 0 := by
      have := congr_arg (· ^ 2) h; rwa [Real.sq_sqrt (by positivity), zero_pow two_ne_zero] at this
    ext i; fin_cases i <;> exact sq_eq_zero_iff.mp (by dsimp; nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)])
  constructor
  · intro hni
    by_contra hboth
    have hxne : ρx ≠ 0 := fun h => hboth (Or.inl (hρx0.mp h))
    have hyne : ρy ≠ 0 := fun h => hboth (Or.inr (hρy0.mp h))
    have hxp : 0 < ρx := lt_of_le_of_ne (Real.sqrt_nonneg _) hxne.symm
    have hyp : 0 < ρy := lt_of_le_of_ne (Real.sqrt_nonneg _) hyne.symm
    apply hni; intro a b hab
    have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    have hb4 : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> simp
    rcases ha4 with rfl | rfl | rfl | rfl <;> rcases hb4 with rfl | rfl | rfl | rfl <;>
      (try rfl) <;> (exfalso; simp only [d, ↓reduceIte, one_ne_zero,
        show (2 : Fin 4) ≠ 0 from Fin.ne_of_val_ne (by norm_num),
        show (2 : Fin 4) ≠ 1 from Fin.ne_of_val_ne (by norm_num),
        show (3 : Fin 4) ≠ 0 from Fin.ne_of_val_ne (by norm_num),
        show (3 : Fin 4) ≠ 1 from Fin.ne_of_val_ne (by norm_num),
        show (3 : Fin 4) ≠ 2 from Fin.ne_of_val_ne (by norm_num)] at hab; linarith)
  · rintro (rfl | rfl) hinj
    · have : (0 : Fin 4) = 1 := hinj (by simp [d, hρx0.mpr rfl])
      exact absurd (congr_arg Fin.val this) (by norm_num)
    · have : (2 : Fin 4) = 3 := hinj (by simp [d, hρy0.mpr rfl])
      exact absurd (congr_arg Fin.val this) (by norm_num)

lemma symBlock2_pos_quad {c : ℝ} {x : Fin 2 → ℝ}
    (hc : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) < c) {v : Fin 2 → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (symBlock2 c x).mulVec v := by
  obtain ⟨R, _, hR, hM⟩ := symBlock2_orth_diag c x
  set ρ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
  let w := R.transpose.mulVec v
  have hw : w ≠ 0 := fun h0 => hv (by
    have := congr_arg R.mulVec h0
    rwa [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, Matrix.mulVec_zero] at this)
  have hval : v ⬝ᵥ (symBlock2 c x).mulVec v = (c + ρ) * w 0 ^ 2 + (c - ρ) * w 1 ^ 2 := by
    have hvR : Matrix.vecMul v R = w := by
      ext k; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, w, mul_comm]
    rw [hM, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvR,
      ← Matrix.mulVec_mulVec]
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, w]; ring
  rw [hval]
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have hw2 : 0 < w 0 ^ 2 + w 1 ^ 2 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    by_contra hle; exact hw (funext fun i => sq_eq_zero_iff.mp (by fin_cases i <;> (dsimp; nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)])))
  nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

lemma velMap_injective {w₁ w₂ : Fin 4 → ℝ} {x₁ y₁ x₂ y₂ : Fin 2 → ℝ}
    (h1 : x₁ 0 ^ 2 + x₁ 1 ^ 2 + y₁ 0 ^ 2 + y₁ 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (h2 : x₂ 0 ^ 2 + x₂ 1 ^ 2 + y₂ 0 ^ 2 + y₂ 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2)
    (heq : velMap w₁ x₁ y₁ = velMap w₂ x₂ y₂) :
    w₁ = w₂ ∧ x₁ = x₂ ∧ y₁ = y₂ := by
  let L₁ := mat2OfVec w₁; let L₂ := mat2OfVec w₂
  obtain ⟨hQ₁t, hQ₁⟩ := graphQ_orth L₁
  obtain ⟨hQ₂t, hQ₂⟩ := graphQ_orth L₂
  have hcomm : (graphQ L₂).transpose * graphQ L₁ * diagBlock4 x₁ y₁ =
      diagBlock4 x₂ y₂ * ((graphQ L₂).transpose * graphQ L₁) := by
    calc (graphQ L₂).transpose * graphQ L₁ * diagBlock4 x₁ y₁
        = (graphQ L₂).transpose * (velMap w₁ x₁ y₁) * graphQ L₁ := by
            dsimp [velMap, L₁]
            symm; calc (graphQ L₂).transpose * (graphQ L₁ * diagBlock4 x₁ y₁ * (graphQ L₁).transpose) * graphQ L₁
                = (graphQ L₂).transpose * graphQ L₁ * diagBlock4 x₁ y₁ * ((graphQ L₁).transpose * graphQ L₁) := by simp only [Matrix.mul_assoc]
              _ = (graphQ L₂).transpose * graphQ L₁ * diagBlock4 x₁ y₁ := by rw [hQ₁t, mul_one]
      _ = (graphQ L₂).transpose * (graphQ L₂ * diagBlock4 x₂ y₂ * (graphQ L₂).transpose) *
            graphQ L₁ := by rw [heq]; rfl
      _ = diagBlock4 x₂ y₂ * ((graphQ L₂).transpose * graphQ L₁) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (graphQ L₂).transpose, hQ₂t, one_mul]
  let hP1 := one_add_tr_mul_posDef L₁
  let hP2 : (1 + L₂ * L₂.transpose).PosDef := by
    simpa [Matrix.transpose_transpose] using one_add_tr_mul_posDef L₂.transpose
  let S₁ := invSqrt2 (1 + L₁.transpose * L₁) hP1
  let T₂ := invSqrt2 (1 + L₂ * L₂.transpose) hP2
  let C : Mat2 := T₂ * (L₁ - L₂) * S₁
  have hblock21 : ∀ i j : Fin 2,
      ((graphQ L₂).transpose * graphQ L₁) (fsf22 (Sum.inr i))
        (fsf22 (Sum.inl j)) = C i j := fun i j => by
    dsimp only [graphQ]
    rw [blockReindex_transpose, ← blockReindex_mul, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply]
    simp only [blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Matrix.fromBlocks_apply₂₁, (invSqrt2_isSymm hP2).eq, Matrix.transpose_mul,
      Matrix.transpose_neg, Matrix.transpose_transpose]
    have hme : T₂ * -L₂ * S₁ + T₂ * (L₁ * S₁) = T₂ * (L₁ - L₂) * S₁ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      rw [add_comm, sub_eq_add_neg]
    exact congr_fun (congr_fun hme i) j
  have hsylv : C * symBlock2 (uCoord x₁ y₁) x₁ = symBlock2 (-uCoord x₂ y₂) y₂ * C := by
    ext i j
    have hij := congr_fun (congr_fun hcomm (fsf22 (Sum.inr i)))
      (fsf22 (Sum.inl j))
    let M : Mat 3 := (graphQ L₂).transpose * graphQ L₁
    change (M * diagBlock4 x₁ y₁) (fsf22 (Sum.inr i)) (fsf22 (Sum.inl j)) =
      (diagBlock4 x₂ y₂ * M) (fsf22 (Sum.inr i)) (fsf22 (Sum.inl j)) at hij
    simp only [Matrix.mul_apply, ← Equiv.sum_comp fsf22, Fintype.sum_sum_type] at hij
    have hL0 : ∑ x : Fin 2, M (fsf22 (Sum.inr i)) (fsf22 (Sum.inr x)) *
        diagBlock4 x₁ y₁ (fsf22 (Sum.inr x)) (fsf22 (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [diagBlock4, blockReindex]
    have hR0 : ∑ x : Fin 2, diagBlock4 x₂ y₂ (fsf22 (Sum.inr i)) (fsf22 (Sum.inl x)) *
        M (fsf22 (Sum.inl x)) (fsf22 (Sum.inl j)) = 0 :=
      Finset.sum_eq_zero fun x _ => by simp [diagBlock4, blockReindex]
    rw [hL0, add_zero, hR0, zero_add] at hij
    simpa only [diagBlock4, blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
      M, hblock21, Matrix.mul_apply] using hij
  have hu1 : Real.sqrt (x₁ 0 ^ 2 + x₁ 1 ^ 2) < uCoord x₁ y₁ := by
    have hsq1 : (uCoord x₁ y₁) ^ 2 =
        1 / 32 - (1 / 2) * (x₁ 0 ^ 2 + x₁ 1 ^ 2 + y₁ 0 ^ 2 + y₁ 1 ^ 2) :=
      Real.sq_sqrt (by linarith)
    have hlt : x₁ 0 ^ 2 + x₁ 1 ^ 2 < (uCoord x₁ y₁) ^ 2 := by
      nlinarith [sq_nonneg (y₁ 0), sq_nonneg (y₁ 1)]
    rw [← Real.sqrt_sq (show 0 ≤ uCoord x₁ y₁ from Real.sqrt_nonneg _)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  have hu2 : Real.sqrt (y₂ 0 ^ 2 + y₂ 1 ^ 2) < uCoord x₂ y₂ := by
    have hsq2 : (uCoord x₂ y₂) ^ 2 =
        1 / 32 - (1 / 2) * (x₂ 0 ^ 2 + x₂ 1 ^ 2 + y₂ 0 ^ 2 + y₂ 1 ^ 2) :=
      Real.sq_sqrt (by linarith)
    have hlt : y₂ 0 ^ 2 + y₂ 1 ^ 2 < (uCoord x₂ y₂) ^ 2 := by
      nlinarith [sq_nonneg (x₂ 0), sq_nonneg (x₂ 1)]
    rw [← Real.sqrt_sq (show 0 ≤ uCoord x₂ y₂ from Real.sqrt_nonneg _)]
    exact Real.sqrt_lt_sqrt (by positivity) hlt
  have hC0 : C = 0 := by
    have htr : (C * symBlock2 (uCoord x₁ y₁) x₁ * C.transpose).trace =
        (C.transpose * symBlock2 (-uCoord x₂ y₂) y₂ * C).trace := by
      rw [hsylv, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    have hL_nn : ∀ i : Fin 2, 0 ≤ (C * symBlock2 (uCoord x₁ y₁) x₁ * C.transpose) i i := fun i => by
      let r : Fin 2 → ℝ := fun k => C i k
      have he : (C * symBlock2 (uCoord x₁ y₁) x₁ * C.transpose) i i =
          r ⬝ᵥ (symBlock2 (uCoord x₁ y₁) x₁).mulVec r := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, r,
          Fin.sum_univ_two]; ring
      rw [he]
      by_cases hr : r = 0
      · simp [hr]
      · exact (symBlock2_pos_quad hu1 hr).le
    have hR_np : (C.transpose * symBlock2 (-uCoord x₂ y₂) y₂ * C).trace ≤ 0 := by
      refine Finset.sum_nonpos fun j _ => ?_
      let col : Fin 2 → ℝ := fun k => C k j
      have hneg : symBlock2 (-uCoord x₂ y₂) y₂ = -symBlock2 (uCoord x₂ y₂) (-y₂) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [symBlock2] <;> ring
      have he : (C.transpose * symBlock2 (-uCoord x₂ y₂) y₂ * C) j j =
          -(col ⬝ᵥ (symBlock2 (uCoord x₂ y₂) (-y₂)).mulVec col) := by
        rw [hneg]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, dotProduct,
          Matrix.mulVec, col, Fin.sum_univ_two]; ring
      change (C.transpose * symBlock2 (-uCoord x₂ y₂) y₂ * C) j j ≤ 0; rw [he]
      by_cases hc : col = 0
      · simp [hc]
      · have hu2' : Real.sqrt ((-y₂) 0 ^ 2 + (-y₂) 1 ^ 2) < uCoord x₂ y₂ := by simpa using hu2
        linarith [symBlock2_pos_quad hu2' hc]
    by_contra hne
    have hex : ∃ i : Fin 2, (fun k => C i k) ≠ 0 := by
      by_contra hall
      exact hne (Matrix.ext fun i j =>
        congr_fun (Classical.not_not.mp fun h => hall ⟨i, h⟩) j)
    obtain ⟨i₀, hi₀⟩ := hex
    have hpos_i : 0 < (C * symBlock2 (uCoord x₁ y₁) x₁ * C.transpose) i₀ i₀ := by
      have he : (C * symBlock2 (uCoord x₁ y₁) x₁ * C.transpose) i₀ i₀ =
          (fun k => C i₀ k) ⬝ᵥ (symBlock2 (uCoord x₁ y₁) x₁).mulVec (fun k => C i₀ k) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
          Fin.sum_univ_two]; ring
      rw [he]; exact symBlock2_pos_quad hu1 hi₀
    have hpos_tr : 0 < (C * symBlock2 (uCoord x₁ y₁) x₁ * C.transpose).trace :=
      lt_of_lt_of_le hpos_i (Finset.single_le_sum (fun i _ => hL_nn i) (Finset.mem_univ i₀))
    linarith
  have hLeq : L₁ = L₂ := by
    have hdiff : L₁ - L₂ = 0 := by
      calc L₁ - L₂
          = (NormedSpace.exp ((1 / 2 : ℝ) • symLog _ hP2) * T₂) * (L₁ - L₂) *
              (S₁ * NormedSpace.exp ((1 / 2 : ℝ) • symLog _ hP1)) := by
                rw [(invSqrt2_inv_mul hP2).1, (invSqrt2_inv_mul hP1).2, one_mul, mul_one]
        _ = NormedSpace.exp ((1 / 2 : ℝ) • symLog _ hP2) * C *
              NormedSpace.exp ((1 / 2 : ℝ) • symLog _ hP1) := by
                dsimp [C]; simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hC0, mul_zero, zero_mul]
    exact sub_eq_zero.mp hdiff
  have hw : w₁ = w₂ := by
    ext k
    fin_cases k
    · exact congr_fun (congr_fun hLeq 0) 0
    · exact congr_fun (congr_fun hLeq 0) 1
    · exact congr_fun (congr_fun hLeq 1) 0
    · exact congr_fun (congr_fun hLeq 1) 1
  subst hw
  have hDeq : diagBlock4 x₁ y₁ = diagBlock4 x₂ y₂ := by
    calc diagBlock4 x₁ y₁
        = (graphQ L₁).transpose * (velMap w₁ x₁ y₁) * graphQ L₁ := by
            dsimp [velMap, L₁]; symm; calc (graphQ L₁).transpose * (graphQ L₁ * diagBlock4 x₁ y₁ * (graphQ L₁).transpose) * graphQ L₁
                = ((graphQ L₁).transpose * graphQ L₁) * diagBlock4 x₁ y₁ * ((graphQ L₁).transpose * graphQ L₁) := by simp only [Matrix.mul_assoc]
              _ = diagBlock4 x₁ y₁ := by rw [hQ₁t, one_mul, mul_one]
      _ = (graphQ L₁).transpose * (velMap w₁ x₂ y₂) * graphQ L₁ := by rw [heq]
      _ = diagBlock4 x₂ y₂ := by
            dsimp [velMap, L₁]; calc (graphQ L₁).transpose * (graphQ L₁ * diagBlock4 x₂ y₂ * (graphQ L₁).transpose) * graphQ L₁
                = ((graphQ L₁).transpose * graphQ L₁) * diagBlock4 x₂ y₂ * ((graphQ L₁).transpose * graphQ L₁) := by simp only [Matrix.mul_assoc]
              _ = diagBlock4 x₂ y₂ := by rw [hQ₁t, one_mul, mul_one]
  have hent : ∀ a b : Fin 4, diagBlock4 x₁ y₁ a b = diagBlock4 x₂ y₂ a b :=
    fun a b => congr_fun (congr_fun hDeq a) b
  have h00 := hent 0 0; have h11 := hent 1 1; have h01 := hent 0 1
  have h22 := hent 2 2; have h33 := hent 3 3; have h23 := hent 2 3
  simp only [diagBlock4, blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply,
    fsf22_symm_0, fsf22_symm_1, fsf22_symm_2, fsf22_symm_3, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₂₂, symBlock2, Fin.isValue, one_ne_zero, zero_ne_one,
    and_self, and_false, false_and, ↓reduceIte] at h00 h11 h01 h22 h33 h23
  change uCoord x₁ y₁ + x₁ 0 = uCoord x₂ y₂ + x₂ 0 at h00
  change uCoord x₁ y₁ - x₁ 0 = uCoord x₂ y₂ - x₂ 0 at h11
  change x₁ 1 = x₂ 1 at h01
  change -uCoord x₁ y₁ + y₁ 0 = -uCoord x₂ y₂ + y₂ 0 at h22
  change -uCoord x₁ y₁ - y₁ 0 = -uCoord x₂ y₂ - y₂ 0 at h33
  change y₁ 1 = y₂ 1 at h23
  refine ⟨rfl, ?_, ?_⟩
  · ext i; fin_cases i <;> (dsimp; linarith)
  · ext i; fin_cases i <;> (dsimp; linarith)

/-- Every `A ∈ UnitSphereP 3` with `‖A.1 - baseA0‖ < 1 / 4096` lies in the image of the open box
`{∑ (wL i)^2 < (1/16)^2 ∧ x 0^2 + x 1^2 + y 0^2 + y 1^2 < (1/16)^2}` under `velMap`. -/
lemma blockReindex_quad_inl (M₁ M₂ : Mat2) (v : Fin 2 → ℝ) :
    let vin : Fin 4 → ℝ := fun j => if hj : j.1 < 2 then v ⟨j.1, hj⟩ else 0
    v ⬝ᵥ M₁.mulVec v = vin ⬝ᵥ (blockReindex (Matrix.fromBlocks M₁ 0 0 M₂)).mulVec vin := by
  intro vin
  have h0 : vin 0 = v 0 := dif_pos (by omega)
  have h1 : vin 1 = v 1 := dif_pos (by omega)
  have h2 : vin 2 = 0 := dif_neg (by omega)
  have h3 : vin 3 = 0 := dif_neg (by omega)
  let D : Mat 3 := blockReindex (Matrix.fromBlocks M₁ 0 0 M₂)
  have h00 : D 0 0 = M₁ 0 0 := by
    change Matrix.fromBlocks M₁ 0 0 M₂ (fsf22.symm 0) (fsf22.symm 0) = _; rw [fsf22_symm_0]; rfl
  have h01 : D 0 1 = M₁ 0 1 := by
    change Matrix.fromBlocks M₁ 0 0 M₂ (fsf22.symm 0) (fsf22.symm 1) = _
    rw [fsf22_symm_0, fsf22_symm_1]; rfl
  have h10 : D 1 0 = M₁ 1 0 := by
    change Matrix.fromBlocks M₁ 0 0 M₂ (fsf22.symm 1) (fsf22.symm 0) = _
    rw [fsf22_symm_1, fsf22_symm_0]; rfl
  have h11 : D 1 1 = M₁ 1 1 := by
    change Matrix.fromBlocks M₁ 0 0 M₂ (fsf22.symm 1) (fsf22.symm 1) = _; rw [fsf22_symm_1]; rfl
  have hsum : ∀ r : Fin 4, (D.mulVec vin) r = D r 0 * v 0 + D r 1 * v 1 := fun r => by
    change ∑ s : Fin 4, D r s * vin s = _
    rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
  change ∑ a : Fin 2, v a * (∑ b : Fin 2, M₁ a b * v b) = ∑ r : Fin 4, vin r * (D.mulVec vin) r
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_four,
    h0, h1, h2, h3, hsum 0, hsum 1, h00, h01, h10, h11]
  ring

lemma blockReindex_quad_inr (M₁ M₂ : Mat2) (w : Fin 2 → ℝ) :
    let win : Fin 4 → ℝ := fun j => if hj : j.1 < 2 then 0 else w ⟨j.1 - 2, by omega⟩
    w ⬝ᵥ M₂.mulVec w = win ⬝ᵥ (blockReindex (Matrix.fromBlocks M₁ 0 0 M₂)).mulVec win := by
  intro win
  have h0 : win 0 = 0 := dif_pos (by omega)
  have h1 : win 1 = 0 := dif_pos (by omega)
  have h2 : win 2 = w 0 := dif_neg (by omega)
  have h3 : win 3 = w 1 := dif_neg (by omega)
  let D : Mat 3 := blockReindex (Matrix.fromBlocks M₁ 0 0 M₂)
  have h22 : D 2 2 = M₂ 0 0 := by
    change Matrix.fromBlocks M₁ 0 0 M₂ (fsf22.symm 2) (fsf22.symm 2) = _; rw [fsf22_symm_2]; rfl
  have h23 : D 2 3 = M₂ 0 1 := by
    change Matrix.fromBlocks M₁ 0 0 M₂ (fsf22.symm 2) (fsf22.symm 3) = _
    rw [fsf22_symm_2, fsf22_symm_3]; rfl
  have h32 : D 3 2 = M₂ 1 0 := by
    change Matrix.fromBlocks M₁ 0 0 M₂ (fsf22.symm 3) (fsf22.symm 2) = _
    rw [fsf22_symm_3, fsf22_symm_2]; rfl
  have h33 : D 3 3 = M₂ 1 1 := by
    change Matrix.fromBlocks M₁ 0 0 M₂ (fsf22.symm 3) (fsf22.symm 3) = _; rw [fsf22_symm_3]; rfl
  have hsum : ∀ r : Fin 4, (D.mulVec win) r = D r 2 * w 0 + D r 3 * w 1 := fun r => by
    change ∑ s : Fin 4, D r s * win s = _
    rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
  change ∑ a : Fin 2, w a * (∑ b : Fin 2, M₂ a b * w b) = ∑ r : Fin 4, win r * (D.mulVec win) r
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_four,
    h0, h1, h2, h3, hsum 2, hsum 3, h22, h23, h32, h33]
  ring

lemma killingForm_symBlock2_eq (u : ℝ) (x y : Fin 2 → ℝ)
    (hk : killingForm 3 (blockReindex (Matrix.fromBlocks (symBlock2 u x) 0 0 (symBlock2 (-u) y)))
      (blockReindex (Matrix.fromBlocks (symBlock2 u x) 0 0 (symBlock2 (-u) y))) = 1) :
    u ^ 2 = 1 / 32 - (1 / 2) * (x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2) := by
  simp [killingForm, blockReindex, Matrix.trace, Matrix.diag,
    ← Equiv.sum_comp fsf22, Fin.sum_univ_two, Matrix.mul_apply, symBlock2] at hk
  linarith [hk]

lemma symBlock2_entries_small {c r : ℝ} {z : Fin 2 → ℝ}
    (hq : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 → |v ⬝ᵥ (symBlock2 c z).mulVec v - r| < 1 / 200) :
    |c - r| < 1 / 200 ∧ |z 0| < 1 / 200 ∧ |z 1| < 1 / 100 := by
  have he : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      |(a ^ 2 + b ^ 2) * c + (a ^ 2 - b ^ 2) * z 0 + 2 * a * b * z 1 - r| < 1 / 200 :=
    fun a b hab => by
      have h := hq (fun i => if i = 0 then a else b) (by
        simp only [one_ne_zero, ↓reduceIte]; exact hab)
      have heq : (fun i : Fin 2 => if i = 0 then a else b) ⬝ᵥ
          (symBlock2 c z).mulVec (fun i => if i = 0 then a else b) =
          (a ^ 2 + b ^ 2) * c + (a ^ 2 - b ^ 2) * z 0 + 2 * a * b * z 1 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, symBlock2,
          one_ne_zero, zero_ne_one, and_self, and_false, false_and, ↓reduceIte]
        ring
      rwa [heq] at h
  have h10 := he 1 0 (by norm_num)
  have h01 := he 0 1 (by norm_num)
  have hs : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdd := he (1 / Real.sqrt 2) (1 / Real.sqrt 2) hs
  have hdd_eq : 2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / Real.sqrt 2) ^ 2 := (sq _).symm
    linarith [hs]
  rw [hs, one_mul, sub_self, zero_mul, add_zero, hdd_eq, one_mul] at hdd
  rw [abs_lt] at h10 h01 hdd
  exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩,
         abs_lt.mpr ⟨by linarith, by linarith⟩,
         abs_lt.mpr ⟨by linarith, by linarith⟩⟩

lemma orth_vec_sq_sum_and_quad {A U : Mat 3} {lam : Fin 4 → ℝ}
    (hU : U * U.transpose = 1) (hsp : A = U * Matrix.diagonal lam * U.transpose)
    {z : Fin 4 → ℝ} (hz : z ⬝ᵥ z = 1) :
    (∑ k : Fin 4, (U.transpose.mulVec z k) ^ 2 = 1) ∧
    (z ⬝ᵥ A.mulVec z = ∑ k : Fin 4, (U.transpose.mulVec z k) ^ 2 * lam k) := by
  let d : Fin 4 → ℝ := U.transpose.mulVec z
  have hvU : Matrix.vecMul z U = d := funext fun k => by
    simp only [Matrix.vecMul, d, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  refine ⟨?_, ?_⟩
  · have h1 : d ⬝ᵥ d = z ⬝ᵥ z := by
      calc d ⬝ᵥ d = Matrix.vecMul z U ⬝ᵥ U.transpose.mulVec z := by rw [hvU]
        _ = z ⬝ᵥ z := by
          rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    simpa only [d, dotProduct, ← sq] using h1.trans hz
  · rw [hsp, Matrix.mul_assoc]
    calc z ⬝ᵥ (U * (Matrix.diagonal lam * U.transpose)).mulVec z
        = Matrix.vecMul z U ⬝ᵥ (Matrix.diagonal lam).mulVec d := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
      _ = ∑ k : Fin 4, (d k) ^ 2 * lam k := by
          rw [hvU]; simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun k _ => by ring

lemma orth_quad_eq (Q A : Mat 3) (u : Fin 4 → ℝ) :
    (Q.mulVec u) ⬝ᵥ A.mulVec (Q.mulVec u) = u ⬝ᵥ (Q.transpose * A * Q).mulVec u := by
  have hv : Matrix.vecMul u Q.transpose = Q.mulVec u := funext fun r => by
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  calc (Q.mulVec u) ⬝ᵥ A.mulVec (Q.mulVec u)
      = Matrix.vecMul u Q.transpose ⬝ᵥ A.mulVec (Q.mulVec u) := by rw [hv]
    _ = u ⬝ᵥ (Q.transpose * A * Q).mulVec u := by
        simp only [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma velMap_surj_spectrum (A : UnitSphereP 3) (hA : ‖A.1 - baseA0‖ < 1 / 4096) :
    let hH : Matrix.IsHermitian A.1 := isHermitian_of_isSymm A.2.1.1
    let U : Mat 3 := (hH.eigenvectorUnitary : Mat 3)
    let lam : Fin 4 → ℝ := hH.eigenvalues
    let col : Fin 4 → Fin 4 → ℝ := fun k j => U j k
    (U * U.transpose = 1) ∧
    (∀ k₁ k₂ : Fin 4, col k₁ ⬝ᵥ col k₂ = if k₁ = k₂ then 1 else 0) ∧
    (∀ k j : Fin 4, |col k j| ≤ 1) ∧
    (∀ k : Fin 4, A.1.mulVec (col k) = lam k • col k) ∧
    (∀ k : Fin 4, 0 < lam k → |lam k - 1 / Real.sqrt 32| < 1 / 200) ∧
    (∀ k : Fin 4, lam k ≤ 0 → |lam k + 1 / Real.sqrt 32| < 1 / 200) ∧
    (∀ k : Fin 4, 0 < lam k → ∀ j : Fin 4, ¬ j.1 < 2 → |col k j| < 1 / 128) ∧
    (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ 0 < lam k₁ ∧ 0 < lam k₂ ∧
      ∀ k : Fin 4, 0 < lam k → k = k₁ ∨ k = k₂) := by
  have hc0_lo : (1 / 6 : ℝ) < 1 / Real.sqrt 32 := by
    have hs : (0 : ℝ) < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ (by norm_num) hs]; simp only [one_mul]
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 6 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc0_hi : 1 / Real.sqrt 32 < (1 / 5 : ℝ) := by
    have hs : (0 : ℝ) < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_lt_div_iff₀ hs (by norm_num)]; simp only [one_mul]
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 5 by norm_num)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  let hH := isHermitian_of_isSymm A.2.1.1
  let U : Mat 3 := hH.eigenvectorUnitary
  obtain ⟨hUt, hU⟩ := orth_of_eigenvectorUnitary hH
  let lam := hH.eigenvalues
  let col : Fin 4 → Fin 4 → ℝ := fun k j => U j k
  have hcol_dot : ∀ k₁ k₂ : Fin 4, col k₁ ⬝ᵥ col k₂ = if k₁ = k₂ then 1 else 0 := fun k₁ k₂ => by
    have : (U.transpose * U) k₁ k₂ = (1 : Mat 3) k₁ k₂ := by rw [hUt]
    simpa [Matrix.mul_apply, Matrix.one_apply, dotProduct, col] using this
  have hcol_abs : ∀ k j : Fin 4, |col k j| ≤ 1 := fun k j => by
    rw [← sq_le_one_iff_abs_le_one]
    have h1 : ∑ r : Fin 4, (col k r) ^ 2 = 1 := by
      simpa [dotProduct, sq] using hcol_dot k k
    rw [← h1]
    exact Finset.single_le_sum (f := fun r => (col k r) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hcol_eig : ∀ k : Fin 4, A.1.mulVec (col k) = lam k • col k := fun k => by
    have hsp : A.1 = U * Matrix.diagonal lam * U.transpose := spectral_real hH
    have hUk : U.transpose.mulVec (col k) = Pi.single k 1 := by
      ext r; simpa [Matrix.mulVec, Pi.single_apply] using hcol_dot r k
    calc A.1.mulVec (col k)
        = (U * Matrix.diagonal lam * U.transpose).mulVec (col k) :=
            congr_arg (fun M => M.mulVec (col k)) hsp
      _ = U.mulVec ((Matrix.diagonal lam).mulVec (Pi.single k 1)) := by
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hUk]
      _ = lam k • col k := by
            have hd : (Matrix.diagonal lam).mulVec (Pi.single k 1) = Pi.single k (lam k) := by
              ext r; simp only [Matrix.mulVec_diagonal, Pi.single_apply, mul_ite, mul_one, mul_zero]
              split_ifs with h <;> simp [h]
            rw [hd]; ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply, col, mul_comm]
  have hdiff_mv : ∀ k j : Fin 4, |((A.1 - baseA0).mulVec (col k)) j| < 1 / 1024 := fun k j => by
    have hle : |∑ r : Fin 4, (A.1 - baseA0) j r * col k r| ≤ 4 * ‖A.1 - baseA0‖ := by
      calc |∑ r : Fin 4, (A.1 - baseA0) j r * col k r|
          ≤ ∑ r : Fin 4, |(A.1 - baseA0) j r| * |col k r| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun r _ => (abs_mul _ _).le)
        _ ≤ ∑ _r : Fin 4, ‖A.1 - baseA0‖ * 1 := Finset.sum_le_sum fun r _ =>
            mul_le_mul (abs_entry_le_frob _ j r) (hcol_abs k r) (abs_nonneg _) (norm_nonneg _)
        _ = 4 * ‖A.1 - baseA0‖ := by simp
    change |∑ r : Fin 4, (A.1 - baseA0) j r * col k r| < 1 / 1024
    linarith
  have hsmall_bot : ∀ k : Fin 4, 0 < lam k → ∀ j : Fin 4, ¬ j.1 < 2 →
      |col k j| < 1 / 128 := fun k hk j hj => by
    have hmv : ((A.1 - baseA0).mulVec (col k)) j = (lam k + 1 / Real.sqrt 32) * col k j := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, hcol_eig k, Pi.smul_apply, smul_eq_mul]
      simp only [baseA0, Matrix.mulVec_diagonal, hj, ↓reduceIte]; ring
    have hd := hdiff_mv k j; rw [hmv, abs_mul, abs_of_pos (by linarith)] at hd
    have : (1 / 6 : ℝ) * |col k j| ≤ (lam k + 1 / Real.sqrt 32) * |col k j| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hsmall_top : ∀ k : Fin 4, lam k ≤ 0 → ∀ j : Fin 4, j.1 < 2 →
      |col k j| < 1 / 128 := fun k hk j hj => by
    have hmv : ((A.1 - baseA0).mulVec (col k)) j = (lam k - 1 / Real.sqrt 32) * col k j := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, hcol_eig k, Pi.smul_apply, smul_eq_mul]
      simp only [baseA0, Matrix.mulVec_diagonal, hj, ↓reduceIte]; ring
    have hd := hdiff_mv k j; rw [hmv, abs_mul, abs_of_neg (by linarith)] at hd
    have : (1 / 6 : ℝ) * |col k j| ≤ (-(lam k - 1 / Real.sqrt 32)) * |col k j| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith
  have hlam_pos_close : ∀ k : Fin 4, 0 < lam k → |lam k - 1 / Real.sqrt 32| < 1 / 200 :=
    fun k hk => by
      have hray : lam k - col k ⬝ᵥ baseA0.mulVec (col k) =
          col k ⬝ᵥ (A.1 - baseA0).mulVec (col k) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, hcol_eig k, dotProduct_smul, smul_eq_mul,
          hcol_dot k k, if_pos rfl, mul_one]
      have hrbd : |col k ⬝ᵥ (A.1 - baseA0).mulVec (col k)| ≤ 1 / 256 := by
        calc |∑ j : Fin 4, col k j * ((A.1 - baseA0).mulVec (col k)) j|
            ≤ ∑ j : Fin 4, |col k j| * |((A.1 - baseA0).mulVec (col k)) j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => (abs_mul _ _).le)
          _ ≤ ∑ _j : Fin 4, 1 * (1 / 1024 : ℝ) := Finset.sum_le_sum fun j _ =>
              mul_le_mul (hcol_abs k j) (hdiff_mv k j).le (abs_nonneg _) zero_le_one
          _ = 1 / 256 := by simp; norm_num
      have hbase : col k ⬝ᵥ baseA0.mulVec (col k) - 1 / Real.sqrt 32 =
          -(2 * (1 / Real.sqrt 32) * (col k 2 ^ 2 + col k 3 ^ 2)) := by
        have hn : col k 0 ^ 2 + col k 1 ^ 2 + col k 2 ^ 2 + col k 3 ^ 2 = 1 := by
          have := hcol_dot k k; rw [if_pos rfl] at this; dsimp only [dotProduct] at this; rw [Fin.sum_univ_four] at this; linarith [sq (col k 0), sq (col k 1), sq (col k 2), sq (col k 3)]
        dsimp only [dotProduct]; rw [Fin.sum_univ_four]; simp only [baseA0, Matrix.mulVec_diagonal]; dsimp; nlinarith
      have hc2 : col k 2 ^ 2 < (1 / 128 : ℝ) ^ 2 :=
        by rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)]; exact hsmall_bot k hk 2 (by dsimp; omega)
      have hc3 : col k 3 ^ 2 < (1 / 128 : ℝ) ^ 2 :=
        by rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)]; exact hsmall_bot k hk 3 (by dsimp; omega)
      rw [abs_le] at hrbd; rw [abs_lt]
      constructor <;> nlinarith
  have hlam_neg_close : ∀ k : Fin 4, lam k ≤ 0 → |lam k + 1 / Real.sqrt 32| < 1 / 200 :=
    fun k hk => by
      have hray : lam k - col k ⬝ᵥ baseA0.mulVec (col k) =
          col k ⬝ᵥ (A.1 - baseA0).mulVec (col k) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, hcol_eig k, dotProduct_smul, smul_eq_mul,
          hcol_dot k k, if_pos rfl, mul_one]
      have hrbd : |col k ⬝ᵥ (A.1 - baseA0).mulVec (col k)| ≤ 1 / 256 := by
        calc |∑ j : Fin 4, col k j * ((A.1 - baseA0).mulVec (col k)) j|
            ≤ ∑ j : Fin 4, |col k j| * |((A.1 - baseA0).mulVec (col k)) j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => (abs_mul _ _).le)
          _ ≤ ∑ _j : Fin 4, 1 * (1 / 1024 : ℝ) := Finset.sum_le_sum fun j _ =>
              mul_le_mul (hcol_abs k j) (hdiff_mv k j).le (abs_nonneg _) zero_le_one
          _ = 1 / 256 := by simp; norm_num
      have hbase : col k ⬝ᵥ baseA0.mulVec (col k) + 1 / Real.sqrt 32 =
          2 * (1 / Real.sqrt 32) * (col k 0 ^ 2 + col k 1 ^ 2) := by
        have hn : col k 0 ^ 2 + col k 1 ^ 2 + col k 2 ^ 2 + col k 3 ^ 2 = 1 := by
          have := hcol_dot k k; rw [if_pos rfl] at this; dsimp only [dotProduct] at this; rw [Fin.sum_univ_four] at this; linarith [sq (col k 0), sq (col k 1), sq (col k 2), sq (col k 3)]
        dsimp only [dotProduct]; rw [Fin.sum_univ_four]; simp only [baseA0, Matrix.mulVec_diagonal]; dsimp; nlinarith
      have hc0 : col k 0 ^ 2 < (1 / 128 : ℝ) ^ 2 :=
        by rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)]; exact hsmall_top k hk 0 (by dsimp; omega)
      have hc1 : col k 1 ^ 2 < (1 / 128 : ℝ) ^ 2 :=
        by rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)]; exact hsmall_top k hk 1 (by dsimp; omega)
      rw [abs_le] at hrbd; rw [abs_lt]
      constructor <;> nlinarith
  -- Count positive eigenvalues: exactly 2
  classical
  let Sp : Finset (Fin 4) := Finset.univ.filter (fun k => 0 < lam k)
  let Sm : Finset (Fin 4) := Finset.univ.filter (fun k => ¬ 0 < lam k)
  have hrow_sq : ∀ j : Fin 4, ∑ k : Fin 4, (col k j) ^ 2 = 1 := fun j => by
    have : (U * U.transpose) j j = 1 := by rw [hU, Matrix.one_apply_eq]
    simpa [Matrix.mul_apply, col, sq] using this
  have hcard_p : Sp.card = 2 := by
    have hsum_card : Sp.card + Sm.card = 4 := by
      have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 4)))
        (fun k => 0 < lam k)
      simpa [Sp, Sm] using this
    have htop2 : (2 : ℝ) ≤ (Sp.card : ℝ) + (Sm.card : ℝ) * (1 / 64) := by
      have h2 : ∑ k : Fin 4, (col k 0 ^ 2 + col k 1 ^ 2) = 2 := by
        rw [Finset.sum_add_distrib, hrow_sq 0, hrow_sq 1]; norm_num
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 4 => 0 < lam k)] at h2
      have h1 : ∑ k ∈ Sp, (col k 0 ^ 2 + col k 1 ^ 2) ≤ (Sp.card : ℝ) := by
        calc ∑ k ∈ Sp, (col k 0 ^ 2 + col k 1 ^ 2)
            ≤ ∑ _k ∈ Sp, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
              have hn := hcol_dot k k
              rw [if_pos rfl] at hn; dsimp only [dotProduct] at hn; rw [Fin.sum_univ_four] at hn
              nlinarith [sq_nonneg (col k 2), sq_nonneg (col k 3)]
          _ = (Sp.card : ℝ) := by simp
      have h2' : ∑ k ∈ Sm, (col k 0 ^ 2 + col k 1 ^ 2) ≤ (Sm.card : ℝ) * (1 / 64) := by
        calc ∑ k ∈ Sm, (col k 0 ^ 2 + col k 1 ^ 2)
            ≤ ∑ _k ∈ Sm, (1 / 64 : ℝ) := Finset.sum_le_sum fun k hk => by
              have hle : lam k ≤ 0 := not_lt.mp (Finset.mem_filter.mp hk).2
              have a0 : col k 0 ^ 2 < (1 / 128 : ℝ) ^ 2 := by
                rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)]; exact hsmall_top k hle 0 (by dsimp; omega)
              have a1 : col k 1 ^ 2 < (1 / 128 : ℝ) ^ 2 := by
                rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)]; exact hsmall_top k hle 1 (by dsimp; omega)
              linarith
          _ = (Sm.card : ℝ) * (1 / 64) := by simp
      linarith
    have hbot2 : (2 : ℝ) ≤ (Sm.card : ℝ) + (Sp.card : ℝ) * (1 / 64) := by
      have h2 : ∑ k : Fin 4, (col k 2 ^ 2 + col k 3 ^ 2) = 2 := by
        rw [Finset.sum_add_distrib, hrow_sq 2, hrow_sq 3]; norm_num
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin 4 => 0 < lam k)] at h2
      have h1 : ∑ k ∈ Sm, (col k 2 ^ 2 + col k 3 ^ 2) ≤ (Sm.card : ℝ) := by
        calc ∑ k ∈ Sm, (col k 2 ^ 2 + col k 3 ^ 2)
            ≤ ∑ _k ∈ Sm, (1 : ℝ) := Finset.sum_le_sum fun k _ => by
              have hn := hcol_dot k k
              rw [if_pos rfl] at hn; dsimp only [dotProduct] at hn; rw [Fin.sum_univ_four] at hn
              nlinarith [sq_nonneg (col k 0), sq_nonneg (col k 1)]
          _ = (Sm.card : ℝ) := by simp
      have h2' : ∑ k ∈ Sp, (col k 2 ^ 2 + col k 3 ^ 2) ≤ (Sp.card : ℝ) * (1 / 64) := by
        calc ∑ k ∈ Sp, (col k 2 ^ 2 + col k 3 ^ 2)
            ≤ ∑ _k ∈ Sp, (1 / 64 : ℝ) := Finset.sum_le_sum fun k hk => by
              have hgt : 0 < lam k := (Finset.mem_filter.mp hk).2
              have a2 : col k 2 ^ 2 < (1 / 128 : ℝ) ^ 2 := by
                rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)]; exact hsmall_bot k hgt 2 (by dsimp; omega)
              have a3 : col k 3 ^ 2 < (1 / 128 : ℝ) ^ 2 := by
                rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 128 by norm_num)]; exact hsmall_bot k hgt 3 (by dsimp; omega)
              linarith
          _ = (Sp.card : ℝ) * (1 / 64) := by simp
      linarith
    have hsum_r : (Sp.card : ℝ) + (Sm.card : ℝ) = 4 := by exact_mod_cast hsum_card
    have hge : (1 : ℝ) < (Sp.card : ℝ) := by linarith
    have hle : (Sp.card : ℝ) < (3 : ℝ) := by linarith
    have hge' : 1 < Sp.card := by exact_mod_cast hge
    have hle' : Sp.card < 3 := by exact_mod_cast hle
    omega
  obtain ⟨k₁, k₂, hk12, hSp_eq⟩ := Finset.card_eq_two.mp hcard_p
  have hk1_pos : 0 < lam k₁ :=
    (Finset.mem_filter.mp (by rw [hSp_eq]; exact Finset.mem_insert_self k₁ {k₂} : k₁ ∈ Sp)).2
  have hk2_pos : 0 < lam k₂ :=
    (Finset.mem_filter.mp (by rw [hSp_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k₂) : k₂ ∈ Sp)).2
  refine ⟨hU, hcol_dot, hcol_abs, hcol_eig, hlam_pos_close, hlam_neg_close, hsmall_bot,
    k₁, k₂, hk12, hk1_pos, hk2_pos, fun k hk => ?_⟩
  have hmem : k ∈ Sp := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
  rw [hSp_eq] at hmem
  rcases Finset.mem_insert.mp hmem with rfl | h2
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_singleton.mp h2)

lemma velMap_surj_ball (A : UnitSphereP 3) (hA : ‖A.1 - baseA0‖ < 1 / 4096) :
    ∃ (wL : Fin 4 → ℝ) (x y : Fin 2 → ℝ),
      (∑ i : Fin 4, (wL i) ^ 2 < (1 / 16 : ℝ) ^ 2) ∧
      (x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 < (1 / 16 : ℝ) ^ 2) ∧
      velMap wL x y = A.1 := by
  let hH : Matrix.IsHermitian A.1 := isHermitian_of_isSymm A.2.1.1
  let U : Mat 3 := (hH.eigenvectorUnitary : Mat 3)
  let lam : Fin 4 → ℝ := hH.eigenvalues
  let col : Fin 4 → Fin 4 → ℝ := fun k j => U j k
  obtain ⟨hU, hcol_dot, hcol_abs, hcol_eig, hlam_pos_close, hlam_neg_close, hsmall_bot,
    k₁, k₂, hk12, hk1_pos, hk2_pos, hpos_cases⟩ := velMap_surj_spectrum A hA
  let kp : Fin 2 → Fin 4 := fun b => if b = 0 then k₁ else k₂
  let E₁ : Mat2 := fun a b => col (kp b) ⟨a.1, by omega⟩
  let E₂ : Mat2 := fun a b => col (kp b) ⟨2 + a.1, by omega⟩
  have hE₂_lt : ∀ a b : Fin 2, |E₂ a b| < 1 / 128 := fun a b => by
    have hpos : 0 < lam (kp b) := by
      fin_cases b
      · exact hk1_pos
      · exact hk2_pos
    exact hsmall_bot (kp b) hpos ⟨2 + a.1, by omega⟩ (by dsimp; omega)
  have hE₁_le : ∀ a b : Fin 2, |E₁ a b| ≤ 1 := fun a b => hcol_abs _ _
  have hEE : E₁.transpose * E₁ + E₂.transpose * E₂ = 1 := by
    ext a b
    have hd := hcol_dot (kp a) (kp b)
    have hiff : kp a = kp b ↔ a = b := by
      fin_cases a <;> fin_cases b <;> simp [kp, hk12, hk12.symm]
    simp only [hiff] at hd
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, Matrix.one_apply]
    change (col (kp a) 0 * col (kp b) 0 + col (kp a) 1 * col (kp b) 1) +
      (col (kp a) 2 * col (kp b) 2 + col (kp a) 3 * col (kp b) 3) = if a = b then 1 else 0
    simp only [dotProduct, Fin.sum_univ_four] at hd
    linarith [hd]
  have hdetE₁ : (1 / 2 : ℝ) < |E₁.det| := by
    have hG : E₁.transpose * E₁ = 1 - E₂.transpose * E₂ := eq_sub_of_add_eq hEE
    have hE₂sq : ∀ a b : Fin 2, |(E₂.transpose * E₂) a b| < 1 / 4096 := fun a b => by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
      have h0 : |E₂ 0 a * E₂ 0 b| < (1 / 128) * (1 / 128) := by
        rw [abs_mul]; exact mul_lt_mul'' (hE₂_lt 0 a) (hE₂_lt 0 b) (abs_nonneg _) (abs_nonneg _)
      have h1 : |E₂ 1 a * E₂ 1 b| < (1 / 128) * (1 / 128) := by
        rw [abs_mul]; exact mul_lt_mul'' (hE₂_lt 1 a) (hE₂_lt 1 b) (abs_nonneg _) (abs_nonneg _)
      linarith [abs_add_le (E₂ 0 a * E₂ 0 b) (E₂ 1 a * E₂ 1 b)]
    have hdsq : (E₁.det) ^ 2 = (E₁.transpose * E₁).det := by
      rw [Matrix.det_mul, Matrix.det_transpose, sq]
    have hg00 := hE₂sq 0 0; have hg11 := hE₂sq 1 1; have hg01 := hE₂sq 0 1; have hg10 := hE₂sq 1 0
    rw [abs_lt] at hg00 hg11 hg01 hg10
    have hdetG : (1 / 2 : ℝ) < (E₁.transpose * E₁).det := by
      rw [hG, Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.one_apply, one_ne_zero, zero_ne_one, ↓reduceIte]
      nlinarith
    have : (1 / 2 : ℝ) ^ 2 < |E₁.det| ^ 2 := by rw [sq_abs, hdsq]; linarith
    exact (abs_lt_of_sq_lt_sq' this (by positivity)).2
  have hdet_ne : E₁.det ≠ 0 := fun h0 => by simp [h0] at hdetE₁; linarith
  let E₁i : Mat2 := fun a b =>
    (1 / E₁.det) * (if a = 0 ∧ b = 0 then E₁ 1 1 else if a = 0 ∧ b = 1 then -E₁ 0 1
      else if a = 1 ∧ b = 0 then -E₁ 1 0 else E₁ 0 0)
  have hE₁_mul : E₁ * E₁i = 1 := by
    have hdet2 : E₁.det = E₁ 0 0 * E₁ 1 1 - E₁ 0 1 * E₁ 1 0 := Matrix.det_fin_two E₁
    ext a b; rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
    have hdi : (E₁.det)⁻¹ * E₁.det = 1 := inv_mul_cancel₀ hdet_ne
    have hc00 : E₁ 0 0 * (1 / E₁.det * E₁ 1 1) + E₁ 0 1 * (1 / E₁.det * -E₁ 1 0) = 1 := by
      calc E₁ 0 0 * (1 / E₁.det * E₁ 1 1) + E₁ 0 1 * (1 / E₁.det * -E₁ 1 0)
          = (E₁.det)⁻¹ * (E₁ 0 0 * E₁ 1 1 - E₁ 0 1 * E₁ 1 0) := by rw [one_div]; ring
        _ = 1 := by rw [← hdet2, hdi]
    have hc11 : E₁ 1 0 * (1 / E₁.det * -E₁ 0 1) + E₁ 1 1 * (1 / E₁.det * E₁ 0 0) = 1 := by
      calc E₁ 1 0 * (1 / E₁.det * -E₁ 0 1) + E₁ 1 1 * (1 / E₁.det * E₁ 0 0)
          = (E₁.det)⁻¹ * (E₁ 0 0 * E₁ 1 1 - E₁ 0 1 * E₁ 1 0) := by rw [one_div]; ring
        _ = 1 := by rw [← hdet2, hdi]
    fin_cases a <;> fin_cases b
    · simpa [E₁i] using hc00
    · dsimp [E₁i]; ring
    · dsimp [E₁i]; ring
    · simpa [E₁i] using hc11
  have hE₁i_mul : E₁i * E₁ = 1 := mul_eq_one_comm.mpr hE₁_mul
  have hE₁i_le : ∀ a b : Fin 2, |E₁i a b| ≤ 2 := fun a b => by
    have hinv : |1 / E₁.det| ≤ 2 := by
      rw [one_div, abs_inv]; exact (inv_le_iff_one_le_mul₀ (by linarith)).mpr (by linarith)
    have hent : |if a = 0 ∧ b = 0 then E₁ 1 1 else if a = 0 ∧ b = 1 then -E₁ 0 1
        else if a = 1 ∧ b = 0 then -E₁ 1 0 else E₁ 0 0| ≤ 1 := by
      fin_cases a <;> fin_cases b <;> simp [hE₁_le]
    dsimp [E₁i]; rw [abs_mul]
    calc |1 / E₁.det| * _ ≤ 2 * 1 := mul_le_mul hinv hent (abs_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  let L : Mat2 := E₂ * E₁i
  have hL_lt : ∀ a b : Fin 2, |L a b| < 1 / 32 := fun a b => by
    simp only [L, Matrix.mul_apply, Fin.sum_univ_two]
    have h0 : |E₂ a 0 * E₁i 0 b| < (1 / 128) * 2 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hE₁i_le 0 b) (abs_nonneg _))
        (mul_lt_mul_of_pos_right (hE₂_lt a 0) zero_lt_two)
    have h1 : |E₂ a 1 * E₁i 1 b| < (1 / 128) * 2 := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hE₁i_le 1 b) (abs_nonneg _))
        (mul_lt_mul_of_pos_right (hE₂_lt a 1) zero_lt_two)
    linarith [abs_add_le (E₂ a 0 * E₁i 0 b) (E₂ a 1 * E₁i 1 b)]
  let wL : Fin 4 → ℝ := fun k =>
    if k = 0 then L 0 0 else if k = 1 then L 0 1 else if k = 2 then L 1 0 else L 1 1
  have hwL_eq : mat2OfVec wL = L := by
    ext a b; fin_cases a <;> fin_cases b <;> rfl
  have hwL_norm : ∑ k : Fin 4, (wL k) ^ 2 < (1 / 16 : ℝ) ^ 2 := by
    have hsq : ∀ a b : Fin 2, (L a b) ^ 2 < (1 / 32 : ℝ) ^ 2 := fun a b =>
      by rw [sq_lt_sq, abs_of_pos (show (0 : ℝ) < 1 / 32 by norm_num)]; exact hL_lt a b
    simp only [Fin.sum_univ_four, wL, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    linarith [hsq 0 0, hsq 0 1, hsq 1 0, hsq 1 1]
  -- Analyze B = Q(L)ᵀ * A * Q(L)
  let Q := graphQ L
  obtain ⟨hQt, hQ⟩ := graphQ_orth L
  let B : Mat 3 := Q.transpose * A.1 * Q
  have hBs : B.IsSymm := (orth_conj_cartanP hQ A.2.1).1
  let hPL := one_add_tr_mul_posDef L
  let S := invSqrt2 (1 + L.transpose * L) hPL
  -- Q maps inl v to ∑_b c_b col (kp b) where c = (E₁i * S).mulVec v
  have hQ_inl : ∀ v : Fin 2 → ℝ,
      let c := (E₁i * S).mulVec v
      Q.mulVec (fun j : Fin 4 => if hj : j.1 < 2 then v ⟨j.1, hj⟩ else 0) =
        c 0 • col k₁ + c 1 • col k₂ := fun v => by
    intro c
    have h1 : E₁.mulVec c = S.mulVec v := by
      dsimp [c]; rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hE₁_mul, one_mul]
    have h2 : E₂.mulVec c = (L * S).mulVec v := by
      dsimp [c, L]; rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    ext j
    have h1j := fun a : Fin 2 => (congr_fun h1 a).symm
    have h2j := fun a : Fin 2 => (congr_fun h2 a).symm
    have h1j' : ∀ a : Fin 2, S a 0 * v 0 + S a 1 * v 1 =
        c 0 * col k₁ ⟨a.1, by omega⟩ + c 1 * col k₂ ⟨a.1, by omega⟩ := fun a => by
      have ha := h1j a
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, E₁, kp,
        one_ne_zero, ↓reduceIte] at ha
      linarith [ha]
    have h2j' : ∀ a : Fin 2, (L * S) a 0 * v 0 + (L * S) a 1 * v 1 =
        c 0 * col k₁ ⟨2 + a.1, by omega⟩ + c 1 * col k₂ ⟨2 + a.1, by omega⟩ := fun a => by
      have ha := h2j a
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, E₂, kp,
        one_ne_zero, ↓reduceIte] at ha
      linarith [ha]
    have hq_entry : ∀ (r : Fin 4), (Q.mulVec (fun i : Fin 4 =>
        if hi : i.1 < 2 then v ⟨i.1, hi⟩ else 0)) r =
        Q r 0 * v 0 + Q r 1 * v 1 := fun r => by
      change ∑ i : Fin 4, Q r i * (if hi : i.1 < 2 then v ⟨i.1, hi⟩ else 0) = _
      rw [Fin.sum_univ_four,
        dif_pos (show (0 : Fin 4).1 < 2 by omega),
        dif_pos (show (1 : Fin 4).1 < 2 by omega),
        dif_neg (show ¬ (2 : Fin 4).1 < 2 by omega),
        dif_neg (show ¬ (3 : Fin 4).1 < 2 by omega)]
      simp only [mul_zero, add_zero]; rfl
    rw [hq_entry j]; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    let T := invSqrt2 (1 + L * L.transpose) (by simpa using one_add_tr_mul_posDef L.transpose)
    have hQ0 : ∀ r, Q r 0 =
        (Matrix.fromBlocks S (-L.transpose * T) (L * S) T) (fsf22.symm r) (Sum.inl 0) := fun r => by
      dsimp only [Q, graphQ, blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply, S, T]
      rw [fsf22_symm_0]
    have hQ1 : ∀ r, Q r 1 =
        (Matrix.fromBlocks S (-L.transpose * T) (L * S) T) (fsf22.symm r) (Sum.inl 1) := fun r => by
      dsimp only [Q, graphQ, blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply, S, T]
      rw [fsf22_symm_1]
    fin_cases j
    · dsimp; rw [hQ0 0, hQ1 0, fsf22_symm_0]; exact h1j' 0
    · dsimp; rw [hQ0 1, hQ1 1, fsf22_symm_1]; exact h1j' 1
    · dsimp; rw [hQ0 2, hQ1 2, fsf22_symm_2]; exact h2j' 0
    · dsimp; rw [hQ0 3, hQ1 3, fsf22_symm_3]; exact h2j' 1
  -- Conversely every col (kp b) is Q.mulVec (inl v) for v = (S⁻¹ * E₁) e_b
  have hcol_in_inl : ∀ b : Fin 2, ∃ v : Fin 2 → ℝ,
      Q.mulVec (fun j : Fin 4 => if hj : j.1 < 2 then v ⟨j.1, hj⟩ else 0) = col (kp b) :=
    fun b => by
      let Si := NormedSpace.exp ((1 / 2 : ℝ) • symLog _ hPL)
      let v : Fin 2 → ℝ := (Si * E₁).mulVec (Pi.single b 1)
      refine ⟨v, ?_⟩
      have hc : (E₁i * S).mulVec v = Pi.single b 1 := by
        dsimp [v]; rw [Matrix.mulVec_mulVec]
        have : E₁i * S * (Si * E₁) = 1 := by
          calc E₁i * S * (Si * E₁) = E₁i * (S * Si) * E₁ := by simp only [Matrix.mul_assoc]
            _ = 1 := by rw [(invSqrt2_inv_mul hPL).2, mul_one, hE₁i_mul]
        rw [this, Matrix.one_mulVec]
      have hq := hQ_inl v; dsimp only at hq; rw [hq, hc]
      fin_cases b <;> simp [kp]
  -- Orthogonality of Q (inr w) with col k₁ and col k₂
  have hQ_dot : ∀ u₁ u₂ : Fin 4 → ℝ, (Q.mulVec u₁) ⬝ᵥ (Q.mulVec u₂) = u₁ ⬝ᵥ u₂ := fun u₁ u₂ => by
    have hv : Matrix.vecMul u₁ Q.transpose = Q.mulVec u₁ := funext fun r => by
      simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [← hv, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQt, Matrix.one_mulVec]
  have hQ_inr_orth : ∀ (w : Fin 2 → ℝ) (b : Fin 2),
      (Q.mulVec (fun j : Fin 4 => if hj : j.1 < 2 then 0 else w ⟨j.1 - 2, by omega⟩)) ⬝ᵥ
        col (kp b) = 0 := fun w b => by
    obtain ⟨v, hv⟩ := hcol_in_inl b
    rw [← hv, hQ_dot]
    simp [dotProduct, Fin.sum_univ_four]
  -- B is block-diagonal!
  have hB_off : ∀ (a b : Fin 2),
      B ⟨2 + a.1, by omega⟩ ⟨b.1, by omega⟩ = 0 ∧
      B ⟨b.1, by omega⟩ ⟨2 + a.1, by omega⟩ = 0 := fun a b => by
    have h21 : B ⟨2 + a.1, by omega⟩ ⟨b.1, by omega⟩ = 0 := by
      let ea : Fin 4 → ℝ := Pi.single ⟨2 + a.1, by omega⟩ 1
      let eb : Fin 4 → ℝ := Pi.single ⟨b.1, by omega⟩ 1
      have hval : B ⟨2 + a.1, by omega⟩ ⟨b.1, by omega⟩ =
          (Q.mulVec ea) ⬝ᵥ A.1.mulVec (Q.mulVec eb) := by
        have hv : Matrix.vecMul ea Q.transpose = Q.mulVec ea := funext fun r => by
          simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
        rw [← hv, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
        change _ = ea ⬝ᵥ B.mulVec eb
        simp [ea, eb, dotProduct, Matrix.mulVec, Pi.single_apply]
      let pb : Fin 2 → ℝ := fun t => if t = b then 1 else 0
      let pa : Fin 2 → ℝ := fun t => if t = a then 1 else 0
      have heb : eb = fun j : Fin 4 => if hj : j.1 < 2 then pb ⟨j.1, hj⟩ else 0 := by
        ext j; fin_cases j <;> fin_cases b <;> simp [eb, pb]
      have hea : ea = fun j : Fin 4 => if hj : j.1 < 2 then 0 else pa ⟨j.1 - 2, by omega⟩ := by
        ext j; fin_cases j <;> fin_cases a <;> simp [ea, pa]
      rw [hval, heb, hQ_inl]
      set c := (E₁i * S).mulVec pb
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hcol_eig k₁, hcol_eig k₂,
        smul_smul, smul_smul, dotProduct_add, dotProduct_smul, dotProduct_smul, hea]
      have ho1 : (Q.mulVec (fun j : Fin 4 => if hj : j.1 < 2 then 0 else pa ⟨j.1 - 2, by omega⟩)) ⬝ᵥ
          col k₁ = 0 := hQ_inr_orth pa 0
      have ho2 : (Q.mulVec (fun j : Fin 4 => if hj : j.1 < 2 then 0 else pa ⟨j.1 - 2, by omega⟩)) ⬝ᵥ
          col k₂ = 0 := hQ_inr_orth pa 1
      rw [ho1, ho2]; simp
    have hsym_ab : B ⟨b.1, by omega⟩ ⟨2 + a.1, by omega⟩ =
        B ⟨2 + a.1, by omega⟩ ⟨b.1, by omega⟩ :=
      Matrix.IsSymm.apply hBs ⟨2 + a.1, by omega⟩ ⟨b.1, by omega⟩
    exact ⟨h21, hsym_ab.trans h21⟩
  -- Define x, y, u from B's diagonal 2×2 blocks
  let u : ℝ := (B 0 0 + B 1 1) / 2
  let x : Fin 2 → ℝ := fun i => if i = 0 then (B 0 0 - B 1 1) / 2 else B 0 1
  let y : Fin 2 → ℝ := fun i => if i = 0 then (B 2 2 - B 3 3) / 2 else B 2 3
  have htrB : B.trace = 0 := (orth_conj_cartanP hQ A.2.1).2
  have hB_eq_blocks : B = blockReindex
      (Matrix.fromBlocks (symBlock2 u x) 0 0 (symBlock2 (-u) y)) := by
    have htr4 : B 0 0 + B 1 1 + B 2 2 + B 3 3 = 0 := by
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using htrB
    have h10 : B 1 0 = B 0 1 := congr_fun (congr_fun hBs 0) 1
    have h32 : B 3 2 = B 2 3 := congr_fun (congr_fun hBs 2) 3
    have ho00 := hB_off 0 0; have ho01 := hB_off 0 1
    have ho10 := hB_off 1 0; have ho11 := hB_off 1 1
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only [blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply, u, x, y]
    · change B 0 0 = (B 0 0 + B 1 1) / 2 + (B 0 0 - B 1 1) / 2; ring
    · rfl
    · exact ho00.2
    · exact ho10.2
    · exact h10
    · change B 1 1 = (B 0 0 + B 1 1) / 2 - (B 0 0 - B 1 1) / 2; ring
    · exact ho01.2
    · exact ho11.2
    · exact ho00.1
    · exact ho01.1
    · change B 2 2 = -((B 0 0 + B 1 1) / 2) + (B 2 2 - B 3 3) / 2; linarith
    · rfl
    · exact ho10.1
    · exact ho11.1
    · exact h32
    · change B 3 3 = -((B 0 0 + B 1 1) / 2) - (B 2 2 - B 3 3) / 2; linarith
  -- Bound |vᵀ M_+ v - 1/√32| < 1/200 and |wᵀ M_- w + 1/√32| < 1/200 for unit v, w
  have hM1_quad : ∀ v : Fin 2 → ℝ, v 0 ^ 2 + v 1 ^ 2 = 1 →
      |v ⬝ᵥ (symBlock2 u x).mulVec v - 1 / Real.sqrt 32| < 1 / 200 := fun v hv => by
    let vin : Fin 4 → ℝ := fun j => if hj : j.1 < 2 then v ⟨j.1, hj⟩ else 0
    have hvin_n : vin ⬝ᵥ vin = 1 := by
      have h0 : vin 0 = v 0 := dif_pos (by omega)
      have h1 : vin 1 = v 1 := dif_pos (by omega)
      have h2 : vin 2 = 0 := dif_neg (by omega)
      have h3 : vin 3 = 0 := dif_neg (by omega)
      simp only [dotProduct, Fin.sum_univ_four, h0, h1, h2, h3, ← sq]; linarith [hv]
    have hqeq : v ⬝ᵥ (symBlock2 u x).mulVec v = (Q.mulVec vin) ⬝ᵥ A.1.mulVec (Q.mulVec vin) := by
      rw [orth_quad_eq Q A.1 vin]
      change _ = vin ⬝ᵥ B.mulVec vin
      rw [hB_eq_blocks]; exact blockReindex_quad_inl (symBlock2 u x) (symBlock2 (-u) y) v
    set c := (E₁i * S).mulVec v
    have hqv : Q.mulVec vin = c 0 • col k₁ + c 1 • col k₂ := hQ_inl v
    have hc_n : c 0 ^ 2 + c 1 ^ 2 = 1 := by
      have h1 : (Q.mulVec vin) ⬝ᵥ (Q.mulVec vin) = 1 := (hQ_dot vin vin).trans hvin_n
      rw [hqv] at h1
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul] at h1
      rw [hcol_dot, hcol_dot, hcol_dot, hcol_dot, if_pos rfl, if_pos rfl,
        if_neg hk12, if_neg hk12.symm] at h1
      linarith
    have hval : (Q.mulVec vin) ⬝ᵥ A.1.mulVec (Q.mulVec vin) =
        c 0 ^ 2 * lam k₁ + c 1 ^ 2 * lam k₂ := by
      rw [hqv, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hcol_eig k₁, hcol_eig k₂]
      simp only [smul_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      rw [hcol_dot, hcol_dot, hcol_dot, hcol_dot, if_pos rfl, if_pos rfl,
        if_neg hk12, if_neg hk12.symm]
      ring
    rw [hqeq, hval, show c 0 ^ 2 * lam k₁ + c 1 ^ 2 * lam k₂ - 1 / Real.sqrt 32 =
      c 0 ^ 2 * (lam k₁ - 1 / Real.sqrt 32) + c 1 ^ 2 * (lam k₂ - 1 / Real.sqrt 32) by
        calc c 0 ^ 2 * lam k₁ + c 1 ^ 2 * lam k₂ - 1 / Real.sqrt 32
            = c 0 ^ 2 * lam k₁ + c 1 ^ 2 * lam k₂ - (c 0 ^ 2 + c 1 ^ 2) * (1 / Real.sqrt 32) := by
                rw [hc_n, one_mul]
          _ = _ := by ring]
    have hl1 := hlam_pos_close k₁ hk1_pos; have hl2 := hlam_pos_close k₂ hk2_pos
    calc |c 0 ^ 2 * (lam k₁ - 1 / Real.sqrt 32) + c 1 ^ 2 * (lam k₂ - 1 / Real.sqrt 32)|
        ≤ c 0 ^ 2 * |lam k₁ - 1 / Real.sqrt 32| + c 1 ^ 2 * |lam k₂ - 1 / Real.sqrt 32| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (c 0)), abs_of_nonneg (sq_nonneg (c 1))]
      _ < c 0 ^ 2 * (1 / 200) + c 1 ^ 2 * (1 / 200) := by
          rcases lt_or_eq_of_le (sq_nonneg (c 0)) with h0p | h0z
          · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hl1 h0p)
              (mul_le_mul_of_nonneg_left hl2.le (sq_nonneg (c 1)))
          · have h1p : 0 < c 1 ^ 2 := by linarith [hc_n]
            exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hl1.le (sq_nonneg (c 0)))
              (mul_lt_mul_of_pos_left hl2 h1p)
      _ = 1 / 200 := by linarith [hc_n]
  have hM2_quad : ∀ w : Fin 2 → ℝ, w 0 ^ 2 + w 1 ^ 2 = 1 →
      |w ⬝ᵥ (symBlock2 (-u) y).mulVec w + 1 / Real.sqrt 32| < 1 / 200 := fun w hw => by
    let win : Fin 4 → ℝ := fun j => if hj : j.1 < 2 then 0 else w ⟨j.1 - 2, by omega⟩
    have hwin_n : win ⬝ᵥ win = 1 := by
      have h0 : win 0 = 0 := dif_pos (by omega)
      have h1 : win 1 = 0 := dif_pos (by omega)
      have h2 : win 2 = w 0 := dif_neg (by omega)
      have h3 : win 3 = w 1 := dif_neg (by omega)
      simp only [dotProduct, Fin.sum_univ_four, h0, h1, h2, h3, ← sq]; linarith [hw]
    have hqeq : w ⬝ᵥ (symBlock2 (-u) y).mulVec w =
        (Q.mulVec win) ⬝ᵥ A.1.mulVec (Q.mulVec win) := by
      rw [orth_quad_eq Q A.1 win]
      change _ = win ⬝ᵥ B.mulVec win
      rw [hB_eq_blocks]; exact blockReindex_quad_inr (symBlock2 u x) (symBlock2 (-u) y) w
    let d : Fin 4 → ℝ := U.transpose.mulVec (Q.mulVec win)
    have hdk : ∀ k : Fin 4, d k = (Q.mulVec win) ⬝ᵥ col k := fun k => by
      simp only [d, Matrix.mulVec, dotProduct, Matrix.transpose_apply, col]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hdk1 : d k₁ = 0 := (hdk k₁).trans (hQ_inr_orth w 0)
    have hdk2 : d k₂ = 0 := (hdk k₂).trans (hQ_inr_orth w 1)
    have hd_pos_zero : ∀ k : Fin 4, 0 < lam k → d k = 0 := fun k hk => by
      rcases hpos_cases k hk with rfl | rfl
      · exact hdk1
      · exact hdk2
    obtain ⟨hd_sum, hval⟩ := orth_vec_sq_sum_and_quad hU (spectral_real hH)
      ((hQ_dot win win).trans hwin_n)
    change (∑ k : Fin 4, (d k) ^ 2 = 1) at hd_sum
    change (Q.mulVec win) ⬝ᵥ A.1.mulVec (Q.mulVec win) = ∑ k : Fin 4, (d k) ^ 2 * lam k at hval
    rw [hqeq, hval, show (∑ k : Fin 4, (d k) ^ 2 * lam k) + 1 / Real.sqrt 32 =
      ∑ k : Fin 4, (d k) ^ 2 * (lam k + 1 / Real.sqrt 32) by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hd_sum, one_mul]]
    have hterm : ∀ k : Fin 4, (d k) ^ 2 * |lam k + 1 / Real.sqrt 32| ≤ (d k) ^ 2 * (1 / 200) :=
      fun k => by
        by_cases hkp : 0 < lam k
        · rw [hd_pos_zero k hkp]; norm_num
        · exact mul_le_mul_of_nonneg_left (hlam_neg_close k (not_lt.mp hkp)).le (sq_nonneg _)
    obtain ⟨k₀, hk₀⟩ : ∃ k : Fin 4, d k ≠ 0 := by
      by_contra hall
      have hz : ∀ k : Fin 4, (d k) ^ 2 = 0 := fun k => by
        rw [Classical.not_not.mp fun h => hall ⟨k, h⟩, zero_pow two_ne_zero]
      have h0 : ∑ k : Fin 4, (d k) ^ 2 = 0 := Finset.sum_eq_zero fun k _ => hz k
      linarith [hd_sum]
    have hk₀_le : lam k₀ ≤ 0 := not_lt.mp fun h => hk₀ (hd_pos_zero k₀ h)
    calc |∑ k : Fin 4, (d k) ^ 2 * (lam k + 1 / Real.sqrt 32)|
        ≤ ∑ k : Fin 4, (d k) ^ 2 * |lam k + 1 / Real.sqrt 32| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by
            rw [abs_mul, abs_of_nonneg (sq_nonneg _)])
      _ < ∑ k : Fin 4, (d k) ^ 2 * (1 / 200) :=
          Finset.sum_lt_sum (fun k _ => hterm k) ⟨k₀, Finset.mem_univ k₀,
            mul_lt_mul_of_pos_left (hlam_neg_close k₀ hk₀_le) (sq_pos_of_ne_zero hk₀)⟩
      _ = 1 / 200 := by rw [← Finset.sum_mul, hd_sum, one_mul]
  have hb1 := symBlock2_entries_small hM1_quad
  have hb2 := symBlock2_entries_small (c := -u) (r := -(1 / Real.sqrt 32)) (z := y)
    (fun w hw => by simpa only [sub_neg_eq_add] using hM2_quad w hw)
  have hu_pos : 0 < u := by
    have hc : (1 / 6 : ℝ) < 1 / Real.sqrt 32 := by
      have hs : (0 : ℝ) < Real.sqrt 32 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ (by norm_num) hs, one_mul, one_mul,
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [(abs_lt.mp hb1.1).1]
  have hx0 : |x 0| < 1 / 200 := hb1.2.1
  have hx1 : |x 1| < 1 / 100 := hb1.2.2
  have hy0 : |y 0| < 1 / 200 := hb2.2.1
  have hy1 : |y 1| < 1 / 100 := hb2.2.2
  have hxy_lt : x 0 ^ 2 + x 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 < (1 / 16 : ℝ) ^ 2 := by
    have s0 : x 0 ^ 2 < (1 / 200 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)]; exact hx0)
    have s1 : x 1 ^ 2 < (1 / 100 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]; exact hx1)
    have s2 : y 0 ^ 2 < (1 / 200 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 200)]; exact hy0)
    have s3 : y 1 ^ 2 < (1 / 100 : ℝ) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)]; exact hy1)
    linarith
  have hu_eq : u = uCoord x y := by
    have hkB : killingForm 3 B B = 1 := (orth_conj_killing hQ).trans A.2.2
    rw [hB_eq_blocks] at hkB
    have hu2 := killingForm_symBlock2_eq u x y hkB
    rw [uCoord, ← hu2, Real.sqrt_sq hu_pos.le]
  refine ⟨wL, x, y, hwL_norm, hxy_lt, ?_⟩
  dsimp only [velMap, diagBlock4]
  rw [hwL_eq, ← hu_eq, ← hB_eq_blocks]
  dsimp only [B, Q]
  calc graphQ L * ((graphQ L).transpose * A.1 * graphQ L) * (graphQ L).transpose
      = (graphQ L * (graphQ L).transpose) * A.1 * (graphQ L * (graphQ L).transpose) := by
          simp only [Matrix.mul_assoc]
    _ = A.1 := by rw [hQ, one_mul, mul_one]

/-! #### Exponential First-Order Remainder and the Trace-Slice Shift `tauShift Z A` -/

lemma norm_mat_pow_mul_le (M N : Mat 3) : ∀ k : ℕ, ‖M ^ k * N‖ ≤ ‖M‖ ^ k * ‖N‖
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ', Matrix.mul_assoc, pow_succ', mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mat_pow_mul_le M N k) (norm_nonneg M))

lemma norm_pow_sub_le {X H : Mat 3} {δ : ℝ} (hδ : 0 ≤ δ) (hX : ‖X‖ ≤ δ) (hXH : ‖X + H‖ ≤ δ) :
    ∀ k : ℕ, ‖(X + H) ^ k - X ^ k‖ ≤ (k : ℝ) * δ ^ (k - 1) * ‖H‖
  | 0 => by simp
  | k + 1 => by
      have hsplit : (X + H) ^ (k + 1) - X ^ (k + 1) =
          ((X + H) ^ k - X ^ k) * (X + H) + X ^ k * H := by
        simp only [pow_succ, Matrix.sub_mul, Matrix.mul_add]
        abel
      rw [hsplit]
      have h1 : ‖((X + H) ^ k - X ^ k) * (X + H)‖ ≤ (k : ℝ) * δ ^ k * ‖H‖ := by
        calc ‖((X + H) ^ k - X ^ k) * (X + H)‖
            ≤ ‖(X + H) ^ k - X ^ k‖ * ‖X + H‖ := norm_mul_le _ _
          _ ≤ ((k : ℝ) * δ ^ (k - 1) * ‖H‖) * δ :=
              mul_le_mul (norm_pow_sub_le hδ hX hXH k) hXH (norm_nonneg _) (by positivity)
          _ = (k : ℝ) * (δ ^ (k - 1) * δ) * ‖H‖ := by ring
          _ ≤ (k : ℝ) * δ ^ k * ‖H‖ := by
              cases k with
              | zero => simp
              | succ m => simp [← pow_succ]
      calc ‖((X + H) ^ k - X ^ k) * (X + H) + X ^ k * H‖
          ≤ ‖((X + H) ^ k - X ^ k) * (X + H)‖ + ‖X ^ k * H‖ := norm_add_le _ _
        _ ≤ (k : ℝ) * δ ^ k * ‖H‖ + δ ^ k * ‖H‖ := add_le_add h1
            ((norm_mat_pow_mul_le X H k).trans
              (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hX k) (norm_nonneg _)))
        _ = ((k + 1 : ℕ) : ℝ) * δ ^ k * ‖H‖ := by push_cast; ring

lemma exp_sub_first_order {X H : Mat 3} {δ : ℝ} (hδ : 0 ≤ δ) (hX : ‖X‖ ≤ δ)
    (hXH : ‖X + H‖ ≤ δ) :
    ‖NormedSpace.exp (X + H) - NormedSpace.exp X - H‖ ≤ δ * Real.exp δ * ‖H‖ := by
  let g : Mat 3 → ℕ → Mat 3 := fun M k => ((k.factorial : ℝ)⁻¹) • M ^ k
  have hsum : ∀ M : Mat 3, HasSum (g M) (NormedSpace.exp M) := fun M => by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    exact (NormedSpace.expSeries_summable' (𝕂 := ℝ) M).hasSum
  have hsub1 : HasSum (fun k => g (X + H) k - g X k)
      (NormedSpace.exp (X + H) - NormedSpace.exp X) := (hsum (X + H)).sub (hsum X)
  have hshift2 := (hasSum_nat_add_iff' 2).mpr hsub1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, g, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, sub_self,
    add_sub_cancel_left] at hshift2
  have hterm : ∀ k : ℕ,
      ‖g (X + H) (k + 2) - g X (k + 2)‖ ≤ (δ * ‖H‖) * (δ ^ k / (k.factorial : ℝ)) := fun k => by
    dsimp only [g]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hpb := norm_pow_sub_le hδ hX hXH (k + 2)
    have hfac : ((k + 2 : ℕ) : ℝ) / ((k + 2).factorial : ℝ) ≤ 1 / (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      have h1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have h3 : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      rw [div_le_div_iff₀ (by positivity) h3]
      have hb : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hm : ((k + 2 : ℕ) : ℝ) * (1 * (k.factorial : ℝ)) ≤
          ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb h3.le) h1.le
      push_cast at hm ⊢; linarith
    calc ((k + 2).factorial : ℝ)⁻¹ * ‖(X + H) ^ (k + 2) - X ^ (k + 2)‖
        ≤ ((k + 2).factorial : ℝ)⁻¹ * (((k + 2 : ℕ) : ℝ) * δ ^ (k + 1) * ‖H‖) :=
          mul_le_mul_of_nonneg_left hpb (by positivity)
      _ = (((k + 2 : ℕ) : ℝ) / ((k + 2).factorial : ℝ)) * (δ ^ (k + 1) * ‖H‖) := by ring
      _ ≤ (1 / (k.factorial : ℝ)) * (δ ^ (k + 1) * ‖H‖) :=
          mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (δ * ‖H‖) * (δ ^ k / (k.factorial : ℝ)) := by rw [pow_succ']; ring
  have hexp_sum : HasSum (fun k : ℕ => δ ^ k / (k.factorial : ℝ)) (Real.exp δ) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial δ).hasSum
  have hmaj : Summable (fun k : ℕ => (δ * ‖H‖) * (δ ^ k / (k.factorial : ℝ))) :=
    hexp_sum.summable.mul_left (δ * ‖H‖)
  have hnorm_sum : Summable (fun k : ℕ => ‖g (X + H) (k + 2) - g X (k + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj
  rw [← hshift2.tsum_eq]
  calc ‖∑' k : ℕ, (g (X + H) (k + 2) - g X (k + 2))‖
      ≤ ∑' k : ℕ, ‖g (X + H) (k + 2) - g X (k + 2)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (δ * ‖H‖) * (δ ^ k / (k.factorial : ℝ)) :=
        hnorm_sum.tsum_le_tsum hterm hmaj
    _ = δ * Real.exp δ * ‖H‖ := by
        rw [tsum_mul_left, hexp_sum.tsum_eq]; ring

lemma exp_one_div_64_le_two : Real.exp (1 / 64 : ℝ) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hprod : Real.exp (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  exact (Real.exp_le_exp.mpr (by norm_num)).trans h2

noncomputable def sliceFn (Z A : Mat 3) (τ : ℝ) : ℝ :=
  (NormedSpace.exp ((2 : ℝ) • (Z + τ • baseA0)) * A).trace

lemma sliceFn_strictMono {Z : Mat 3} (hZ : ‖Z‖ < 1 / 2048)
    {A : UnitSphereP 3} (hA : ‖A.1 - baseA0‖ < 1 / 4096)
    {τ₁ τ₂ : ℝ} (h1 : |τ₁| ≤ 1 / 128) (h2 : |τ₂| ≤ 1 / 128) (hlt : τ₁ < τ₂) :
    (τ₂ - τ₁) / 16 ≤ sliceFn Z A.1 τ₂ - sliceFn Z A.1 τ₁ := by
  let X : Mat 3 := (2 : ℝ) • (Z + τ₁ • baseA0)
  let H : Mat 3 := (2 * (τ₂ - τ₁)) • baseA0
  have hXH_eq : X + H = (2 : ℝ) • (Z + τ₂ • baseA0) := by
    dsimp [X, H]; ext i j; simp; ring
  have hbd : ∀ τ : ℝ, |τ| ≤ 1 / 128 → ‖(2 : ℝ) • (Z + τ • baseA0)‖ ≤ 1 / 64 := fun τ hτ => by
    calc ‖(2 : ℝ) • (Z + τ • baseA0)‖
        ≤ 2 * (‖Z‖ + |τ| * ‖baseA0‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) zero_le_two
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 2 * (1 / 2048 + (1 / 128) * (1 / 2)) := by
          nlinarith [baseA0_frob_le, abs_nonneg τ]
      _ ≤ 1 / 64 := by norm_num
  have hrem := exp_sub_first_order (δ := 1 / 64) (by norm_num) (hbd τ₁ h1)
    (hXH_eq ▸ hbd τ₂ h2)
  have hH_le : ‖H‖ ≤ τ₂ - τ₁ := by
    dsimp [H]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    nlinarith [baseA0_frob_le]
  have hrem' : ‖NormedSpace.exp (X + H) - NormedSpace.exp X - H‖ ≤ (1 / 32) * (τ₂ - τ₁) := by
    calc ‖NormedSpace.exp (X + H) - NormedSpace.exp X - H‖
        ≤ (1 / 64) * Real.exp (1 / 64) * ‖H‖ := hrem
      _ ≤ (1 / 64) * 2 * (τ₂ - τ₁) := by
          have h1' : (1 / 64) * Real.exp (1 / 64) ≤ (1 / 32 : ℝ) := by
            linarith [exp_one_div_64_le_two]
          nlinarith [norm_nonneg H]
      _ = (1 / 32) * (τ₂ - τ₁) := by ring
  let R : Mat 3 := NormedSpace.exp (X + H) - NormedSpace.exp X - H
  have hdiff : sliceFn Z A.1 τ₂ - sliceFn Z A.1 τ₁ = (H * A.1).trace + (R * A.1).trace := by
    dsimp [sliceFn, R]; rw [← hXH_eq]
    have : NormedSpace.exp (X + H) * A.1 - NormedSpace.exp X * A.1 =
        H * A.1 + (NormedSpace.exp (X + H) - NormedSpace.exp X - H) * A.1 := by
      simp only [Matrix.sub_mul]; abel
    rw [← Matrix.trace_sub, this, Matrix.trace_add]
  have hHA : (τ₂ - τ₁) / 8 ≤ (H * A.1).trace := by
    have hsplit : (H * A.1).trace =
        2 * (τ₂ - τ₁) * ((baseA0 * baseA0).trace + (baseA0 * (A.1 - baseA0)).trace) := by
      dsimp [H]
      have : baseA0 * A.1 = baseA0 * baseA0 + baseA0 * (A.1 - baseA0) := by
        rw [Matrix.mul_sub]; abel
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, this, Matrix.trace_add]
    have herr : |(baseA0 * (A.1 - baseA0)).trace| ≤ 1 / 16 := by
      calc |(baseA0 * (A.1 - baseA0)).trace|
          ≤ 4 * ‖baseA0 * (A.1 - baseA0)‖ := by have h := abs_trace_le_frob (m := 4); norm_num at h; exact h _
        _ ≤ 4 * (‖baseA0‖ * ‖A.1 - baseA0‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
        _ ≤ 4 * ((1 / 2) * (1 / 4096)) := by
            nlinarith [baseA0_frob_le, norm_nonneg (A.1 - baseA0)]
        _ ≤ 1 / 16 := by norm_num
    rw [hsplit, baseA0_sq_trace]; rw [abs_le] at herr; nlinarith
  have hRA : |(R * A.1).trace| ≤ (τ₂ - τ₁) / 16 := by
    calc |(R * A.1).trace|
        ≤ 4 * ‖R * A.1‖ := by have h := abs_trace_le_frob (m := 4); norm_num at h; exact h _
      _ ≤ 4 * (‖R‖ * ‖A.1‖) := mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num)
      _ ≤ 4 * (((1 / 32) * (τ₂ - τ₁)) * (1 / 2)) := by
          have hA_le := unitSphereP3_frob_le A
          have p1 : ‖R‖ * ‖A.1‖ ≤ ((1 / 32) * (τ₂ - τ₁)) * (1 / 2) :=
            mul_le_mul hrem' hA_le (norm_nonneg _) (by linarith)
          linarith
      _ = (τ₂ - τ₁) / 16 := by ring
  rw [hdiff]; rw [abs_le] at hRA; linarith

lemma sliceFn_exists_unique {Z : Mat 3} (hZ : ‖Z‖ < 1 / 2048) (hZorth : (Z * baseA0).trace = 0)
    {A : UnitSphereP 3} (hA : ‖A.1 - baseA0‖ < 1 / 4096) :
    ∃ τ : ℝ, |τ| < 1 / 128 ∧ sliceFn Z A.1 τ = 0 := by
  have hf0 : |sliceFn Z A.1 0| < 1 / 4096 := by
    let H : Mat 3 := (2 : ℝ) • Z
    have hH : ‖H‖ ≤ 1 / 1024 := by
      dsimp [H]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos zero_lt_two]; linarith
    have hrem := exp_sub_first_order (X := 0) (H := H) (δ := 1 / 64) (by norm_num)
      (by simp) (by rw [zero_add]; linarith)
    rw [zero_add, NormedSpace.exp_zero] at hrem
    let R : Mat 3 := NormedSpace.exp H - 1 - H
    have hR : ‖R‖ ≤ 1 / 32768 := by
      calc ‖R‖ ≤ (1 / 64) * Real.exp (1 / 64) * ‖H‖ := hrem
        _ ≤ (1 / 64) * 2 * (1 / 1024) := by
            have : (1 / 64) * Real.exp (1 / 64) ≤ (1 / 32 : ℝ) := by
              linarith [exp_one_div_64_le_two]
            nlinarith [norm_nonneg H]
        _ = 1 / 32768 := by norm_num
    have hdec : sliceFn Z A.1 0 = (H * (A.1 - baseA0)).trace + (R * A.1).trace := by
      dsimp [sliceFn, R, H]; simp only [zero_smul, add_zero]
      have hmat : NormedSpace.exp ((2 : ℝ) • Z) * A.1 =
          A.1 + (2 : ℝ) • (Z * baseA0) + ((2 : ℝ) • Z) * (A.1 - baseA0) +
          (NormedSpace.exp ((2 : ℝ) • Z) - 1 - (2 : ℝ) • Z) * A.1 := by
        have hsb : (2 : ℝ) • (Z * baseA0) = ((2 : ℝ) • Z) * baseA0 := (Matrix.smul_mul _ _ _).symm
        rw [hsb]; simp only [Matrix.mul_sub, Matrix.sub_mul, one_mul]; abel
      rw [hmat, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, A.2.1.2,
        Matrix.trace_smul, hZorth, smul_zero, zero_add, zero_add]
    have h1 : |(H * (A.1 - baseA0)).trace| ≤ 1 / 262144 := by
      calc |(H * (A.1 - baseA0)).trace|
          ≤ 4 * (‖H‖ * ‖A.1 - baseA0‖) :=
            le_trans (by have h := abs_trace_le_frob (m := 4); norm_num at h; exact h _)
              (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num))
        _ ≤ 4 * ((1 / 1024) * (1 / 4096)) := by
            have : ‖H‖ * ‖A.1 - baseA0‖ ≤ (1 / 1024) * (1 / 4096) :=
              mul_le_mul hH hA.le (norm_nonneg _) (by norm_num)
            linarith
        _ ≤ 1 / 262144 := by norm_num
    have h2 : |(R * A.1).trace| ≤ 1 / 16384 := by
      calc |(R * A.1).trace|
          ≤ 4 * (‖R‖ * ‖A.1‖) :=
            le_trans (by have h := abs_trace_le_frob (m := 4); norm_num at h; exact h _)
              (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by norm_num))
        _ ≤ 4 * ((1 / 32768) * (1 / 2)) := by
            have : ‖R‖ * ‖A.1‖ ≤ (1 / 32768) * (1 / 2) :=
              mul_le_mul hR (unitSphereP3_frob_le A) (norm_nonneg _) (by norm_num)
            linarith
        _ = 1 / 16384 := by norm_num
    rw [hdec]; linarith [abs_add_le (H * (A.1 - baseA0)).trace (R * A.1).trace]
  rw [abs_lt] at hf0
  have hneg : sliceFn Z A.1 (-(1 / 128)) < 0 := by
    have := sliceFn_strictMono hZ hA (τ₁ := -(1 / 128)) (τ₂ := 0)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hpos : 0 < sliceFn Z A.1 (1 / 128) := by
    have := sliceFn_strictMono hZ hA (τ₁ := 0) (τ₂ := 1 / 128)
      (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hcont : Continuous (sliceFn Z A.1) := by
    have htr : Continuous (Matrix.trace : Mat 3 → ℝ) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact htr.comp ((continuous_mat_exp_comp
      (continuous_mat_smul continuous_const (continuous_const.add
        (continuous_mat_smul continuous_id continuous_const)))).mul continuous_const)
  obtain ⟨τ, hτ, hz⟩ := intermediate_value_Icc (show -(1 / 128 : ℝ) ≤ 1 / 128 by norm_num)
    hcont.continuousOn ⟨hneg.le, hpos.le⟩
  refine ⟨τ, abs_lt.mpr ⟨lt_of_le_of_ne hτ.1 fun h => by rw [← h] at hz; linarith,
    lt_of_le_of_ne hτ.2 fun h => by rw [h] at hz; linarith⟩, hz⟩

lemma sliceFn_inj {Z : Mat 3} (hZ : ‖Z‖ < 1 / 2048) {A : UnitSphereP 3}
    (hA : ‖A.1 - baseA0‖ < 1 / 4096) {τ₁ τ₂ : ℝ}
    (h1 : |τ₁| ≤ 1 / 128) (h2 : |τ₂| ≤ 1 / 128)
    (heq : sliceFn Z A.1 τ₁ = sliceFn Z A.1 τ₂) : τ₁ = τ₂ := by
  rcases lt_trichotomy τ₁ τ₂ with hlt | rfl | hgt
  · have := sliceFn_strictMono hZ hA h1 h2 hlt; linarith
  · rfl
  · have := sliceFn_strictMono hZ hA h2 h1 hgt; linarith

abbrev ZBall : Type :=
  {Z : Mat 3 // Z ∈ cartanP 3 ∧ (Z * baseA0).trace = 0 ∧ ‖Z‖ < 1 / 2048}

abbrev ABall : Type :=
  {A : UnitSphereP 3 // ‖A.1 - baseA0‖ < 1 / 4096}

noncomputable def tauShift (Z : ZBall) (A : ABall) : ℝ :=
  Classical.choose (sliceFn_exists_unique Z.2.2.2 Z.2.2.1 A.2)

lemma tauShift_spec (Z : ZBall) (A : ABall) :
    |tauShift Z A| < 1 / 128 ∧ sliceFn Z.1 A.1.1 (tauShift Z A) = 0 :=
  Classical.choose_spec (sliceFn_exists_unique Z.2.2.2 Z.2.2.1 A.2)

lemma continuous_tauShift : Continuous (fun p : ZBall × ABall => tauShift p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨Z₀, A₀⟩
  have hcs : ∀ t : ℝ, Continuous (fun p : ZBall × ABall => sliceFn p.1.1 p.2.1.1 t) := fun _ => by
    have htr : Continuous (Matrix.trace : Mat 3 → ℝ) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply i)
    exact htr.comp ((continuous_mat_exp_comp (continuous_mat_smul continuous_const
      ((continuous_subtype_val.comp continuous_fst).add continuous_const))).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  obtain ⟨hτ₀, hz₀⟩ := tauShift_spec Z₀ A₀
  rw [ContinuousAt, tendsto_order]; refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · let a' : ℝ := max a (-(1 / 128))
    have ha'_lt : a' < tauShift Z₀ A₀ := max_lt ha (abs_lt.mp hτ₀).1
    have ha'_b : |a'| ≤ 1 / 128 := abs_le.mpr ⟨le_max_right _ _,
      ha'_lt.le.trans (abs_lt.mp hτ₀).2.le⟩
    have hlo : sliceFn Z₀.1 A₀.1.1 a' < 0 := by
      have := sliceFn_strictMono Z₀.2.2.2 A₀.2 ha'_b hτ₀.le ha'_lt; linarith
    refine Filter.mem_of_superset ((isOpen_lt (hcs a') continuous_const).mem_nhds hlo)
      fun p (hp : sliceFn p.1.1 p.2.1.1 a' < 0) => show a < tauShift p.1 p.2 from lt_of_le_of_lt (le_max_left _ _) (by
    obtain ⟨htp, hzp⟩ := tauShift_spec p.1 p.2
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
    · have hp' : sliceFn p.1.1 p.2.1.1 (tauShift p.1 p.2) < 0 := heq.symm ▸ hp
      linarith
    · have := sliceFn_strictMono p.1.2.2.2 p.2.2 htp.le ha'_b hlt; linarith)
  · let b' : ℝ := min b (1 / 128)
    have hb'_gt : tauShift Z₀ A₀ < b' := lt_min hb (abs_lt.mp hτ₀).2
    have hb'_b : |b'| ≤ 1 / 128 := abs_le.mpr
      ⟨(abs_lt.mp hτ₀).1.le.trans hb'_gt.le, min_le_right _ _⟩
    have hhi : 0 < sliceFn Z₀.1 A₀.1.1 b' := by
      have := sliceFn_strictMono Z₀.2.2.2 A₀.2 hτ₀.le hb'_b hb'_gt; linarith
    refine Filter.mem_of_superset ((isOpen_lt continuous_const (hcs b')).mem_nhds hhi)
      fun p (hp : 0 < sliceFn p.1.1 p.2.1.1 b') => show tauShift p.1 p.2 < b from lt_of_lt_of_le (by
    obtain ⟨htp, hzp⟩ := tauShift_spec p.1 p.2
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
    · have hp' : 0 < sliceFn p.1.1 p.2.1.1 (tauShift p.1 p.2) := heq ▸ hp
      linarith
    · have := sliceFn_strictMono p.1.2.2.2 p.2.2 hb'_b htp.le hgt; linarith) (min_le_left _ _)

lemma continuous_tauShift_comp {α : Type} [TopologicalSpace α]
    {f : α → ZBall} {g : α → ABall} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => tauShift (f x) (g x)) :=
  continuous_def.mpr fun s hs => by
    change IsOpen ((fun x => (f x, g x)) ⁻¹' ((fun p : ZBall × ABall => tauShift p.1 p.2) ⁻¹' s))
    exact (hf.prodMk hg).isOpen_preimage _ (continuous_tauShift.isOpen_preimage s hs)

/-- Explicit 8-parameter linear chart for `{Z ∈ cartanP 3 | (Z * baseA0).trace = 0}`. -/
def zMat (w : Fin 8 → ℝ) : Mat 3 :=
  fun i j =>
    if i = 0 ∧ j = 0 then w 0 else if i = 1 ∧ j = 1 then -w 0
    else if i = 2 ∧ j = 2 then w 1 else if i = 3 ∧ j = 3 then -w 1
    else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then w 2
    else if (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then w 3
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then w 4
    else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then w 5
    else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then w 6
    else w 7

def zVec (Z : Mat 3) : Fin 8 → ℝ :=
  fun k =>
    if k = 0 then Z 0 0 else if k = 1 then Z 2 2 else if k = 2 then Z 0 1
    else if k = 3 then Z 2 3 else if k = 4 then Z 0 2 else if k = 5 then Z 0 3
    else if k = 6 then Z 1 2 else Z 1 3

lemma zMat_props (w : Fin 8 → ℝ) : zMat w ∈ cartanP 3 ∧ (zMat w * baseA0).trace = 0 := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [zMat]
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_four, zMat]
  · simp [baseA0, Matrix.mul_diagonal, Matrix.trace, Matrix.diag, Fin.sum_univ_four, zMat]

lemma zVec_zMat (w : Fin 8 → ℝ) : zVec (zMat w) = w := by
  ext k; fin_cases k <;> simp [zVec, zMat]

lemma zMat_zVec {Z : Mat 3} (hZ : Z ∈ cartanP 3) (ho : (Z * baseA0).trace = 0) :
    zMat (zVec Z) = Z := by
  have htr : Z 0 0 + Z 1 1 + Z 2 2 + Z 3 3 = 0 := by
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_four] using hZ.2
  have hor : Z 0 0 + Z 1 1 - Z 2 2 - Z 3 3 = 0 := by
    have ho' : ∑ i : Fin 4,
        (if i.1 ≤ 1 then Z i i * (Real.sqrt 32)⁻¹ else -(Z i i * (Real.sqrt 32)⁻¹)) = 0 := by
      simpa [baseA0, Matrix.mul_diagonal, Matrix.trace, Matrix.diag] using ho
    rw [Fin.sum_univ_four,
      if_pos (show (0 : Fin 4).1 ≤ 1 by omega),
      if_pos (show (1 : Fin 4).1 ≤ 1 by omega),
      if_neg (show ¬ (2 : Fin 4).1 ≤ 1 by omega),
      if_neg (show ¬ (3 : Fin 4).1 ≤ 1 by omega)] at ho'
    have hne : ((Real.sqrt 32)⁻¹ : ℝ) ≠ 0 := by positivity
    apply mul_right_cancel₀ hne; linarith [ho']
  have hs : ∀ a b : Fin 4, Z b a = Z a b := fun a b => congr_fun (congr_fun hZ.1 a) b
  ext i j; fin_cases i <;> fin_cases j <;>
    (dsimp [zMat, zVec]; try first | rfl | exact hs _ _ | linarith)

lemma continuous_zMat : Continuous zMat :=
  continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j <;> dsimp [zMat] <;>
      first | exact continuous_apply _ | exact (continuous_apply _).neg

lemma continuous_zVec : Continuous zVec :=
  continuous_pi fun k => by
    have he : ∀ a b : Fin 4, Continuous (fun Z : Mat 3 => Z a b) := fun a b =>
      (continuous_apply b).comp (continuous_apply a)
    fin_cases k <;> exact he _ _

/-! #### Assembling the Pointed Local Homeomorphism `U ≃ₜ W` and `OMA.disproof` -/

def velBoxKA : Set ((Fin 4 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :=
  {q | (∑ i : Fin 4, (q.1 i) ^ 2 ≤ (1 / 16 : ℝ) ^ 2) ∧
       q.2.1 0 ^ 2 + q.2.1 1 ^ 2 + q.2.2 0 ^ 2 + q.2.2 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2}

lemma isCompact_velBoxKA : IsCompact velBoxKA := by
    have hcl : IsClosed velBoxKA :=
      (isClosed_le (continuous_finsetSum _ fun i _ =>
          ((continuous_apply i).comp continuous_fst).pow 2) continuous_const).inter
        (isClosed_le ((((((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).pow 2).add
          (((continuous_apply 1).comp (continuous_fst.comp continuous_snd)).pow 2)).add
          (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).pow 2)).add
          (((continuous_apply 1).comp (continuous_snd.comp continuous_snd)).pow 2))
          continuous_const)
    refine Metric.isCompact_of_isClosed_isBounded hcl
      (isBounded_iff_forall_norm_le.mpr ⟨1, fun q hq => ?_⟩)
    have h1 : ‖q.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      have : (q.1 i) ^ 2 ≤ ∑ k, (q.1 k) ^ 2 :=
        Finset.single_le_sum (f := fun k => (q.1 k) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [hq.1]
    have h2 : ‖q.2.1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      have hq2 : q.2.1 0 ^ 2 + q.2.1 1 ^ 2 + q.2.2 0 ^ 2 + q.2.2 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := hq.2
      have hs0 := sq_nonneg (q.2.1 0); have hs1 := sq_nonneg (q.2.1 1)
      have ht0 := sq_nonneg (q.2.2 0); have ht1 := sq_nonneg (q.2.2 1)
      fin_cases i <;> (dsimp; linarith)
    have h3 : ‖q.2.2‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => by
      rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
      have hq2 : q.2.1 0 ^ 2 + q.2.1 1 ^ 2 + q.2.2 0 ^ 2 + q.2.2 1 ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := hq.2
      have hs0 := sq_nonneg (q.2.1 0); have hs1 := sq_nonneg (q.2.1 1)
      have ht0 := sq_nonneg (q.2.2 0); have ht1 := sq_nonneg (q.2.2 1)
      fin_cases i <;> (dsimp; linarith)
    exact max_le h1 (max_le h2 h3)

lemma continuous_velMap_tuple :
    Continuous (fun q : (Fin 4 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) => velMap q.1 q.2.1 q.2.2) := by
    have hcQ : Continuous (fun q : (Fin 4 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        graphQ (mat2OfVec q.1)) :=
      continuous_graphQ.comp (continuous_pi fun i => continuous_pi fun j =>
        (continuous_apply _).comp continuous_fst)
    have hcu : Continuous (fun q : (Fin 4 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        uCoord q.2.1 q.2.2) :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul
        ((((((continuous_apply 0).comp (continuous_fst.comp continuous_snd)).pow 2).add
          (((continuous_apply 1).comp (continuous_fst.comp continuous_snd)).pow 2)).add
          (((continuous_apply 0).comp (continuous_snd.comp continuous_snd)).pow 2)).add
          (((continuous_apply 1).comp (continuous_snd.comp continuous_snd)).pow 2))))
    have hcD : Continuous (fun q : (Fin 4 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) =>
        diagBlock4 q.2.1 q.2.2) :=
      continuous_pi fun i => continuous_pi fun j => by
        dsimp only [diagBlock4, blockReindex, Matrix.reindex_apply, Matrix.submatrix_apply]
        cases fsf22.symm i with
        | inl a =>
            cases fsf22.symm j with
            | inl b =>
                fin_cases a <;> fin_cases b <;> dsimp [symBlock2]
                · exact hcu.add ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))
                · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)
                · exact (continuous_apply 1).comp (continuous_fst.comp continuous_snd)
                · exact hcu.sub ((continuous_apply 0).comp (continuous_fst.comp continuous_snd))
            | inr _ => exact continuous_const
        | inr a =>
            cases fsf22.symm j with
            | inl _ => exact continuous_const
            | inr b =>
                fin_cases a <;> fin_cases b <;> dsimp [symBlock2]
                · exact hcu.neg.add ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
                · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
                · exact (continuous_apply 1).comp (continuous_snd.comp continuous_snd)
                · exact hcu.neg.sub ((continuous_apply 0).comp (continuous_snd.comp continuous_snd))
    exact (hcQ.mul hcD).mul hcQ.matrix_transpose

theorem not_admitsSmoothManifoldStructure_three : ¬ AdmitsSmoothManifoldStructure 3 := by
  rintro ⟨d, cs, _⟩
  -- Closed box K_A for compact-to-Hausdorff homeomorphism of velMap
  let KA := velBoxKA
  have hKAc : IsCompact KA := isCompact_velBoxKA
  have hvel_cont := continuous_velMap_tuple
  let vKA : KA → UnitSphereP 3 := fun q => ⟨velMap q.1.1 q.1.2.1 q.1.2.2, velMap_mem_sphere q.2.2⟩
  have hvKA_cont : Continuous vKA :=
    Continuous.subtype_mk (hvel_cont.comp continuous_subtype_val) _
  have hvKA_inj : Function.Injective vKA := fun q₁ q₂ h => by
    obtain ⟨hw, hx, hy⟩ := velMap_injective q₁.2.2 q₂.2.2 (congr_arg Subtype.val h)
    exact Subtype.ext (Prod.ext hw (Prod.ext hx hy))
  have hvKA_emb : Topology.IsClosedEmbedding vKA := by
    have : CompactSpace KA := isCompact_iff_compactSpace.mp hKAc
    exact hvKA_cont.isClosedEmbedding hvKA_inj
  have hvKA_surj : ∀ A : ABall, ∃ q : KA,
      (∑ i : Fin 4, (q.1.1 i) ^ 2 < (1 / 16 : ℝ) ^ 2) ∧
      (q.1.2.1 0 ^ 2 + q.1.2.1 1 ^ 2 + q.1.2.2 0 ^ 2 + q.1.2.2 1 ^ 2 < (1 / 16 : ℝ) ^ 2) ∧
      vKA q = A.1 := fun A => by
    obtain ⟨wL, x, y, hw, hxy, heq⟩ := velMap_surj_ball A.1 A.2
    exact ⟨⟨(wL, x, y), hw.le, hxy.le⟩, hw, hxy, Subtype.ext heq⟩
  let invA : ABall → KA := fun A => Classical.choose (hvKA_surj A)
  have hinvA_eq : ∀ A : ABall, vKA (invA A) = A.1 :=
    fun A => (Classical.choose_spec (hvKA_surj A)).2.2
  have hinvA_cont : Continuous invA :=
    hvKA_emb.isEmbedding.continuous_iff.mpr
      (by have : vKA ∘ invA = Subtype.val := funext hinvA_eq; rw [this]; exact continuous_subtype_val)
  -- Open neighborhood U of 0 in CrossSpace
  let splitZ : CrossAmb → (Fin 8 → ℝ) := fun z i => z.1 ⟨i.1, by omega⟩
  let splitL : CrossAmb → (Fin 4 → ℝ) := fun z j => z.1 ⟨8 + j.1, by omega⟩
  let U : Set CrossSpace :=
    {z | ‖zMat (splitZ z.1)‖ < 1 / 2048 ∧
         (∑ i : Fin 4, (splitL z.1 i) ^ 2 < (1 / 16 : ℝ) ^ 2) ∧
         (z.1.2.1 0 ^ 2 + z.1.2.1 1 ^ 2 + z.1.2.2 0 ^ 2 + z.1.2.2 1 ^ 2 < (1 / 16 : ℝ) ^ 2) ∧
         ‖velMap (splitL z.1) z.1.2.1 z.1.2.2 - baseA0‖ < 1 / 4096}
  have hUo : IsOpen U := by
    have hcZ : Continuous (fun z : CrossSpace => splitZ z.1) := continuous_pi fun i =>
      (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)
    have hcL : Continuous (fun z : CrossSpace => splitL z.1) := continuous_pi fun j =>
      (continuous_apply _).comp (continuous_fst.comp continuous_subtype_val)
    have hcx : Continuous (fun z : CrossSpace => z.1.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
    have hcy : Continuous (fun z : CrossSpace => z.1.2.2) :=
      continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
    have ho1 : IsOpen {z : CrossSpace | ‖zMat (splitZ z.1)‖ < 1 / 2048} :=
      isOpen_lt (continuous_norm.comp (continuous_zMat.comp hcZ)) continuous_const
    have ho2 : IsOpen {z : CrossSpace | ∑ i : Fin 4, (splitL z.1 i) ^ 2 < (1 / 16 : ℝ) ^ 2} :=
      isOpen_lt (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hcL).pow 2)
        continuous_const
    have ho3 : IsOpen {z : CrossSpace |
        z.1.2.1 0 ^ 2 + z.1.2.1 1 ^ 2 + z.1.2.2 0 ^ 2 + z.1.2.2 1 ^ 2 < (1 / 16 : ℝ) ^ 2} :=
      isOpen_lt ((((((continuous_apply 0).comp hcx).pow 2).add
        (((continuous_apply 1).comp hcx).pow 2)).add
        (((continuous_apply 0).comp hcy).pow 2)).add
        (((continuous_apply 1).comp hcy).pow 2)) continuous_const
    have ho4 : IsOpen {z : CrossSpace |
        ‖velMap (splitL z.1) z.1.2.1 z.1.2.2 - baseA0‖ < 1 / 4096} :=
      isOpen_lt (continuous_norm.comp ((hvel_cont.comp
        (Continuous.prodMk hcL (Continuous.prodMk hcx hcy))).sub continuous_const))
        continuous_const
    exact ho1.inter (ho2.inter (ho3.inter ho4))
  have h0U : (⟨0, Or.inl rfl⟩ : CrossSpace) ∈ U := by
    have hz0 : zMat (splitZ 0) = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [zMat, splitZ]
    have hl0 : splitL 0 = 0 := rfl
    refine ⟨by rw [hz0, norm_zero]; norm_num, by simp [hl0], by simp, ?_⟩
    change ‖velMap 0 0 0 - baseA0‖ < 1 / 4096
    rw [velMap_zero, sub_self, norm_zero]; norm_num
  -- Open neighborhood W of s₀ in SingularGeodesics 3
  let tauProj : Mat 3 → ℝ := fun Y => 8 * (Y * baseA0).trace
  let zProj : Mat 3 → Mat 3 := fun Y => Y - tauProj Y • baseA0
  have htau_cont : Continuous tauProj :=
    continuous_const.mul ((continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp (continuous_apply i)).comp (continuous_id.mul continuous_const))
  have hzP_cont : Continuous zProj :=
    continuous_id.sub (htau_cont.smul continuous_const)
  let s₀ : SingularGeodesics 3 := ⟨sliceHomeo 3 baseSlice0, baseSlice0_not_regular⟩
  let W : Set (SingularGeodesics 3) :=
    {s | let p := (sliceHomeo 3).symm s.1
         ‖zProj p.1.1‖ < 1 / 2048 ∧
         |tauProj p.1.1| < 1 / 128 ∧
         ‖p.1.2 - baseA0‖ < 1 / 4096}
  have hWo : IsOpen W := by
    have hcp1 : Continuous (fun s : SingularGeodesics 3 => ((sliceHomeo 3).symm s.1).1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp
        ((sliceHomeo 3).continuous_symm.comp continuous_subtype_val))
    have hcp2 : Continuous (fun s : SingularGeodesics 3 => ((sliceHomeo 3).symm s.1).1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp
        ((sliceHomeo 3).continuous_symm.comp continuous_subtype_val))
    exact (isOpen_lt (continuous_norm.comp (hzP_cont.comp hcp1)) continuous_const).inter
      ((isOpen_lt (continuous_abs.comp (htau_cont.comp hcp1)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (hcp2.sub continuous_const)) continuous_const))
  have hs₀W : s₀ ∈ W := by
    change ‖zProj ((sliceHomeo 3).symm s₀.1).1.1‖ < _ ∧ _
    simp only [s₀, (sliceHomeo 3).symm_apply_apply, baseSlice0, zProj, tauProj,
      zero_mul, Matrix.trace_zero, mul_zero, zero_smul, norm_zero, abs_zero, sub_self]
    norm_num
  -- Forward map toW : U → W and inverse toU : W → U
  let zBallOf : U → ZBall := fun u =>
    ⟨zMat (splitZ u.1.1), (zMat_props _).1, (zMat_props _).2, u.2.1⟩
  let aBallOf : U → ABall := fun u =>
    ⟨⟨velMap (splitL u.1.1) u.1.1.2.1 u.1.1.2.2, velMap_mem_sphere u.2.2.2.1.le⟩, u.2.2.2.2⟩
  let sliceOf : U → Slice 3 := fun u =>
    let Z := zBallOf u; let A := aBallOf u; let τ := tauShift Z A
    ⟨(Z.1 + τ • baseA0, A.1.1),
     ⟨by simp [Matrix.IsSymm, Z.2.1.1.eq, baseA0_mem_cartanP.1.eq],
      by simp [Z.2.1.2, baseA0_mem_cartanP.2]⟩,
     A.1.2.1, A.1.2.2, (tauShift_spec Z A).2⟩
  have htau_add : ∀ (Z : ZBall) (τ : ℝ), tauProj (Z.1 + τ • baseA0) = τ := fun Z τ => by
    simp only [tauProj, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
      Z.2.2.1, zero_add, baseA0_sq_trace, smul_eq_mul]
    ring
  have hzP_add : ∀ (Z : ZBall) (τ : ℝ), zProj (Z.1 + τ • baseA0) = Z.1 := fun Z τ => by
    simp [zProj, htau_add Z τ]
  let toW : U → W := fun u =>
    have hsing : ¬ IsRegularGeodesic (sliceHomeo 3 (sliceOf u)) := by
      rw [isRegularGeodesic_slice_iff (by omega)]
      exact (velMap_not_inj_iff u.2.2.2.1.le).mpr u.1.2
    ⟨⟨sliceHomeo 3 (sliceOf u), hsing⟩, by
      show ‖zProj ((sliceHomeo 3).symm (sliceHomeo 3 (sliceOf u))).1.1‖ < _ ∧ _
      rw [(sliceHomeo 3).symm_apply_apply]
      exact ⟨by rw [hzP_add]; exact u.2.1,
        by rw [htau_add]; exact (tauShift_spec (zBallOf u) (aBallOf u)).1,
        u.2.2.2.2⟩⟩
  let joinW : (Fin 8 → ℝ) → (Fin 4 → ℝ) → (Fin 12 → ℝ) := fun a b k =>
    if hk : k.1 < 8 then a ⟨k.1, hk⟩ else b ⟨k.1 - 8, by omega⟩
  let toU : W → U := fun w =>
    let p := (sliceHomeo 3).symm w.1.1
    let Z : Mat 3 := zProj p.1.1
    have hZc : Z ∈ cartanP 3 :=
      ⟨by simp [Z, zProj, Matrix.IsSymm, p.2.1.1.eq, baseA0_mem_cartanP.1.eq],
       by simp [Z, zProj, p.2.1.2, baseA0_mem_cartanP.2]⟩
    have hZo : (Z * baseA0).trace = 0 := by
      simp only [Z, zProj, tauProj, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
        Matrix.trace_smul, baseA0_sq_trace, smul_eq_mul]
      ring
    let Ab : ABall := ⟨⟨p.1.2, p.2.2.1, p.2.2.2.1⟩, w.2.2.2⟩
    let q := invA Ab
    have hq_spec := Classical.choose_spec (hvKA_surj Ab)
    have hcross : q.1.2.1 = 0 ∨ q.1.2.2 = 0 := by
      have hsr : ¬ IsRegularGeodesic (sliceHomeo 3 p) := by
        rw [(sliceHomeo 3).apply_symm_apply]; exact w.1.2
      rw [isRegularGeodesic_slice_iff (by omega)] at hsr
      have hveq : velMap q.1.1 q.1.2.1 q.1.2.2 = p.1.2 := congr_arg Subtype.val hq_spec.2.2
      have hqb : q.1.2.1 0 ^ 2 + q.1.2.1 1 ^ 2 + q.1.2.2 0 ^ 2 + q.1.2.2 1 ^ 2 ≤
          (1 / 16 : ℝ) ^ 2 := q.2.2
      refine (velMap_not_inj_iff (wL := q.1.1) hqb).mp fun hinj => hsr ?_
      have : (isHermitian_of_isSymm (velMap_mem_sphere (wL := q.1.1) hqb).1.1).eigenvalues =
          (isHermitian_of_isSymm p.2.2.1.1).eigenvalues := by
        congr 1
      rwa [← this]
    let zc : CrossSpace := ⟨(joinW (zVec Z) q.1.1, q.1.2.1, q.1.2.2), hcross⟩
    have hspZ : splitZ zc.1 = zVec Z := funext fun i => by simp [splitZ, zc, joinW, i.2]
    have hspL : splitL zc.1 = q.1.1 := funext fun j => by
      have hnl : ¬ 8 + j.1 < 8 := by omega
      simp [splitL, zc, joinW, hnl]
    ⟨zc, by rw [hspZ, zMat_zVec hZc hZo]; exact w.2.1,
     by rw [hspL]; exact hq_spec.1,
     hq_spec.2.1,
     by rw [hspL, show velMap q.1.1 q.1.2.1 q.1.2.2 = p.1.2 from
          congr_arg Subtype.val hq_spec.2.2]; exact w.2.2.2⟩
  have hleft : Function.LeftInverse toU toW := fun u => by
    apply Subtype.ext; apply Subtype.ext
    dsimp only [toU, toW]
    simp only [(sliceHomeo 3).symm_apply_apply]
    have hz_eq : zVec (zProj (sliceOf u).1.1) = splitZ u.1.1 := by
      change zVec (zProj ((zBallOf u).1 + tauShift (zBallOf u) (aBallOf u) • baseA0)) = _
      rw [hzP_add]; exact zVec_zMat _
    let qu : KA := ⟨(splitL u.1.1, u.1.1.2.1, u.1.1.2.2), u.2.2.1.le, u.2.2.2.1.le⟩
    have hq_eq : invA (aBallOf u) = qu :=
      hvKA_inj ((hinvA_eq (aBallOf u)).trans (Subtype.ext rfl))
    have h1 : (invA (aBallOf u)).1.1 = splitL u.1.1 := congr_arg (fun q : KA => q.1.1) hq_eq
    have h2 : (invA (aBallOf u)).1.2.1 = u.1.1.2.1 := congr_arg (fun q : KA => q.1.2.1) hq_eq
    have h3 : (invA (aBallOf u)).1.2.2 = u.1.1.2.2 := congr_arg (fun q : KA => q.1.2.2) hq_eq
    refine Prod.ext (funext fun k => ?_) (Prod.ext h2 h3)
    dsimp only [joinW]
    rw [hz_eq, h1]
    split_ifs with hk
    · rfl
    · exact congr_arg u.1.1.1 (Fin.ext (by dsimp; omega))
  have hright : Function.RightInverse toU toW := fun w => by
    apply Subtype.ext; apply Subtype.ext
    let p := (sliceHomeo 3).symm w.1.1
    suffices sliceOf (toU w) = p by
      change sliceHomeo 3 (sliceOf (toU w)) = w.1.1
      rw [this]; exact (sliceHomeo 3).apply_symm_apply w.1.1
    apply Subtype.ext
    have hZc : zProj p.1.1 ∈ cartanP 3 :=
      ⟨by simp [zProj, Matrix.IsSymm, p.2.1.1.eq, baseA0_mem_cartanP.1.eq],
       by simp [zProj, p.2.1.2, baseA0_mem_cartanP.2]⟩
    have hZo : (zProj p.1.1 * baseA0).trace = 0 := by
      simp only [zProj, tauProj, Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub,
        Matrix.trace_smul, baseA0_sq_trace, smul_eq_mul]; ring
    let Ab : ABall := ⟨⟨p.1.2, p.2.2.1, p.2.2.2.1⟩, w.2.2.2⟩
    have hZ_eq : (zBallOf (toU w)).1 = zProj p.1.1 := by
      have : splitZ (toU w).1.1 = zVec (zProj p.1.1) := funext fun i => by
        simp [toU, p, splitZ, joinW, i.2]
      change zMat (splitZ (toU w).1.1) = _
      rw [this, zMat_zVec hZc hZo]
    have hA_eq : aBallOf (toU w) = Ab := by
      apply Subtype.ext; apply Subtype.ext
      have hspL : splitL (toU w).1.1 = (invA Ab).1.1 := funext fun j => by
        have hnl : ¬ 8 + j.1 < 8 := by omega
        simp [toU, p, Ab, splitL, joinW, hnl]
      change velMap (splitL (toU w).1.1) (invA Ab).1.2.1 (invA Ab).1.2.2 = p.1.2
      rw [hspL]; exact congr_arg Subtype.val (hinvA_eq Ab)
    have hZb_eq : zBallOf (toU w) = ⟨zProj p.1.1, hZc, hZo, w.2.1⟩ := Subtype.ext hZ_eq
    have hdecomp : zProj p.1.1 + tauProj p.1.1 • baseA0 = p.1.1 := sub_add_cancel _ _
    have hfn_p : sliceFn (zProj p.1.1) p.1.2 (tauProj p.1.1) = 0 := by
      dsimp [sliceFn]; rw [hdecomp]; exact p.2.2.2.2
    have htau_eq : tauShift (zBallOf (toU w)) (aBallOf (toU w)) = tauProj p.1.1 := by
      let Zp : ZBall := ⟨zProj p.1.1, hZc, hZo, w.2.1⟩
      have hsh : tauShift (zBallOf (toU w)) (aBallOf (toU w)) = tauShift Zp Ab :=
        congr_arg₂ tauShift hZb_eq hA_eq
      rw [hsh]
      obtain ⟨ht1, hz1⟩ := tauShift_spec Zp Ab
      exact sliceFn_inj (Z := zProj p.1.1) (A := Ab.1) w.2.1 w.2.2.2 ht1.le w.2.2.1.le
        (hz1.trans hfn_p.symm)
    refine Prod.ext ?_ (congr_arg (fun a : ABall => a.1.1) hA_eq)
    change (zBallOf (toU w)).1 + tauShift (zBallOf (toU w)) (aBallOf (toU w)) • baseA0 = p.1.1
    rw [hZ_eq, htau_eq, hdecomp]
  have htoW_cont : Continuous toW := by
    have hcZ : Continuous zBallOf := Continuous.subtype_mk
      (continuous_zMat.comp (continuous_pi fun i => (continuous_apply _).comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))) _
    have hcA : Continuous aBallOf := Continuous.subtype_mk (Continuous.subtype_mk
      (hvel_cont.comp (Continuous.prodMk
        (continuous_pi fun j => (continuous_apply _).comp
          (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)))
        (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)))) _) _
    have hctau : Continuous (fun u : U => tauShift (zBallOf u) (aBallOf u)) :=
      continuous_tauShift_comp hcZ hcA
    have hcSl : Continuous sliceOf := Continuous.subtype_mk (Continuous.prodMk
      ((continuous_subtype_val.comp hcZ).add (continuous_mat_smul hctau continuous_const))
      (continuous_subtype_val.comp (continuous_subtype_val.comp hcA))) _
    exact Continuous.subtype_mk (Continuous.subtype_mk
      ((sliceHomeo 3).continuous.comp hcSl) _) _
  have htoU_cont : Continuous toU := by
    have hcp : Continuous (fun w : W => (sliceHomeo 3).symm w.1.1) :=
      (sliceHomeo 3).continuous_symm.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    have hczv : Continuous (fun w : W => zVec (zProj ((sliceHomeo 3).symm w.1.1).1.1)) :=
      continuous_zVec.comp (hzP_cont.comp (continuous_fst.comp (continuous_subtype_val.comp hcp)))
    have hcAb : Continuous (fun w : W =>
        (⟨⟨((sliceHomeo 3).symm w.1.1).1.2,
           ((sliceHomeo 3).symm w.1.1).2.2.1,
           ((sliceHomeo 3).symm w.1.1).2.2.2.1⟩, w.2.2.2⟩ : ABall)) :=
      Continuous.subtype_mk (Continuous.subtype_mk
        (continuous_snd.comp (continuous_subtype_val.comp hcp)) _) _
    have hcq : Continuous (fun w : W => (invA (⟨⟨((sliceHomeo 3).symm w.1.1).1.2,
        ((sliceHomeo 3).symm w.1.1).2.2.1,
        ((sliceHomeo 3).symm w.1.1).2.2.2.1⟩, w.2.2.2⟩ : ABall)).1) :=
      continuous_subtype_val.comp (hinvA_cont.comp hcAb)
    have hcjoin : Continuous (fun w : W =>
        joinW (zVec (zProj ((sliceHomeo 3).symm w.1.1).1.1))
          (invA ⟨⟨((sliceHomeo 3).symm w.1.1).1.2,
            ((sliceHomeo 3).symm w.1.1).2.2.1,
            ((sliceHomeo 3).symm w.1.1).2.2.2.1⟩, w.2.2.2⟩).1.1) :=
      continuous_pi fun k => by
        dsimp only [joinW]; split_ifs with hk
        · exact (continuous_apply (⟨k.1, hk⟩ : Fin 8)).comp hczv
        · exact (continuous_apply (⟨k.1 - 8, by omega⟩ : Fin 4)).comp (continuous_fst.comp hcq)
    exact Continuous.subtype_mk (Continuous.subtype_mk
      (Continuous.prodMk hcjoin (continuous_snd.comp hcq)) _) _
  let eHomeo : U ≃ₜ W :=
    { toFun := toW
      invFun := toU
      left_inv := hleft
      right_inv := hright
      continuous_toFun := htoW_cont
      continuous_invFun := htoU_cont }
  have he0 : eHomeo ⟨⟨0, Or.inl rfl⟩, h0U⟩ = ⟨s₀, hs₀W⟩ := by
    apply Subtype.ext; apply Subtype.ext
    change sliceHomeo 3 (sliceOf ⟨⟨0, Or.inl rfl⟩, h0U⟩) = sliceHomeo 3 baseSlice0
    congr 1; apply Subtype.ext
    have hZ0 : (zBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩).1 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [zBallOf, zMat, splitZ]
    have hA0 : (aBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩).1.1 = baseA0 := velMap_zero
    have htau0 : tauShift (zBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩)
        (aBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩) = 0 := by
      have hsp := tauShift_spec (zBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩)
        (aBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩)
      refine sliceFn_inj (zBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩).2.2.2
        (aBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩).2 hsp.1.le (by simp) ?_
      rw [hsp.2]; simp [sliceFn, hZ0, hA0, NormedSpace.exp_zero, baseA0_mem_cartanP.2]
    refine Prod.ext ?_ hA0
    change (zBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩).1 +
      tauShift (zBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩) (aBallOf ⟨⟨0, Or.inl rfl⟩, h0U⟩) • baseA0 = 0
    simp [hZ0, htau0]
  exact not_chartedSpace_of_cross_nbhd hWo hs₀W hUo h0U eHomeo he0 d cs

end Mo487116

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487116.main) :=
  fun h => (h 3 (by omega)).elim
    Mo487116.not_admitsSmoothManifoldStructure_three
    Mo487116.not_isHomogeneousSpaceOfSL_three
