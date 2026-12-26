-- Credit: @GusEllerm
import OMAReductions.R_mo_514729_R2
import Mathlib

open OMA.S_mo_514729 OMA.R_mo_514729_R2
open scoped BigOperators Matrix

namespace OMA.P_mo_514729_R2_H2

/-! ### Part 1: Subset-sum representation of `mass` -/

private def delta (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => a (k + 1) - a k

private def subsetSum (a : ℕ → ℕ) (n : ℕ) (u : Fin (n + 1) → Bool) : ℕ :=
  ∑ k : Fin (n + 1), if u k then delta a k else 0

private def bitWeight (p : ℝ) (n : ℕ) (u : Fin (n + 1) → Bool) : ℝ :=
  ∏ k : Fin (n + 1), if u k then (1 - p) else p

private lemma a_eq_one_add_sum {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 2) (n : ℕ) :
    a n = 1 + ∑ k : Fin (n + 1), delta a k := by
  induction n with
  | zero => simp [delta, h0]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hlt : a n < a (n + 1) := ha (Nat.lt_succ_self n)
    change a (n + 1) = 1 + ((∑ x : Fin (n + 1), delta a x) + (a (n + 1) - a n))
    omega

private lemma subsetSum_lt {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 2)
    (n : ℕ) (u : Fin (n + 1) → Bool) : subsetSum a n u < a n := by
  have hle : subsetSum a n u ≤ ∑ k : Fin (n + 1), delta a k := by
    unfold subsetSum
    apply Finset.sum_le_sum
    intro k _
    split_ifs <;> omega
  have heq := a_eq_one_add_sum ha h0 n
  omega

private lemma mass_eq_sum {a : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 2)
    (p : ℝ) (n : ℕ) (i : ℕ) :
    mass a p n i =
      ∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) → Bool => subsetSum a n u = i),
        bitWeight p n u := by
  induction n generalizing i with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) =
        {fun _ => false, fun _ => true} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases h : u 0 with
      | false => left; ext j; fin_cases j; exact h
      | true => right; ext j; fin_cases j; exact h
    have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
      intro h; have := congrFun h 0; simp at this
    rw [huniv, Finset.filter_insert, Finset.filter_singleton]
    have hs0 : subsetSum a 0 (fun _ => false) = 0 := by simp [subsetSum]
    have hs1 : subsetSum a 0 (fun _ => true) = 1 := by simp [subsetSum, delta]
    have hw0 : bitWeight p 0 (fun _ => false) = p := by simp [bitWeight]
    have hw1 : bitWeight p 0 (fun _ => true) = 1 - p := by simp [bitWeight]
    rw [hs0, hs1]
    by_cases hi0 : i = 0
    · subst hi0; simp [mass, hw0]
    · by_cases hi1 : i = 1
      · subst hi1; simp [mass, hw1]
      · simp [mass, hi0, hi1, eq_comm]
  | succ n ih =>
    let e : (Fin (n + 1) → Bool) × Bool ≃ (Fin (n + 2) → Bool) :=
      { toFun := fun ⟨u, b⟩ => Fin.snoc u b
        invFun := fun v => (Fin.init v, v (Fin.last (n + 1)))
        left_inv := fun ⟨u, b⟩ => by
          ext k
          · simp [Fin.init_snoc]
          · simp [Fin.snoc_last]
        right_inv := fun v => by
          ext k
          refine Fin.lastCases ?_ ?_ k
          · simp [Fin.snoc_last]
          · intro j; simp [Fin.snoc_castSucc, Fin.init] }
    have hsum_snoc : ∀ (u : Fin (n + 1) → Bool) (b : Bool),
        subsetSum a (n + 1) (Fin.snoc u b) =
          subsetSum a n u + if b then (a (n + 1) - a n) else 0 := by
      intro u b
      unfold subsetSum
      rw [Fin.sum_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last, delta]
    have hw_snoc : ∀ (u : Fin (n + 1) → Bool) (b : Bool),
        bitWeight p (n + 1) (Fin.snoc u b) =
          bitWeight p n u * (if b then (1 - p) else p) := by
      intro u b
      unfold bitWeight
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    have hsplit :
        ∑ v ∈ Finset.univ.filter (fun v : Fin (n + 2) → Bool => subsetSum a (n + 1) v = i),
          bitWeight p (n + 1) v =
        (∑ u ∈ Finset.univ.filter (fun u : Fin (n + 1) → Bool => subsetSum a n u = i),
          p * bitWeight p n u) +
        (∑ u ∈ Finset.univ.filter
            (fun u : Fin (n + 1) → Bool => subsetSum a n u + (a (n + 1) - a n) = i),
          (1 - p) * bitWeight p n u) := by
      rw [Finset.sum_filter]
      have h1 :
          ∑ v : Fin (n + 2) → Bool,
            (if subsetSum a (n + 1) v = i then bitWeight p (n + 1) v else 0) =
          ∑ x : (Fin (n + 1) → Bool) × Bool,
            (if subsetSum a (n + 1) (e x) = i then bitWeight p (n + 1) (e x) else 0) :=
        (Equiv.sum_comp e _).symm
      rw [h1, Fintype.sum_prod_type_right, Fintype.sum_bool]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _
        change (if subsetSum a (n + 1) (Fin.snoc u false) = i then
            bitWeight p (n + 1) (Fin.snoc u false) else 0) = _
        rw [hsum_snoc, hw_snoc]
        simp [mul_comm]
      · rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro u _
        change (if subsetSum a (n + 1) (Fin.snoc u true) = i then
            bitWeight p (n + 1) (Fin.snoc u true) else 0) = _
        rw [hsum_snoc, hw_snoc]
        simp [mul_comm]
    rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum]
    change p * (if i < a n then mass a p n i else 0) +
      (1 - p) * (if a (n + 1) - a n ≤ i ∧ i < a (n + 1) then
        mass a p n (i - (a (n + 1) - a n)) else 0) = _
    congr 1
    · congr 1
      rw [ih i]
      by_cases hi : i < a n
      · simp [hi]
      · simp only [hi, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro u hu
        exfalso
        have hlt := subsetSum_lt ha h0 n u
        rw [(Finset.mem_filter.mp hu).2] at hlt
        exact hi hlt
    · congr 1
      by_cases hcond : a (n + 1) - a n ≤ i ∧ i < a (n + 1)
      · simp only [hcond, ↓reduceIte, ih]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · simp only [hcond, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro u hu
        exfalso
        have heq := (Finset.mem_filter.mp hu).2
        have hlt := subsetSum_lt ha h0 n u
        have hmono : a n < a (n + 1) := ha (Nat.lt_succ_self n)
        exact hcond ⟨by omega, by omega⟩

private lemma sum_f_mass_eq {a b : ℕ → ℕ} (ha : StrictMono a) (h0 : a 0 = 2)
    (hb : StrictMono b) (hb0 : b 0 = 2) (n : ℕ)
    (hcoll : ∀ u v : Fin (n + 1) → Bool,
      subsetSum a n u = subsetSum a n v ↔ subsetSum b n u = subsetSum b n v)
    (p : ℝ) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    (∑ i ∈ Finset.range (a n), f (mass a p n i)) =
      ∑ i ∈ Finset.range (b n), f (mass b p n i) := by
  let Sa := Finset.univ.image (subsetSum a n)
  let Sb := Finset.univ.image (subsetSum b n)
  have hSa_sub : Sa ⊆ Finset.range (a n) := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨u, _, rfl⟩
    exact Finset.mem_range.mpr (subsetSum_lt ha h0 n u)
  have hSb_sub : Sb ⊆ Finset.range (b n) := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨u, _, rfl⟩
    exact Finset.mem_range.mpr (subsetSum_lt hb hb0 n u)
  have hLHS : ∑ i ∈ Finset.range (a n), f (mass a p n i) =
      ∑ i ∈ Sa, f (mass a p n i) := by
    symm
    apply Finset.sum_subset hSa_sub
    intro i _ hi
    have hzero : mass a p n i = 0 := by
      rw [mass_eq_sum ha h0]
      apply Finset.sum_eq_zero
      intro u hu
      exfalso
      exact hi (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩)
    rw [hzero, hf0]
  have hRHS : ∑ j ∈ Finset.range (b n), f (mass b p n j) =
      ∑ j ∈ Sb, f (mass b p n j) := by
    symm
    apply Finset.sum_subset hSb_sub
    intro j _ hj
    have hzero : mass b p n j = 0 := by
      rw [mass_eq_sum hb hb0]
      apply Finset.sum_eq_zero
      intro u hu
      exfalso
      exact hj (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, (Finset.mem_filter.mp hu).2⟩)
    rw [hzero, hf0]
  rw [hLHS, hRHS]
  classical
  let φ : ℕ → ℕ := fun i =>
    if h : ∃ u : Fin (n + 1) → Bool, subsetSum a n u = i then
      subsetSum b n (Classical.choose h)
    else 0
  let ψ : ℕ → ℕ := fun j =>
    if h : ∃ u : Fin (n + 1) → Bool, subsetSum b n u = j then
      subsetSum a n (Classical.choose h)
    else 0
  refine Finset.sum_nbij' φ ψ ?_ ?_ ?_ ?_ ?_
  · intro i hi
    have hex : ∃ u, subsetSum a n u = i := by
      rcases Finset.mem_image.mp hi with ⟨u, _, hu⟩; exact ⟨u, hu⟩
    simp only [φ, dif_pos hex]
    exact Finset.mem_image.mpr ⟨Classical.choose hex, Finset.mem_univ _, rfl⟩
  · intro j hj
    have hex : ∃ u, subsetSum b n u = j := by
      rcases Finset.mem_image.mp hj with ⟨u, _, hu⟩; exact ⟨u, hu⟩
    simp only [ψ, dif_pos hex]
    exact Finset.mem_image.mpr ⟨Classical.choose hex, Finset.mem_univ _, rfl⟩
  · intro i hi
    have hex : ∃ u, subsetSum a n u = i := by
      rcases Finset.mem_image.mp hi with ⟨u, _, hu⟩; exact ⟨u, hu⟩
    have hφ : φ i = subsetSum b n (Classical.choose hex) := dif_pos hex
    rw [hφ]
    have hu : subsetSum a n (Classical.choose hex) = i := Classical.choose_spec hex
    have hex2 : ∃ v, subsetSum b n v = subsetSum b n (Classical.choose hex) :=
      ⟨Classical.choose hex, rfl⟩
    have hψ : ψ (subsetSum b n (Classical.choose hex)) = subsetSum a n (Classical.choose hex2) :=
      dif_pos hex2
    rw [hψ]
    exact ((hcoll _ _).mpr (Classical.choose_spec hex2)).trans hu
  · intro j hj
    have hex : ∃ u, subsetSum b n u = j := by
      rcases Finset.mem_image.mp hj with ⟨u, _, hu⟩; exact ⟨u, hu⟩
    have hψ : ψ j = subsetSum a n (Classical.choose hex) := dif_pos hex
    rw [hψ]
    have hu : subsetSum b n (Classical.choose hex) = j := Classical.choose_spec hex
    have hex2 : ∃ v, subsetSum a n v = subsetSum a n (Classical.choose hex) :=
      ⟨Classical.choose hex, rfl⟩
    have hφ : φ (subsetSum a n (Classical.choose hex)) = subsetSum b n (Classical.choose hex2) :=
      dif_pos hex2
    rw [hφ]
    exact ((hcoll _ _).mp (Classical.choose_spec hex2)).trans hu
  · intro i hi
    have hex : ∃ u, subsetSum a n u = i := by
      rcases Finset.mem_image.mp hi with ⟨u, _, hu⟩; exact ⟨u, hu⟩
    have hφ : φ i = subsetSum b n (Classical.choose hex) := dif_pos hex
    rw [hφ]
    have hu : subsetSum a n (Classical.choose hex) = i := Classical.choose_spec hex
    congr 1
    rw [mass_eq_sum ha h0, mass_eq_sum hb hb0]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h1 : subsetSum a n w = i ↔ subsetSum a n w = subsetSum a n (Classical.choose hex) := by
      rw [hu]
    exact h1.trans (hcoll w (Classical.choose hex))

/-! ### Part 2: Elementary Linear Algebra, Cramer/Leibniz Bounds & Carathéodory -/

private lemma abs_det_le_factorial {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ)
    (hM : ∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) :
    |M.det| ≤ (m.factorial : ℤ) := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin m), (Equiv.Perm.sign σ : ℤ) • ∏ i, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin m), |(Equiv.Perm.sign σ : ℤ) • ∏ i, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), (1 : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        rw [smul_eq_mul, abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul, Finset.abs_prod]
        apply Finset.prod_le_one
        · intro i _; exact abs_nonneg _
        · intro i _
          rcases hM (σ i) i with h | h | h <;> simp [h]
    _ = (m.factorial : ℤ) := by
        simp [Fintype.card_perm]

private def dot {n : ℕ} (c : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℚ) : ℚ :=
  ∑ k : Fin (n + 1), (c k : ℚ) * x k

private lemma dot_add {n : ℕ} (c : Fin (n + 1) → ℤ) (x y : Fin (n + 1) → ℚ) :
    dot c (x + y) = dot c x + dot c y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

private lemma dot_sub {n : ℕ} (c : Fin (n + 1) → ℤ) (x y : Fin (n + 1) → ℚ) :
    dot c (x - y) = dot c x - dot c y := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

private lemma dot_smul {n : ℕ} (c : Fin (n + 1) → ℤ) (t : ℚ) (x : Fin (n + 1) → ℚ) :
    dot c (t • x) = t * dot c x := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _; ring

private lemma dot_neg {n : ℕ} (c : Fin (n + 1) → ℤ) (x : Fin (n + 1) → ℚ) :
    dot c (-x) = -dot c x := by
  simp [dot, Finset.sum_neg_distrib]

private lemma dot_zero {n : ℕ} (c : Fin (n + 1) → ℤ) : dot c 0 = 0 := by
  simp [dot]

private lemma dot_sum {n : ℕ} {ι : Type*} (s : Finset ι) (c : Fin (n + 1) → ℤ)
    (g : ι → Fin (n + 1) → ℚ) :
    dot c (∑ i ∈ s, g i) = ∑ i ∈ s, dot c (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, dot_add, ih]

private def extZero {n : ℕ} (v : Fin n → ℚ) : Fin (n + 1) → ℚ :=
  Fin.cons 0 v

private def tailVec {n : ℕ} (x : Fin (n + 1) → ℚ) : Fin n → ℚ :=
  fun j => x j.succ

private lemma dot_extZero {n : ℕ} (c : Fin (n + 1) → ℤ) (v : Fin n → ℚ) :
    dot c (extZero v) = ∑ j : Fin n, (c j.succ : ℚ) * v j := by
  unfold dot extZero
  rw [Fin.sum_univ_succ]
  simp

private lemma extZero_tailVec {n : ℕ} {w : Fin (n + 1) → ℚ} (hw0 : w 0 = 0) :
    extZero (tailVec w) = w := by
  ext k
  refine Fin.cases ?_ ?_ k
  · simp [extZero, hw0]
  · intro j; simp [extZero, tailVec]

private def orthSubspace {n : ℕ} (T : Finset (Fin (n + 1) → ℤ)) :
    Submodule ℚ (Fin n → ℚ) where
  carrier := {v | ∀ c ∈ T, ∑ j : Fin n, (c j.succ : ℚ) * v j = 0}
  add_mem' := fun hx hy c hc => by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hx c hc, hy c hc, add_zero]
  zero_mem' := fun _ _ => by simp
  smul_mem' := fun a x hx c hc => by
    have h := hx c hc
    calc ∑ j : Fin n, (c j.succ : ℚ) * (a • x) j
        = a * ∑ j : Fin n, (c j.succ : ℚ) * x j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; simp [smul_eq_mul]; ring
      _ = 0 := by rw [h, mul_zero]

private def rowSpan {n : ℕ} (T : Finset (Fin (n + 1) → ℤ)) :
    Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ ((fun c : Fin (n + 1) → ℤ => fun j : Fin n => (c j.succ : ℚ)) '' (T : Set _))

/-- Dimension duality: `finrank (rowSpan T) + finrank (orthSubspace T) = n`. -/
private lemma finrank_rowSpan_add_orth {n : ℕ} (T : Finset (Fin (n + 1) → ℤ)) :
    Module.finrank ℚ (rowSpan T) + Module.finrank ℚ (orthSubspace T) = n := by
  let M : Matrix T (Fin n) ℚ := fun c j => (c.1 j.succ : ℚ)
  let L : (Fin n → ℚ) →ₗ[ℚ] (T → ℚ) := Matrix.mulVecLin M
  let LT : (T → ℚ) →ₗ[ℚ] (Fin n → ℚ) := Matrix.mulVecLin Mᵀ
  have hker : LinearMap.ker L = orthSubspace T := by
    ext v
    rw [LinearMap.mem_ker, funext_iff]
    simp only [L, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Subtype.forall]
    rfl
  have hrangeLT : LinearMap.range LT = rowSpan T := by
    apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      have hvec : LT w = ∑ c : T, w c • (fun j : Fin n => (c.1 j.succ : ℚ)) := by
        ext j
        simp only [LT, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl; intro c _
        change M c j * w c = w c * M c j; ring
      rw [hvec]
      exact Submodule.sum_mem _ fun c _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨c.1, c.2, rfl⟩)
    · rw [rowSpan, Submodule.span_le]
      rintro _ ⟨c, hc, rfl⟩
      refine ⟨Pi.single ⟨c, hc⟩ 1, ?_⟩
      ext j
      change (Mᵀ *ᵥ Pi.single ⟨c, hc⟩ 1) j = (c j.succ : ℚ)
      simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
  have hrank : Module.finrank ℚ (LinearMap.range L) = Module.finrank ℚ (rowSpan T) := by
    rw [← hrangeLT]
    exact (Matrix.rank_transpose M).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hker, hrank, Module.finrank_fin_fun] at hrn
  exact hrn

/-- If `orthSubspace T` has finrank 0, then `rowSpan T = ⊤`. -/
private lemma rowSpan_eq_top_of_finrank_orth_zero {n : ℕ} (T : Finset (Fin (n + 1) → ℤ))
    (h : Module.finrank ℚ (orthSubspace T) = 0) : rowSpan T = ⊤ := by
  have hsum := finrank_rowSpan_add_orth T
  rw [h, add_zero] at hsum
  exact Submodule.eq_top_of_finrank_eq (by rw [hsum, Module.finrank_fin_fun])

/-- Vertex bound: if `orthSubspace T = ⊥` and `x 0 = 1` and `∀ c ∈ T, dot c x = 0`,
with all `c ∈ T` ternary, then `∀ k, |x k| ≤ n!`. -/
private lemma vertex_bound {n : ℕ} (T : Finset (Fin (n + 1) → ℤ))
    (hT : ∀ c ∈ T, ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1)
    (x : Fin (n + 1) → ℚ) (hx0 : x 0 = 1) (hxT : ∀ c ∈ T, dot c x = 0)
    (horth : Module.finrank ℚ (orthSubspace T) = 0) :
    ∀ k : Fin (n + 1), |x k| ≤ (n.factorial : ℚ) := by
  have hspan : rowSpan T = ⊤ := rowSpan_eq_top_of_finrank_orth_zero T horth
  let gens : Set (Fin n → ℚ) :=
    (fun c : Fin (n + 1) → ℤ => fun j : Fin n => (c j.succ : ℚ)) '' (T : Set _)
  obtain ⟨s, hs_sub, hs_span_eq, hs_li⟩ := exists_linearIndependent ℚ gens
  have hs_span : Submodule.span ℚ s = ⊤ := by
    rw [hs_span_eq]; exact hspan
  have hs_fin : s.Finite := (Set.Finite.image _ T.finite_toSet).subset hs_sub
  haveI := hs_fin.fintype
  have hcard : Fintype.card s = n := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hs_span, finrank_top,
      Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin n ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  have hchoose : ∀ i : Fin n, ∃ c ∈ T, (fun j : Fin n => (c j.succ : ℚ)) = (e i).1 := by
    intro i
    have hmem : (e i).1 ∈ gens := hs_sub (e i).2
    rcases hmem with ⟨c, hc, hceq⟩
    exact ⟨c, hc, hceq⟩
  choose cs hcs_mem hcs_eq using hchoose
  let A : Matrix (Fin n) (Fin n) ℤ := fun i j => cs i j.succ
  let Aq : Matrix (Fin n) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  have hA_li : LinearIndependent ℚ Aq.row := by
    have heq : Aq.row = (fun i : Fin n => (e i).1) := by
      ext i j
      change (cs i j.succ : ℚ) = (e i).1 j
      rw [← hcs_eq i]
    rw [heq]
    exact hs_li.comp e e.injective
  have hAq_det : Aq.det ≠ 0 := by
    have hu : IsUnit Aq := Matrix.linearIndependent_rows_iff_isUnit.mp hA_li
    exact (Matrix.isUnit_iff_isUnit_det Aq).mp hu |>.ne_zero
  have hAdet_int : A.det ≠ 0 := by
    intro h0
    apply hAq_det
    have : Aq.det = (A.det : ℚ) := by
      simpa [Aq] using (RingHom.map_det (Int.castRingHom ℚ) A).symm
    rw [this, h0, Int.cast_zero]
  have hmul : Aq.mulVec (tailVec x) = fun i => -(cs i 0 : ℚ) := by
    ext i
    have h0 := hxT (cs i) (hcs_mem i)
    unfold dot at h0
    rw [Fin.sum_univ_succ, hx0, mul_one] at h0
    change ∑ j : Fin n, (cs i j.succ : ℚ) * x j.succ = -(cs i 0 : ℚ)
    linarith
  intro k
  refine Fin.cases ?_ ?_ k
  · rw [hx0, abs_one]
    exact_mod_cast Nat.factorial_pos n
  · intro j
    have hcj : (Aq.cramer (Aq.mulVec (tailVec x))) j = Aq.det * x j.succ := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec]
      rfl
    rw [hmul] at hcj
    let B : Matrix (Fin n) (Fin n) ℤ := A.updateCol j (fun i => -cs i 0)
    have hBq : Aq.updateCol j (fun i => -(cs i 0 : ℚ)) = B.map (Int.cast : ℤ → ℚ) := by
      ext i l
      by_cases hl : l = j
      · subst hl
        simp only [Matrix.updateCol_self, Matrix.map_apply, B, Int.cast_neg]
      · dsimp only [B, Aq]
        rw [Matrix.updateCol_ne hl, Matrix.map_apply, Matrix.map_apply, Matrix.updateCol_ne hl]
    have hdetB : (Aq.cramer (fun i => -(cs i 0 : ℚ))) j = (B.det : ℚ) := by
      rw [Matrix.cramer_apply, hBq]
      exact (RingHom.map_det (Int.castRingHom ℚ) B).symm
    have hdetA : Aq.det = (A.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) A).symm
    rw [hdetB, hdetA] at hcj
    have hB_tern : ∀ i l, B i l = -1 ∨ B i l = 0 ∨ B i l = 1 := by
      intro i l
      by_cases hl : l = j
      · subst hl
        simp only [B, Matrix.updateCol_self]
        rcases hT (cs i) (hcs_mem i) 0 with h | h | h <;> simp [h]
      · have hval : B i l = cs i l.succ := Matrix.updateCol_ne hl
        rw [hval]
        exact hT (cs i) (hcs_mem i) l.succ
    have hB_le : |B.det| ≤ (n.factorial : ℤ) := abs_det_le_factorial B hB_tern
    have hA_ge : (1 : ℤ) ≤ |A.det| := Int.one_le_abs hAdet_int
    have habs_eq : |(A.det : ℚ)| * |x j.succ| = |(B.det : ℚ)| := by
      rw [← abs_mul, ← hcj]
    have hA_ge_q : (1 : ℚ) ≤ |(A.det : ℚ)| := by exact_mod_cast hA_ge
    have hB_le_q : |(B.det : ℚ)| ≤ (n.factorial : ℚ) := by exact_mod_cast hB_le
    nlinarith [abs_nonneg (x j.succ)]

/-- Extreme ray bound: for `n = m + 1`, if `r ≠ 0`, `r 0 = 0`, `∀ c ∈ T, dot c r = 0`,
all `c ∈ T` ternary, and `finrank (orthSubspace T) = 1`, then there exists an integer vector
`w` with `w 0 = 0`, `w ≠ 0`, `∀ k, |w k| ≤ m!`, and `∃ λ > 0, r = λ • (w : ℚ)`. -/
private lemma extreme_ray_bound {m : ℕ} (T : Finset (Fin (m + 2) → ℤ))
    (hT : ∀ c ∈ T, ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1)
    (r : Fin (m + 2) → ℚ) (hr0 : r 0 = 0) (hrne : r ≠ 0) (hrT : ∀ c ∈ T, dot c r = 0)
    (horth : Module.finrank ℚ (orthSubspace T) = 1) :
    ∃ (w : Fin (m + 2) → ℤ) (μ : ℚ), 0 < μ ∧ w 0 = 0 ∧ w ≠ 0 ∧
      (∀ k, |w k| ≤ (m.factorial : ℤ)) ∧ r = μ • (fun k => (w k : ℚ)) := by
  have hrank_span : Module.finrank ℚ (rowSpan T) = m := by
    have hsum := finrank_rowSpan_add_orth T
    omega
  let gens : Set (Fin (m + 1) → ℚ) :=
    (fun c : Fin (m + 2) → ℤ => fun j : Fin (m + 1) => (c j.succ : ℚ)) '' (T : Set _)
  obtain ⟨s, hs_sub, hs_span_eq, hs_li⟩ := exists_linearIndependent ℚ gens
  have hs_fin : s.Finite := (Set.Finite.image _ T.finite_toSet).subset hs_sub
  haveI := hs_fin.fintype
  have hcard : Fintype.card s = m := by
    have h1 := finrank_span_eq_card hs_li
    rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, hs_span_eq] at h1
    change Module.finrank ℚ (rowSpan T) = Fintype.card s at h1
    rw [hrank_span] at h1
    exact h1.symm
  let e : Fin m ≃ s := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  have hchoose : ∀ i : Fin m, ∃ c ∈ T, (fun j : Fin (m + 1) => (c j.succ : ℚ)) = (e i).1 := by
    intro i
    rcases hs_sub (e i).2 with ⟨c, hc, hceq⟩
    exact ⟨c, hc, hceq⟩
  choose cs hcs_mem hcs_eq using hchoose
  let M : Matrix (Fin m) (Fin (m + 1)) ℤ := fun i j => cs i j.succ
  let w' : Fin (m + 1) → ℤ := fun j =>
    (-1 : ℤ) ^ (j : ℕ) * (M.submatrix id j.succAbove).det
  -- Verify M * w' = 0 via Laplace expansion of a matrix with a repeated row!
  have hMw : ∀ i : Fin m, ∑ j : Fin (m + 1), M i j * w' j = 0 := by
    intro i
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      Matrix.of (Fin.cons (M i) M)
    have hB0 : B.det = 0 :=
      Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by ext j; rfl)
    rw [Matrix.det_succ_row_zero] at hB0
    have hsum_eq :
        ∑ j : Fin (m + 1), (-1 : ℤ) ^ (j : ℕ) * B 0 j * (B.submatrix Fin.succ j.succAbove).det =
        ∑ j : Fin (m + 1), M i j * w' j := by
      apply Finset.sum_congr rfl
      intro j _
      have hsub : B.submatrix Fin.succ j.succAbove = M.submatrix id j.succAbove := by
        ext r c; rfl
      have hB0j : B 0 j = M i j := rfl
      rw [hsub, hB0j]
      dsimp only [w']
      ring
    linarith
  -- Verify w' ≠ 0: since rows of M are linearly independent over ℚ, `M.map cast` has rank m,
  -- so some `m` columns are linearly independent, giving a nonzero `m × m` minor!
  have hw'_ne : w' ≠ 0 := by
    let Mq : Matrix (Fin m) (Fin (m + 1)) ℚ := M.map (Int.cast : ℤ → ℚ)
    have hM_li : LinearIndependent ℚ Mq.row := by
      have heq : Mq.row = (fun i : Fin m => (e i).1) := by
        ext i j; change (cs i j.succ : ℚ) = (e i).1 j; rw [← hcs_eq i]
      rw [heq]
      exact hs_li.comp e e.injective
    have hcol_span : Submodule.span ℚ (Set.range Mq.col) = ⊤ := by
      have hrank : Mq.rank = m := by
        have hr : Mq.rank = Mqᵀ.rank := (Matrix.rank_transpose Mq).symm
        rw [hr, Matrix.rank_eq_finrank_span_cols]
        have hcols : Mqᵀ.col = Mq.row := rfl
        rw [hcols, finrank_span_eq_card hM_li, Fintype.card_fin]
      rw [Matrix.rank_eq_finrank_span_cols] at hrank
      exact Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
    obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent ℚ (Set.range Mq.col)
    have ht_fin : t.Finite := (Set.finite_range _).subset ht_sub
    haveI := ht_fin.fintype
    have ht_card : Fintype.card t = m := by
      have h1 := finrank_span_eq_card ht_li
      rw [Subtype.range_coe_subtype, Set.setOf_mem_eq, ht_span, hcol_span, finrank_top,
        Module.finrank_fin_fun] at h1
      exact h1.symm
    -- Pick the `m` distinct column indices in `Fin (m + 1)`
    have hch : ∀ x : t, ∃ j : Fin (m + 1), Mq.col j = x.1 := fun x => ht_sub x.2
    choose colIdx hcolIdx using hch
    have hcol_inj : Function.Injective colIdx := by
      intro x y hxy
      apply Subtype.ext
      rw [← hcolIdx x, ← hcolIdx y, hxy]
    let Scols : Finset (Fin (m + 1)) := Finset.univ.image colIdx
    have hScols_card : Scols.card = m := by
      rw [Finset.card_image_of_injective _ hcol_inj, Finset.card_univ, ht_card]
    have hnot_univ : Scols ≠ Finset.univ := by
      intro hu
      have := congrArg Finset.card hu
      rw [hScols_card, Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (m + 1), j₀ ∉ Scols := by
      by_contra h
      push_neg at h
      exact hnot_univ (Finset.eq_univ_iff_forall.mpr h)
    -- Every column index `colIdx x` lies in `Set.range j₀.succAbove`
    have hsub_rng : ∀ x : t, ∃ k : Fin m, j₀.succAbove k = colIdx x := by
      intro x
      have hne : colIdx x ≠ j₀ := fun heq => hj₀ (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ x))
      exact Fin.exists_succAbove_eq hne
    -- Hence the columns of `Mq.submatrix id j₀.succAbove` span `Fin m → ℚ`!
    let A0 : Matrix (Fin m) (Fin m) ℤ := M.submatrix id j₀.succAbove
    let A0q : Matrix (Fin m) (Fin m) ℚ := A0.map (Int.cast : ℤ → ℚ)
    have hA0_span : Submodule.span ℚ (Set.range A0qᵀ.row) = ⊤ := by
      apply le_antisymm le_top
      rw [← hcol_span, ← ht_span, Submodule.span_le]
      intro v hv
      obtain ⟨k, hk⟩ := hsub_rng ⟨v, hv⟩
      apply Submodule.subset_span
      refine ⟨k, ?_⟩
      ext i
      change Mq i (j₀.succAbove k) = v i
      rw [hk]
      exact congrFun (hcolIdx ⟨v, hv⟩) i
    have hA0_det : A0q.det ≠ 0 := by
      have hli_cols : LinearIndependent ℚ A0qᵀ.row := by
        apply linearIndependent_of_top_le_span_of_card_eq_finrank
        · rw [hA0_span]
        · rw [Fintype.card_fin, Module.finrank_fin_fun]
      have hu : IsUnit A0qᵀ := Matrix.linearIndependent_rows_iff_isUnit.mp hli_cols
      have hdet : A0qᵀ.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det A0qᵀ).mp hu |>.ne_zero
      rwa [Matrix.det_transpose] at hdet
    have hA0_int : A0.det ≠ 0 := by
      intro h0
      apply hA0_det
      have : A0q.det = (A0.det : ℚ) := (RingHom.map_det (Int.castRingHom ℚ) A0).symm
      rw [this, h0, Int.cast_zero]
    intro hw0
    have := congrFun hw0 j₀
    simp only [w', Pi.zero_apply, mul_eq_zero] at this
    rcases this with hpow | hdet
    · exact (by rcases neg_one_pow_eq_or ℤ (j₀ : ℕ) with h | h <;> simp [h] : (-1 : ℤ) ^ (j₀ : ℕ) ≠ 0) hpow
    · exact hA0_int hdet
  -- Now `w'` is orthogonal to every row in `rowSpan T`, hence `w' ∈ orthSubspace T`!
  let wq' : Fin (m + 1) → ℚ := fun j => (w' j : ℚ)
  have hwq'_orth : wq' ∈ orthSubspace T := by
    -- Every `c ∈ T` has its row in `rowSpan T = span s = span (rows of M)`!
    have hspanM : Submodule.span ℚ (Set.range (fun i : Fin m => fun j : Fin (m + 1) => (M i j : ℚ))) =
        rowSpan T := by
      change _ = Submodule.span ℚ gens
      rw [← hs_span_eq]
      congr 1
      ext v
      simp only [Set.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have : (fun j : Fin (m + 1) => (M i j : ℚ)) = (e i).1 := hcs_eq i
        rw [this]; exact (e i).2
      · intro hv
        refine ⟨e.symm ⟨v, hv⟩, ?_⟩
        simpa using hcs_eq (e.symm ⟨v, hv⟩)
    intro c hc
    have hc_mem : (fun j : Fin (m + 1) => (c j.succ : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun i : Fin m => fun j : Fin (m + 1) => (M i j : ℚ))) := by
      rw [hspanM]; exact Submodule.subset_span ⟨c, hc, rfl⟩
    refine Submodule.span_induction (p := fun v _ => ∑ j : Fin (m + 1), v j * wq' j = 0)
      ?_ ?_ ?_ ?_ hc_mem
    · rintro _ ⟨i, rfl⟩
      have h0 : (∑ j : Fin (m + 1), M i j * w' j : ℤ) = 0 := hMw i
      change ∑ j : Fin (m + 1), (M i j : ℚ) * (w' j : ℚ) = 0
      exact_mod_cast h0
    · simp
    · intro u v _ _ hu hv
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu, hv, add_zero]
    · intro a u _ hu
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ∑ j : Fin (m + 1), a * u j * wq' j
          = a * ∑ j : Fin (m + 1), u j * wq' j := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hu, mul_zero]
  -- Since `orthSubspace T` has finrank 1 and contains nonzero `tailVec r` and nonzero `wq'`,
  -- `tailVec r = c • wq'` for some nonzero `c : ℚ`!
  have hr'_orth : tailVec r ∈ orthSubspace T := by
    intro c hc
    have := hrT c hc
    rw [← extZero_tailVec hr0, dot_extZero] at this
    exact this
  have hr'_ne : tailVec r ≠ 0 := by
    intro h0
    apply hrne
    rw [← extZero_tailVec hr0, h0]
    ext k; refine Fin.cases rfl (fun _ => rfl) k
  have hwq'_ne : wq' ≠ 0 := by
    intro h0; apply hw'_ne; ext j
    have h1 : (w' j : ℚ) = 0 := congrFun h0 j
    exact_mod_cast h1
  obtain ⟨c, hc⟩ : ∃ c : ℚ, tailVec r = c • wq' := by
    let pair : Fin 2 → orthSubspace T := ![⟨tailVec r, hr'_orth⟩, ⟨wq', hwq'_orth⟩]
    have hli_not : ¬ LinearIndependent ℚ pair := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, horth] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hli_not
    obtain ⟨g, hsum, hne⟩ := hli_not
    rw [Fin.sum_univ_two] at hsum
    have hsum' : g 0 • tailVec r + g 1 • wq' = 0 := by
      have := congrArg Subtype.val hsum
      simpa [pair] using this
    have hg0 : g 0 ≠ 0 := by
      intro h0
      rw [h0, zero_smul, zero_add] at hsum'
      rcases smul_eq_zero.mp hsum' with hg1 | hw0
      · obtain ⟨i, hi⟩ := hne
        fin_cases i
        · exact hi h0
        · exact hi hg1
      · exact hwq'_ne hw0
    refine ⟨-(g 1 / g 0), ?_⟩
    ext j
    have := congrFun hsum' j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    field_simp [hg0]
    linarith
  have hc_ne : c ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc; exact hr'_ne hc
  have hw'_bound : ∀ j : Fin (m + 1), |w' j| ≤ (m.factorial : ℤ) := by
    intro j
    simp only [w', abs_mul]
    have hpow : |(-1 : ℤ) ^ (j : ℕ)| = 1 := by
      rcases neg_one_pow_eq_or ℤ (j : ℕ) with h | h <;> simp [h]
    rw [hpow, one_mul]
    apply abs_det_le_factorial
    intro i l
    exact hT (cs i) (hcs_mem i) (j.succAbove l).succ
  rcases lt_or_gt_of_ne hc_ne with hc_neg | hc_pos
  · -- Negate w' so μ = -c > 0!
    refine ⟨Fin.cons 0 (-w'), -c, by linarith, by simp, ?_, ?_, ?_⟩
    · intro h0; apply hw'_ne; ext j
      have := congrFun h0 j.succ; simpa using this
    · intro k; refine Fin.cases ?_ ?_ k
      · simp
      · intro j; simpa using hw'_bound j
    · ext k; refine Fin.cases ?_ ?_ k
      · simp [hr0]
      · intro j
        have := congrFun hc j
        simp only [tailVec, Pi.smul_apply, smul_eq_mul, wq', Fin.cons_succ, Pi.neg_apply,
          Int.cast_neg] at this ⊢
        linarith
  · refine ⟨Fin.cons 0 w', c, hc_pos, by simp, ?_, ?_, ?_⟩
    · intro h0; apply hw'_ne; ext j
      have := congrFun h0 j.succ; simpa using this
    · intro k; refine Fin.cases ?_ ?_ k
      · simp
      · intro j; simpa using hw'_bound j
    · ext k; refine Fin.cases ?_ ?_ k
      · simp [hr0]
      · intro j
        have := congrFun hc j
        simpa [tailVec, wq'] using this

/-- Carathéodory reduction for conic combinations in `{w : Fin (n+1) → ℚ | w 0 = 0}`:
any finite positive combination can be reduced to at most `n` vectors from the same list. -/
private lemma caratheodory_cone {n : ℕ} (P : (Fin (n + 1) → ℚ) → Prop) :
    ∀ (k : ℕ) (lam : Fin k → ℚ) (ws : Fin k → (Fin (n + 1) → ℚ)),
      (∀ i, 0 < lam i) → (∀ i, ws i 0 = 0) → (∀ i, P (ws i)) →
      ∃ (s : ℕ) (lam' : Fin s → ℚ) (ws' : Fin s → (Fin (n + 1) → ℚ)),
        s ≤ n ∧ (∀ i, 0 < lam' i) ∧ (∀ i, ws' i 0 = 0) ∧ (∀ i, P (ws' i)) ∧
        ∑ i, lam' i • ws' i = ∑ i, lam i • ws i := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro lam ws hlam hw0 hP
    by_cases hkn : k ≤ n
    · exact ⟨k, lam, ws, hkn, hlam, hw0, hP, rfl⟩
    · push_neg at hkn
      have hnot_li : ¬ LinearIndependent ℚ (fun i : Fin k => tailVec (ws i)) := by
        intro hli
        have hle := hli.fintype_card_le_finrank
        rw [Fintype.card_fin, Module.finrank_fin_fun] at hle
        omega
      rw [Fintype.not_linearIndependent_iff] at hnot_li
      obtain ⟨α, hα_sum, hα_ne⟩ := hnot_li
      -- Ensure `∃ i, 0 < α i` by possibly negating `α`
      obtain ⟨β, hβ_sum, hβ_pos⟩ :
          ∃ β : Fin k → ℚ, (∑ i, β i • ws i = 0) ∧ ∃ i, 0 < β i := by
        have hsum_full : ∑ i, α i • ws i = 0 := by
          ext j; refine Fin.cases ?_ ?_ j
          · simp [Finset.sum_apply, hw0]
          · intro l
            have := congrFun hα_sum l
            simpa [Finset.sum_apply, tailVec] using this
        obtain ⟨i₀, hi₀⟩ := hα_ne
        rcases lt_or_gt_of_ne hi₀ with hneg | hpos
        · refine ⟨-α, ?_, i₀, by simp [hneg]⟩
          simp [neg_smul, Finset.sum_neg_distrib, hsum_full]
        · exact ⟨α, hsum_full, i₀, hpos⟩
      let posSet : Finset (Fin k) := Finset.univ.filter (fun i => 0 < β i)
      have hpos_ne : posSet.Nonempty := by
        rcases hβ_pos with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image posSet (fun i => lam i / β i) hpos_ne
      have hi₀_pos : 0 < β i₀ := (Finset.mem_filter.mp hi₀_mem).2
      let t : ℚ := lam i₀ / β i₀
      have ht_pos : 0 < t := div_pos (hlam i₀) hi₀_pos
      let lam1 : Fin k → ℚ := fun i => lam i - t * β i
      have hlam1_nonneg : ∀ i, 0 ≤ lam1 i := by
        intro i
        by_cases hbi : 0 < β i
        · have hmin := hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbi⟩)
          dsimp only [lam1, t]
          have hmul := mul_le_mul_of_nonneg_right hmin hbi.le
          rw [div_mul_cancel₀ _ hbi.ne'] at hmul
          linarith
        · push_neg at hbi
          dsimp only [lam1]
          nlinarith [hlam i]
      have hlam1_zero : lam1 i₀ = 0 := by
        dsimp only [lam1, t]
        rw [div_mul_cancel₀ _ hi₀_pos.ne', sub_self]
      have hsum_eq : ∑ i, lam1 i • ws i = ∑ i, lam i • ws i := by
        have : ∑ i, lam1 i • ws i = (∑ i, lam i • ws i) - t • (∑ i, β i • ws i) := by
          simp only [lam1, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum, mul_smul]
        rw [this, hβ_sum, smul_zero, sub_zero]
      let keep : Finset (Fin k) := Finset.univ.filter (fun i => 0 < lam1 i)
      have hi₀_not : i₀ ∉ keep := by simp [keep, hlam1_zero]
      have hkeep_lt : keep.card < k := by
        have hss : keep ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr (fun hu => hi₀_not (hu ▸ Finset.mem_univ _))
        simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
      let e := keep.equivFin
      have hkeep_sum : ∑ j : Fin keep.card, lam1 (e.symm j).1 • ws (e.symm j).1 =
          ∑ i, lam i • ws i := by
        rw [← hsum_eq]
        calc ∑ j : Fin keep.card, lam1 (e.symm j).1 • ws (e.symm j).1
            = ∑ x : keep, lam1 x.1 • ws x.1 :=
              Equiv.sum_comp e.symm (fun x : keep => lam1 x.1 • ws x.1)
          _ = ∑ i ∈ keep, lam1 i • ws i := Finset.sum_coe_sort keep (fun i => lam1 i • ws i)
          _ = ∑ i ∈ Finset.univ, lam1 i • ws i := by
              apply Finset.sum_subset (Finset.subset_univ _)
              intro i _ hi
              have hle : lam1 i ≤ 0 := by simpa [keep] using hi
              have h0 : lam1 i = 0 := le_antisymm hle (hlam1_nonneg i)
              simp [h0]
      obtain ⟨s, lam', ws', hs_le, hlam', hw0', hP', heq'⟩ :=
        ih keep.card hkeep_lt (fun j => lam1 (e.symm j).1) (fun j => ws (e.symm j).1)
          (fun j => (Finset.mem_filter.mp (e.symm j).2).2)
          (fun j => hw0 _) (fun j => hP _)
      exact ⟨s, lam', ws', hs_le, hlam', hw0', hP', heq'.trans hkeep_sum⟩

/-! ### Part 3: Polyhedral Decomposition of `P` and `K₀` -/

private lemma finrank_orth_strict_lt {n : ℕ} (T₁ T₂ : Finset (Fin (n + 1) → ℤ))
    (hsub : T₁ ⊆ T₂) (c : Fin (n + 1) → ℤ) (hc : c ∈ T₂)
    (v : Fin n → ℚ) (hv : v ∈ orthSubspace T₁) (hne : ∑ j : Fin n, (c j.succ : ℚ) * v j ≠ 0) :
    Module.finrank ℚ (orthSubspace T₂) < Module.finrank ℚ (orthSubspace T₁) := by
  have hle : orthSubspace T₂ ≤ orthSubspace T₁ := fun u hu c' hc' => hu c' (hsub hc')
  have hlt : orthSubspace T₂ < orthSubspace T₁ :=
    lt_of_le_of_ne hle (fun heq => hne ((heq.symm ▸ hv) c hc))
  exact Submodule.finrank_lt_finrank_of_lt hlt

/-- Recession cone `K₀` decomposition into integer extreme rays with entries `≤ m!`. -/
private lemma cone_decomp {m : ℕ}
    (E S : Finset (Fin (m + 2) → ℤ))
    (hES : ∀ c ∈ E ∪ S, ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1)
    (hbasisS : ∀ k : Fin (m + 2), Pi.single k (1 : ℤ) ∈ S) :
    ∀ (d : ℕ) (r : Fin (m + 2) → ℚ),
      r 0 = 0 → (∀ c ∈ E, dot c r = 0) → (∀ c ∈ S, 0 ≤ dot c r) →
      Module.finrank ℚ (orthSubspace ((E ∪ S).filter (fun c => dot c r = 0))) ≤ d →
      ∃ (k : ℕ) (lam : Fin k → ℚ) (ws : Fin k → (Fin (m + 2) → ℤ)),
        (∀ i, 0 < lam i) ∧
        (∀ i, ws i 0 = 0 ∧ ws i ≠ 0 ∧
          (∀ c ∈ E, dot c (fun l => (ws i l : ℚ)) = 0) ∧
          (∀ c ∈ S, 0 ≤ dot c (fun l => (ws i l : ℚ))) ∧
          (∀ l, |ws i l| ≤ (m.factorial : ℤ))) ∧
        r = ∑ i, lam i • (fun l => (ws i l : ℚ)) := by
  intro d
  induction d with
  | zero =>
    intro r hr0 hrE hrS hfin
    have hbot : orthSubspace ((E ∪ S).filter (fun c => dot c r = 0)) = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hfin)
    have hr_orth : tailVec r ∈ orthSubspace ((E ∪ S).filter (fun c => dot c r = 0)) := by
      intro c hc
      have h0 := (Finset.mem_filter.mp hc).2
      rwa [← extZero_tailVec hr0, dot_extZero] at h0
    rw [hbot, Submodule.mem_bot] at hr_orth
    have hr_zero : r = 0 := by
      rw [← extZero_tailVec hr0, hr_orth]
      ext l; refine Fin.cases rfl (fun _ => rfl) l
    exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hr_zero]⟩
  | succ d ih =>
    intro r hr0 hrE hrS hfin
    by_cases hr_zero : r = 0
    · exact ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp [hr_zero]⟩
    let T := (E ∪ S).filter (fun c => dot c r = 0)
    change Module.finrank ℚ (orthSubspace T) ≤ d + 1 at hfin
    have hT_tern : ∀ c ∈ T, ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 :=
      fun c hc => hES c (Finset.mem_filter.mp hc).1
    have hr_orth : tailVec r ∈ orthSubspace T := by
      intro c hc
      have h0 := (Finset.mem_filter.mp hc).2
      rwa [← extZero_tailVec hr0, dot_extZero] at h0
    have hr'_ne : tailVec r ≠ 0 := by
      intro h0; apply hr_zero
      rw [← extZero_tailVec hr0, h0]
      ext l; refine Fin.cases rfl (fun _ => rfl) l
    by_cases hfin1 : Module.finrank ℚ (orthSubspace T) ≤ 1
    · have hfin_pos : 0 < Module.finrank ℚ (orthSubspace T) := by
        by_contra h0
        push_neg at h0
        have hbot := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp h0)
        rw [hbot, Submodule.mem_bot] at hr_orth
        exact hr'_ne hr_orth
      have hfin_eq1 : Module.finrank ℚ (orthSubspace T) = 1 := by omega
      obtain ⟨w, μ, hμ, hw0, hwne, hwb, hreq⟩ :=
        extreme_ray_bound T hT_tern r hr0 hr_zero (fun c hc => (Finset.mem_filter.mp hc).2) hfin_eq1
      have hw_scale : (fun l => (w l : ℚ)) = μ⁻¹ • r := by
        rw [hreq, inv_smul_smul₀ hμ.ne']
      refine ⟨1, ![μ], ![w], fun i => by fin_cases i; exact hμ, fun i => ?_, ?_⟩
      · fin_cases i
        refine ⟨hw0, hwne, ?_, ?_, hwb⟩
        · intro c hc; change dot c (fun l => (w l : ℚ)) = 0; rw [hw_scale, dot_smul, hrE c hc, mul_zero]
        · intro c hc; change 0 ≤ dot c (fun l => (w l : ℚ)); rw [hw_scale, dot_smul]
          exact mul_nonneg (inv_nonneg.mpr hμ.le) (hrS c hc)
      · simp [hreq]
    · push_neg at hfin1
      -- `finrank (orthSubspace T) ≥ 2`, so pick `u' ∈ orthSubspace T` not in `ℚ • tailVec r`!
      let lineSub : Submodule ℚ (Fin (m + 1) → ℚ) := Submodule.span ℚ {tailVec r}
      have hline_lt : lineSub < orthSubspace T := by
        refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hr_orth)) ?_
        intro heq
        have h1 : Module.finrank ℚ lineSub ≤ 1 := finrank_span_singleton hr'_ne |>.le
        rw [heq] at h1
        omega
      obtain ⟨u', hu'_mem, hu'_not⟩ : ∃ u' ∈ orthSubspace T, u' ∉ lineSub := by
        by_contra h
        push_neg at h
        exact hline_lt.ne (le_antisymm hline_lt.le h)
      let u : Fin (m + 2) → ℚ := extZero u'
      have hu0 : u 0 = 0 := rfl
      have huT : ∀ c ∈ T, dot c u = 0 := fun c hc => by rw [dot_extZero]; exact hu'_mem c hc
      have huE : ∀ c ∈ E, dot c u = 0 := fun c hc =>
        huT c (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, hrE c hc⟩)
      have hcombine : ∀ (α β : ℚ) (r₁ r₂ : Fin (m + 2) → ℚ),
          0 < α → 0 < β → r = α • r₁ + β • r₂ →
          r₁ 0 = 0 → (∀ c ∈ E, dot c r₁ = 0) → (∀ c ∈ S, 0 ≤ dot c r₁) →
          Module.finrank ℚ (orthSubspace ((E ∪ S).filter (fun c => dot c r₁ = 0))) ≤ d →
          r₂ 0 = 0 → (∀ c ∈ E, dot c r₂ = 0) → (∀ c ∈ S, 0 ≤ dot c r₂) →
          Module.finrank ℚ (orthSubspace ((E ∪ S).filter (fun c => dot c r₂ = 0))) ≤ d →
          ∃ (k : ℕ) (lam : Fin k → ℚ) (ws : Fin k → (Fin (m + 2) → ℤ)),
            (∀ i, 0 < lam i) ∧
            (∀ i, ws i 0 = 0 ∧ ws i ≠ 0 ∧
              (∀ c ∈ E, dot c (fun l => (ws i l : ℚ)) = 0) ∧
              (∀ c ∈ S, 0 ≤ dot c (fun l => (ws i l : ℚ))) ∧
              (∀ l, |ws i l| ≤ (m.factorial : ℤ))) ∧
            r = ∑ i, lam i • (fun l => (ws i l : ℚ)) := by
        intro α β r₁ r₂ hα hβ hcomb hr10 hr1E hr1S hd1 hr20 hr2E hr2S hd2
        obtain ⟨k₁, l₁, w₁, hl1, hw1, heq1⟩ := ih r₁ hr10 hr1E hr1S hd1
        obtain ⟨k₂, l₂, w₂, hl2, hw2, heq2⟩ := ih r₂ hr20 hr2E hr2S hd2
        refine ⟨k₁ + k₂, Fin.append (fun i => α * l₁ i) (fun j => β * l₂ j),
          Fin.append w₁ w₂, ?_, ?_, ?_⟩
        · intro i; refine Fin.addCases ?_ ?_ i
          · intro j; simpa [Fin.append_left] using mul_pos hα (hl1 j)
          · intro j; simpa [Fin.append_right] using mul_pos hβ (hl2 j)
        · intro i; refine Fin.addCases ?_ ?_ i
          · intro j; simpa [Fin.append_left] using hw1 j
          · intro j; simpa [Fin.append_right] using hw2 j
        · rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right, mul_smul, ← Finset.smul_sum, ← heq1, ← heq2]
          exact hcomb
      -- Check signs of `dot c u` for `c ∈ S`
      have hr_pos_exists : ∃ c ∈ S, 0 < dot c r := by
        obtain ⟨l, hl⟩ : ∃ l : Fin (m + 2), r l ≠ 0 := Function.ne_iff.mp hr_zero
        have hge : 0 ≤ r l := by
          have := hrS (Pi.single l 1) (hbasisS l)
          simpa [dot, Pi.single_apply] using this
        refine ⟨Pi.single l 1, hbasisS l, ?_⟩
        have hpos : 0 < r l := lt_of_le_of_ne hge hl.symm
        simpa [dot, Pi.single_apply] using hpos
      by_cases hboth : (∃ c ∈ S, 0 < dot c u) ∧ (∃ c ∈ S, dot c u < 0)
      · rcases hboth with ⟨hpos, hneg⟩
        let Spos := S.filter (fun c => 0 < dot c u)
        let Sneg := S.filter (fun c => dot c u < 0)
        have hSpos_ne : Spos.Nonempty := by
          rcases hpos with ⟨c, hc, hcu⟩; exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcu⟩⟩
        have hSneg_ne : Sneg.Nonempty := by
          rcases hneg with ⟨c, hc, hcu⟩; exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcu⟩⟩
        obtain ⟨c₁, hc1_mem, hc1_min⟩ := Finset.exists_min_image Spos (fun c => dot c r / dot c u) hSpos_ne
        obtain ⟨c₂, hc2_mem, hc2_min⟩ := Finset.exists_min_image Sneg (fun c => dot c r / (-dot c u)) hSneg_ne
        have hc1S : c₁ ∈ S := (Finset.mem_filter.mp hc1_mem).1
        have hc1u : 0 < dot c₁ u := (Finset.mem_filter.mp hc1_mem).2
        have hc2S : c₂ ∈ S := (Finset.mem_filter.mp hc2_mem).1
        have hc2u : dot c₂ u < 0 := (Finset.mem_filter.mp hc2_mem).2
        have hc1r_pos : 0 < dot c₁ r := by
          refine lt_of_le_of_ne (hrS c₁ hc1S) ?_
          intro h0
          have := huT c₁ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc1S, h0.symm⟩)
          linarith
        have hc2r_pos : 0 < dot c₂ r := by
          refine lt_of_le_of_ne (hrS c₂ hc2S) ?_
          intro h0
          have := huT c₂ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc2S, h0.symm⟩)
          linarith
        let t₁ : ℚ := dot c₁ r / dot c₁ u
        let t₂ : ℚ := dot c₂ r / (-dot c₂ u)
        have ht1_pos : 0 < t₁ := div_pos hc1r_pos hc1u
        have ht2_pos : 0 < t₂ := div_pos hc2r_pos (by linarith)
        let r₁ := r - t₁ • u
        let r₂ := r + t₂ • u
        have hr1S : ∀ c ∈ S, 0 ≤ dot c r₁ := by
          intro c hc
          rw [dot_sub, dot_smul]
          by_cases hcu : 0 < dot c u
          · have hmin := hc1_min c (Finset.mem_filter.mpr ⟨hc, hcu⟩)
            have hmul := mul_le_mul_of_nonneg_right hmin hcu.le
            rw [div_mul_cancel₀ _ hcu.ne'] at hmul
            linarith
          · push_neg at hcu
            nlinarith [hrS c hc]
        have hr2S : ∀ c ∈ S, 0 ≤ dot c r₂ := by
          intro c hc
          rw [dot_add, dot_smul]
          by_cases hcu : dot c u < 0
          · have hmin := hc2_min c (Finset.mem_filter.mpr ⟨hc, hcu⟩)
            have hpos' : 0 < -dot c u := by linarith
            have hmul := mul_le_mul_of_nonneg_right hmin hpos'.le
            rw [div_mul_cancel₀ _ hpos'.ne'] at hmul
            dsimp [t₂]; nlinarith
          · push_neg at hcu
            nlinarith [hrS c hc]
        have hT1_sub : T ⊆ (E ∪ S).filter (fun c => dot c r₁ = 0) := by
          intro c hc
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ?_⟩
          rw [dot_sub, dot_smul, (Finset.mem_filter.mp hc).2, huT c hc, mul_zero, sub_zero]
        have hT2_sub : T ⊆ (E ∪ S).filter (fun c => dot c r₂ = 0) := by
          intro c hc
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ?_⟩
          rw [dot_add, dot_smul, (Finset.mem_filter.mp hc).2, huT c hc, mul_zero, add_zero]
        have hc1_in_T1 : c₁ ∈ (E ∪ S).filter (fun c => dot c r₁ = 0) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc1S, ?_⟩
          rw [dot_sub, dot_smul]; dsimp [t₁]; rw [div_mul_cancel₀ _ hc1u.ne', sub_self]
        have hc2_in_T2 : c₂ ∈ (E ∪ S).filter (fun c => dot c r₂ = 0) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc2S, ?_⟩
          rw [dot_add, dot_smul]
          have hne' : dot c₂ u ≠ 0 := hc2u.ne
          dsimp [t₂]; field_simp [hne']; ring
        have hlt1 : Module.finrank ℚ (orthSubspace ((E ∪ S).filter (fun c => dot c r₁ = 0))) <
            Module.finrank ℚ (orthSubspace T) :=
          finrank_orth_strict_lt T _ hT1_sub c₁ hc1_in_T1 u' hu'_mem (by rw [← dot_extZero]; exact hc1u.ne')
        have hlt2 : Module.finrank ℚ (orthSubspace ((E ∪ S).filter (fun c => dot c r₂ = 0))) <
            Module.finrank ℚ (orthSubspace T) :=
          finrank_orth_strict_lt T _ hT2_sub c₂ hc2_in_T2 u' hu'_mem (by rw [← dot_extZero]; exact hc2u.ne)
        have hcomb : r = (t₂ / (t₁ + t₂)) • r₁ + (t₁ / (t₁ + t₂)) • r₂ := by
          ext l
          simp only [r₁, r₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hsum_ne : t₁ + t₂ ≠ 0 := by linarith
          field_simp [hsum_ne]; ring
        exact hcombine (t₂ / (t₁ + t₂)) (t₁ / (t₁ + t₂)) r₁ r₂
          (div_pos ht2_pos (by linarith)) (div_pos ht1_pos (by linarith)) hcomb
          (by simp [r₁, hr0, hu0])
          (fun c hc => by rw [dot_sub, dot_smul, hrE c hc, huE c hc, mul_zero, sub_zero])
          hr1S (by omega)
          (by simp [r₂, hr0, hu0])
          (fun c hc => by rw [dot_add, dot_smul, hrE c hc, huE c hc, mul_zero, add_zero])
          hr2S (by omega)
      · -- Either `u ∈ K₀` or `-u ∈ K₀`! Replace `u` by `v ∈ K₀` not in `lineSub`!
        obtain ⟨v', hv'_mem, hv'_not, hvS⟩ :
            ∃ v' ∈ orthSubspace T, v' ∉ lineSub ∧ ∀ c ∈ S, 0 ≤ dot c (extZero v') := by
          by_cases hneg : ∃ c ∈ S, dot c u < 0
          · have hnpos : ¬ ∃ c ∈ S, 0 < dot c u := fun hp => hboth ⟨hp, hneg⟩
            push_neg at hnpos
            refine ⟨-u', (orthSubspace T).neg_mem hu'_mem,
              fun hmem => hu'_not (by simpa using lineSub.neg_mem hmem), fun c hc => ?_⟩
            have : extZero (-u') = -u := by
              ext l; refine Fin.cases (by simp [extZero, u]) (fun j => by simp [extZero, u]) l
            rw [this, dot_neg]; linarith [hnpos c hc]
          · push_neg at hneg
            exact ⟨u', hu'_mem, hu'_not, hneg⟩
        let v := extZero v'
        have hv0 : v 0 = 0 := rfl
        have hvT : ∀ c ∈ T, dot c v = 0 := fun c hc => by rw [dot_extZero]; exact hv'_mem c hc
        have hvE : ∀ c ∈ E, dot c v = 0 := fun c hc =>
          hvT c (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, hrE c hc⟩)
        -- Subtract `s • r` from `v` to hit a new boundary!
        let SposR := S.filter (fun c => 0 < dot c r)
        have hSposR_ne : SposR.Nonempty := by
          rcases hr_pos_exists with ⟨c, hc, hcr⟩; exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcr⟩⟩
        obtain ⟨c₁, hc1_mem, hc1_min⟩ := Finset.exists_min_image SposR (fun c => dot c v / dot c r) hSposR_ne
        have hc1S : c₁ ∈ S := (Finset.mem_filter.mp hc1_mem).1
        have hc1r : 0 < dot c₁ r := (Finset.mem_filter.mp hc1_mem).2
        let s : ℚ := dot c₁ v / dot c₁ r
        let v₁ := v - s • r
        have hv1_0 : v₁ 0 = 0 := by simp [v₁, hv0, hr0]
        have hv1E : ∀ c ∈ E, dot c v₁ = 0 := fun c hc => by
          rw [dot_sub, dot_smul, hvE c hc, hrE c hc, mul_zero, sub_zero]
        have hv1S : ∀ c ∈ S, 0 ≤ dot c v₁ := by
          intro c hc
          rw [dot_sub, dot_smul]
          by_cases hcr : 0 < dot c r
          · have hmin := hc1_min c (Finset.mem_filter.mpr ⟨hc, hcr⟩)
            have hmul := mul_le_mul_of_nonneg_right hmin hcr.le
            rw [div_mul_cancel₀ _ hcr.ne'] at hmul
            linarith
          · have h0 : dot c r = 0 := le_antisymm (not_lt.mp hcr) (hrS c hc)
            rw [h0, mul_zero, sub_zero]
            exact hvS c hc
        have hv1_ne : v₁ ≠ 0 := by
          intro h0
          apply hv'_not
          have hv_eq : v' = s • tailVec r := by
            ext j
            have := congrFun h0 j.succ
            simp only [v₁, v, extZero, tailVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Pi.zero_apply, Fin.cons_succ] at this ⊢
            linarith
          rw [hv_eq]
          exact Submodule.smul_mem _ s (Submodule.subset_span rfl)
        have hTv1_sub : T ⊆ (E ∪ S).filter (fun c => dot c v₁ = 0) := by
          intro c hc
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ?_⟩
          rw [dot_sub, dot_smul, hvT c hc, (Finset.mem_filter.mp hc).2, mul_zero, sub_zero]
        have hc1_in_Tv1 : c₁ ∈ (E ∪ S).filter (fun c => dot c v₁ = 0) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc1S, ?_⟩
          rw [dot_sub, dot_smul]; dsimp [s]; rw [div_mul_cancel₀ _ hc1r.ne', sub_self]
        have hlt_v1 : Module.finrank ℚ (orthSubspace ((E ∪ S).filter (fun c => dot c v₁ = 0))) <
            Module.finrank ℚ (orthSubspace T) :=
          finrank_orth_strict_lt T _ hTv1_sub c₁ hc1_in_Tv1 (tailVec r) hr_orth
            (by rw [← dot_extZero, extZero_tailVec hr0]; exact hc1r.ne')
        -- Now move `r` in direction `-v₁` to hit another boundary!
        have hv1_pos_exists : ∃ c ∈ S, 0 < dot c v₁ := by
          obtain ⟨l, hl⟩ := Function.ne_iff.mp hv1_ne
          have hge : 0 ≤ v₁ l := by
            have := hv1S (Pi.single l 1) (hbasisS l)
            simpa [dot, Pi.single_apply] using this
          refine ⟨Pi.single l 1, hbasisS l, ?_⟩
          have hpos : 0 < v₁ l := lt_of_le_of_ne hge hl.symm
          simpa [dot, Pi.single_apply] using hpos
        let SposV := S.filter (fun c => 0 < dot c v₁)
        have hSposV_ne : SposV.Nonempty := by
          rcases hv1_pos_exists with ⟨c, hc, hcv⟩; exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcv⟩⟩
        obtain ⟨c₂, hc2_mem, hc2_min⟩ := Finset.exists_min_image SposV (fun c => dot c r / dot c v₁) hSposV_ne
        have hc2S : c₂ ∈ S := (Finset.mem_filter.mp hc2_mem).1
        have hc2v1 : 0 < dot c₂ v₁ := (Finset.mem_filter.mp hc2_mem).2
        have hc2r : 0 < dot c₂ r := by
          refine lt_of_le_of_ne (hrS c₂ hc2S) ?_
          intro h0
          have hc2T : c₂ ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc2S, h0.symm⟩
          have hv1_zero := (Finset.mem_filter.mp (hTv1_sub hc2T)).2
          linarith
        let t : ℚ := dot c₂ r / dot c₂ v₁
        have ht_pos : 0 < t := div_pos hc2r hc2v1
        let r₁ := r - t • v₁
        have hr1_0 : r₁ 0 = 0 := by simp [r₁, hr0, hv1_0]
        have hr1E : ∀ c ∈ E, dot c r₁ = 0 := fun c hc => by
          rw [dot_sub, dot_smul, hrE c hc, hv1E c hc, mul_zero, sub_zero]
        have hr1S : ∀ c ∈ S, 0 ≤ dot c r₁ := by
          intro c hc
          rw [dot_sub, dot_smul]
          by_cases hcv : 0 < dot c v₁
          · have hmin := hc2_min c (Finset.mem_filter.mpr ⟨hc, hcv⟩)
            have hmul := mul_le_mul_of_nonneg_right hmin hcv.le
            rw [div_mul_cancel₀ _ hcv.ne'] at hmul
            linarith
          · have h0 : dot c v₁ = 0 := le_antisymm (not_lt.mp hcv) (hv1S c hc)
            rw [h0, mul_zero, sub_zero]
            exact hrS c hc
        have hTr1_sub : T ⊆ (E ∪ S).filter (fun c => dot c r₁ = 0) := by
          intro c hc
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ?_⟩
          have hv1_0c := (Finset.mem_filter.mp (hTv1_sub hc)).2
          rw [dot_sub, dot_smul, (Finset.mem_filter.mp hc).2, hv1_0c, mul_zero, sub_zero]
        have hc2_in_Tr1 : c₂ ∈ (E ∪ S).filter (fun c => dot c r₁ = 0) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc2S, ?_⟩
          rw [dot_sub, dot_smul]; dsimp [t]; rw [div_mul_cancel₀ _ hc2v1.ne', sub_self]
        have hv1'_orth : tailVec v₁ ∈ orthSubspace T := by
          intro c hc
          have h0 := (Finset.mem_filter.mp (hTv1_sub hc)).2
          rwa [← extZero_tailVec hv1_0, dot_extZero] at h0
        have hlt_r1 : Module.finrank ℚ (orthSubspace ((E ∪ S).filter (fun c => dot c r₁ = 0))) <
            Module.finrank ℚ (orthSubspace T) :=
          finrank_orth_strict_lt T _ hTr1_sub c₂ hc2_in_Tr1 (tailVec v₁) hv1'_orth
            (by rw [← dot_extZero, extZero_tailVec hv1_0]; exact hc2v1.ne')
        have hcomb : r = (1 : ℚ) • r₁ + t • v₁ := by
          ext l; simp [r₁]
        exact hcombine 1 t r₁ v₁ zero_lt_one ht_pos hcomb
          hr1_0 hr1E hr1S (by omega)
          hv1_0 hv1E hv1S (by omega)

/-- Polyhedron `P` decomposition into a bounded point `p ∈ P` (`p k ≤ n!`) plus a ray `r ∈ K₀`. -/
private lemma poly_decomp {n : ℕ}
    (E S : Finset (Fin (n + 1) → ℤ))
    (hES : ∀ c ∈ E ∪ S, ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1)
    (hbasisS : ∀ k : Fin (n + 1), Pi.single k (1 : ℤ) ∈ S) :
    ∀ (d : ℕ) (x : Fin (n + 1) → ℚ),
      x 0 = 1 → (∀ c ∈ E, dot c x = 0) → (∀ c ∈ S, 0 ≤ dot c x) →
      Module.finrank ℚ (orthSubspace ((E ∪ S).filter (fun c => dot c x = 0))) ≤ d →
      ∃ (p r : Fin (n + 1) → ℚ),
        p 0 = 1 ∧ (∀ c ∈ E, dot c p = 0) ∧ (∀ c ∈ S, 0 ≤ dot c p) ∧
        (∀ k, p k ≤ (n.factorial : ℚ)) ∧
        r 0 = 0 ∧ (∀ c ∈ E, dot c r = 0) ∧ (∀ c ∈ S, 0 ≤ dot c r) ∧
        x = p + r := by
  intro d
  induction d with
  | zero =>
    intro x hx0 hxE hxS hfin
    let T := (E ∪ S).filter (fun c => dot c x = 0)
    have hvb := vertex_bound T (fun c hc => hES c (Finset.mem_filter.mp hc).1) x hx0
      (fun c hc => (Finset.mem_filter.mp hc).2) (Nat.le_zero.mp hfin)
    exact ⟨x, 0, hx0, hxE, hxS, fun k => le_trans (le_abs_self _) (hvb k),
      rfl, fun c _ => dot_zero c, fun c _ => by rw [dot_zero], by simp⟩
  | succ d ih =>
    intro x hx0 hxE hxS hfin
    let T := (E ∪ S).filter (fun c => dot c x = 0)
    change Module.finrank ℚ (orthSubspace T) ≤ d + 1 at hfin
    by_cases hfin0 : Module.finrank ℚ (orthSubspace T) = 0
    · have hvb := vertex_bound T (fun c hc => hES c (Finset.mem_filter.mp hc).1) x hx0
        (fun c hc => (Finset.mem_filter.mp hc).2) hfin0
      exact ⟨x, 0, hx0, hxE, hxS, fun k => le_trans (le_abs_self _) (hvb k),
        rfl, fun c _ => dot_zero c, fun c _ => by rw [dot_zero], by simp⟩
    · have hne_bot : orthSubspace T ≠ ⊥ := fun hb => hfin0 (by rw [hb, finrank_bot])
      obtain ⟨u', hu'_mem, hu'_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
      let u := extZero u'
      have hu0 : u 0 = 0 := rfl
      have huT : ∀ c ∈ T, dot c u = 0 := fun c hc => by rw [dot_extZero]; exact hu'_mem c hc
      have huE : ∀ c ∈ E, dot c u = 0 := fun c hc =>
        huT c (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, hxE c hc⟩)
      by_cases hboth : (∃ c ∈ S, 0 < dot c u) ∧ (∃ c ∈ S, dot c u < 0)
      · rcases hboth with ⟨hpos, hneg⟩
        let Spos := S.filter (fun c => 0 < dot c u)
        let Sneg := S.filter (fun c => dot c u < 0)
        have hSpos_ne : Spos.Nonempty := by
          rcases hpos with ⟨c, hc, hcu⟩; exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcu⟩⟩
        have hSneg_ne : Sneg.Nonempty := by
          rcases hneg with ⟨c, hc, hcu⟩; exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcu⟩⟩
        obtain ⟨c₁, hc1_mem, hc1_min⟩ := Finset.exists_min_image Spos (fun c => dot c x / dot c u) hSpos_ne
        obtain ⟨c₂, hc2_mem, hc2_min⟩ := Finset.exists_min_image Sneg (fun c => dot c x / (-dot c u)) hSneg_ne
        have hc1S : c₁ ∈ S := (Finset.mem_filter.mp hc1_mem).1
        have hc1u : 0 < dot c₁ u := (Finset.mem_filter.mp hc1_mem).2
        have hc2S : c₂ ∈ S := (Finset.mem_filter.mp hc2_mem).1
        have hc2u : dot c₂ u < 0 := (Finset.mem_filter.mp hc2_mem).2
        have hc1x : 0 < dot c₁ x := by
          refine lt_of_le_of_ne (hxS c₁ hc1S) ?_
          intro h0
          have := huT c₁ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc1S, h0.symm⟩)
          linarith
        have hc2x : 0 < dot c₂ x := by
          refine lt_of_le_of_ne (hxS c₂ hc2S) ?_
          intro h0
          have := huT c₂ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc2S, h0.symm⟩)
          linarith
        let t₁ : ℚ := dot c₁ x / dot c₁ u
        let t₂ : ℚ := dot c₂ x / (-dot c₂ u)
        have ht1 : 0 < t₁ := div_pos hc1x hc1u
        have ht2 : 0 < t₂ := div_pos hc2x (by linarith)
        let x₁ := x - t₁ • u
        let x₂ := x + t₂ • u
        have hx1S : ∀ c ∈ S, 0 ≤ dot c x₁ := by
          intro c hc
          rw [dot_sub, dot_smul]
          by_cases hcu : 0 < dot c u
          · have hmin := hc1_min c (Finset.mem_filter.mpr ⟨hc, hcu⟩)
            have hmul := mul_le_mul_of_nonneg_right hmin hcu.le
            rw [div_mul_cancel₀ _ hcu.ne'] at hmul; linarith
          · push_neg at hcu; nlinarith [hxS c hc]
        have hx2S : ∀ c ∈ S, 0 ≤ dot c x₂ := by
          intro c hc
          rw [dot_add, dot_smul]
          by_cases hcu : dot c u < 0
          · have hmin := hc2_min c (Finset.mem_filter.mpr ⟨hc, hcu⟩)
            have hp : 0 < -dot c u := by linarith
            have hmul := mul_le_mul_of_nonneg_right hmin hp.le
            rw [div_mul_cancel₀ _ hp.ne'] at hmul
            dsimp [t₂]; nlinarith
          · push_neg at hcu; nlinarith [hxS c hc]
        have hT1_sub : T ⊆ (E ∪ S).filter (fun c => dot c x₁ = 0) := by
          intro c hc
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ?_⟩
          rw [dot_sub, dot_smul, (Finset.mem_filter.mp hc).2, huT c hc, mul_zero, sub_zero]
        have hT2_sub : T ⊆ (E ∪ S).filter (fun c => dot c x₂ = 0) := by
          intro c hc
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ?_⟩
          rw [dot_add, dot_smul, (Finset.mem_filter.mp hc).2, huT c hc, mul_zero, add_zero]
        have hc1_T1 : c₁ ∈ (E ∪ S).filter (fun c => dot c x₁ = 0) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc1S, ?_⟩
          rw [dot_sub, dot_smul]; dsimp [t₁]; rw [div_mul_cancel₀ _ hc1u.ne', sub_self]
        have hc2_T2 : c₂ ∈ (E ∪ S).filter (fun c => dot c x₂ = 0) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc2S, ?_⟩
          rw [dot_add, dot_smul]
          have hne' : dot c₂ u ≠ 0 := hc2u.ne
          dsimp [t₂]; field_simp [hne']; ring
        have hlt1 := finrank_orth_strict_lt T _ hT1_sub c₁ hc1_T1 u' hu'_mem (by rw [← dot_extZero]; exact hc1u.ne')
        have hlt2 := finrank_orth_strict_lt T _ hT2_sub c₂ hc2_T2 u' hu'_mem (by rw [← dot_extZero]; exact hc2u.ne)
        obtain ⟨p₁, r₁, hp10, hp1E, hp1S, hp1b, hr10, hr1E, hr1S, heq1⟩ :=
          ih x₁ (by simp [x₁, hx0, hu0])
            (fun c hc => by rw [dot_sub, dot_smul, hxE c hc, huE c hc, mul_zero, sub_zero])
            hx1S (by omega)
        obtain ⟨p₂, r₂, hp20, hp2E, hp2S, hp2b, hr20, hr2E, hr2S, heq2⟩ :=
          ih x₂ (by simp [x₂, hx0, hu0])
            (fun c hc => by rw [dot_add, dot_smul, hxE c hc, huE c hc, mul_zero, add_zero])
            hx2S (by omega)
        let α : ℚ := t₂ / (t₁ + t₂)
        let β : ℚ := t₁ / (t₁ + t₂)
        have hαβ : α + β = 1 := by
          dsimp [α, β]; have : t₁ + t₂ ≠ 0 := by linarith
          field_simp [this]; ring
        have hα0 : 0 ≤ α := (div_pos ht2 (by linarith)).le
        have hβ0 : 0 ≤ β := (div_pos ht1 (by linarith)).le
        refine ⟨α • p₁ + β • p₂, α • r₁ + β • r₂, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [hp10, hp20, hαβ]
        · intro c hc; rw [dot_add, dot_smul, dot_smul, hp1E c hc, hp2E c hc]; ring
        · intro c hc; rw [dot_add, dot_smul, dot_smul]
          exact add_nonneg (mul_nonneg hα0 (hp1S c hc)) (mul_nonneg hβ0 (hp2S c hc))
        · intro k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          nlinarith [hp1b k, hp2b k]
        · simp [hr10, hr20]
        · intro c hc; rw [dot_add, dot_smul, dot_smul, hr1E c hc, hr2E c hc]; ring
        · intro c hc; rw [dot_add, dot_smul, dot_smul]
          exact add_nonneg (mul_nonneg hα0 (hr1S c hc)) (mul_nonneg hβ0 (hr2S c hc))
        · have hcomb : x = α • x₁ + β • x₂ := by
            ext l; simp only [x₁, x₂, α, β, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
            have : t₁ + t₂ ≠ 0 := by linarith
            field_simp [this]; ring
          rw [hcomb, heq1, heq2]
          ext l; simp; ring
      · -- Either `u ∈ K₀` or `-u ∈ K₀`!
        obtain ⟨v', hv'_mem, hv'_ne, hvS⟩ :
            ∃ v' ∈ orthSubspace T, v' ≠ 0 ∧ ∀ c ∈ S, 0 ≤ dot c (extZero v') := by
          by_cases hneg : ∃ c ∈ S, dot c u < 0
          · have hnpos : ¬ ∃ c ∈ S, 0 < dot c u := fun hp => hboth ⟨hp, hneg⟩
            push_neg at hnpos
            refine ⟨-u', (orthSubspace T).neg_mem hu'_mem, neg_ne_zero.mpr hu'_ne, fun c hc => ?_⟩
            have : extZero (-u') = -u := by
              ext l; refine Fin.cases (by simp [extZero, u]) (fun j => by simp [extZero, u]) l
            rw [this, dot_neg]; linarith [hnpos c hc]
          · push_neg at hneg
            exact ⟨u', hu'_mem, hu'_ne, hneg⟩
        let v := extZero v'
        have hv0 : v 0 = 0 := rfl
        have hvT : ∀ c ∈ T, dot c v = 0 := fun c hc => by rw [dot_extZero]; exact hv'_mem c hc
        have hvE : ∀ c ∈ E, dot c v = 0 := fun c hc =>
          hvT c (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hc, hxE c hc⟩)
        have hv_pos_exists : ∃ c ∈ S, 0 < dot c v := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hv'_ne
          have hge : 0 ≤ v j.succ := by
            have := hvS (Pi.single j.succ 1) (hbasisS j.succ)
            simpa [dot, Pi.single_apply] using this
          refine ⟨Pi.single j.succ 1, hbasisS j.succ, ?_⟩
          have hpos : 0 < v j.succ := lt_of_le_of_ne hge (by simpa [v, extZero] using hj.symm)
          simpa [dot, Pi.single_apply] using hpos
        let Spos := S.filter (fun c => 0 < dot c v)
        have hSpos_ne : Spos.Nonempty := by
          rcases hv_pos_exists with ⟨c, hc, hcv⟩; exact ⟨c, Finset.mem_filter.mpr ⟨hc, hcv⟩⟩
        obtain ⟨c₁, hc1_mem, hc1_min⟩ := Finset.exists_min_image Spos (fun c => dot c x / dot c v) hSpos_ne
        have hc1S : c₁ ∈ S := (Finset.mem_filter.mp hc1_mem).1
        have hc1v : 0 < dot c₁ v := (Finset.mem_filter.mp hc1_mem).2
        have hc1x : 0 < dot c₁ x := by
          refine lt_of_le_of_ne (hxS c₁ hc1S) ?_
          intro h0
          have := hvT c₁ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc1S, h0.symm⟩)
          linarith
        let t : ℚ := dot c₁ x / dot c₁ v
        have ht : 0 < t := div_pos hc1x hc1v
        let x₁ := x - t • v
        have hx1S : ∀ c ∈ S, 0 ≤ dot c x₁ := by
          intro c hc
          rw [dot_sub, dot_smul]
          by_cases hcv : 0 < dot c v
          · have hmin := hc1_min c (Finset.mem_filter.mpr ⟨hc, hcv⟩)
            have hmul := mul_le_mul_of_nonneg_right hmin hcv.le
            rw [div_mul_cancel₀ _ hcv.ne'] at hmul; linarith
          · have h0 : dot c v = 0 := le_antisymm (not_lt.mp hcv) (hvS c hc)
            rw [h0, mul_zero, sub_zero]; exact hxS c hc
        have hT1_sub : T ⊆ (E ∪ S).filter (fun c => dot c x₁ = 0) := by
          intro c hc
          refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, ?_⟩
          rw [dot_sub, dot_smul, (Finset.mem_filter.mp hc).2, hvT c hc, mul_zero, sub_zero]
        have hc1_T1 : c₁ ∈ (E ∪ S).filter (fun c => dot c x₁ = 0) := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc1S, ?_⟩
          rw [dot_sub, dot_smul]; dsimp [t]; rw [div_mul_cancel₀ _ hc1v.ne', sub_self]
        have hlt1 := finrank_orth_strict_lt T _ hT1_sub c₁ hc1_T1 v' hv'_mem (by rw [← dot_extZero]; exact hc1v.ne')
        obtain ⟨p₁, r₁, hp10, hp1E, hp1S, hp1b, hr10, hr1E, hr1S, heq1⟩ :=
          ih x₁ (by simp [x₁, hx0, hv0])
            (fun c hc => by rw [dot_sub, dot_smul, hxE c hc, hvE c hc, mul_zero, sub_zero])
            hx1S (by omega)
        refine ⟨p₁, r₁ + t • v, hp10, hp1E, hp1S, hp1b,
          by simp [hr10, hv0],
          fun c hc => by rw [dot_add, dot_smul, hr1E c hc, hvE c hc, mul_zero, add_zero],
          fun c hc => by rw [dot_add, dot_smul]; exact add_nonneg (hr1S c hc) (mul_nonneg ht.le (hvS c hc)),
          ?_⟩
        have hx_eq : x = x₁ + t • v := by ext l; simp [x₁]
        rw [hx_eq, heq1, add_assoc]

/-! ### Part 4: Minimality Bound & Main Theorem -/

private lemma exists_small_weights {m : ℕ} (d : Fin (m + 2) → ℤ)
    (hd0 : d 0 = 1) (hdpos : ∀ k, 1 ≤ d k) :
    ∃ e : Fin (m + 2) → ℤ,
      e 0 = 1 ∧ (∀ k, 1 ≤ e k) ∧
      (∀ k, e k ≤ 2 * ((m + 1).factorial : ℤ)) ∧
      (∀ c : Fin (m + 2) → ℤ, (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) →
        (dot c (fun k => (d k : ℚ)) = 0 ↔ dot c (fun k => (e k : ℚ)) = 0)) := by
  let Ternary : Finset (Fin (m + 2) → ℤ) :=
    Fintype.piFinset (fun _ => ({-1, 0, 1} : Finset ℤ))
  have hmem_tern : ∀ c, c ∈ Ternary ↔ ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 := by
    intro c; simp [Ternary]
  let dq : Fin (m + 2) → ℚ := fun k => (d k : ℚ)
  let E := Ternary.filter (fun c => dot c dq = 0)
  let S := Ternary.filter (fun c => 0 < dot c dq)
  have hES : ∀ c ∈ E ∪ S, ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 := by
    intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · exact (hmem_tern c).mp (Finset.mem_filter.mp h).1
    · exact (hmem_tern c).mp (Finset.mem_filter.mp h).1
  have hbasisS : ∀ k : Fin (m + 2), Pi.single k (1 : ℤ) ∈ S := by
    intro k
    refine Finset.mem_filter.mpr ⟨(hmem_tern _).mpr ?_, ?_⟩
    · intro l; by_cases hlk : l = k <;> simp [Pi.single_apply, hlk]
    · have hk : (1 : ℚ) ≤ (d k : ℚ) := by exact_mod_cast hdpos k
      have hdot : dot (Pi.single k (1 : ℤ)) dq = dq k := by
        simp [dot, Pi.single_apply]
      change 0 < dot (Pi.single k (1 : ℤ)) dq
      rw [hdot]; exact lt_of_lt_of_le zero_lt_one hk
  let Good (e : Fin (m + 2) → ℤ) : Prop :=
    e 0 = 1 ∧ (∀ c ∈ E, dot c (fun k => (e k : ℚ)) = 0) ∧
      (∀ c ∈ S, 0 < dot c (fun k => (e k : ℚ)))
  have hGood_pos : ∀ e, Good e → ∀ k, 1 ≤ e k := by
    intro e he k
    have h0 := he.2.2 (Pi.single k 1) (hbasisS k)
    have hdot : dot (Pi.single k (1 : ℤ)) (fun l => (e l : ℚ)) = (e k : ℚ) := by
      simp [dot, Pi.single_apply]
    rw [hdot] at h0
    have hint : (0 : ℤ) < e k := by exact_mod_cast h0
    omega
  have hd_good : Good d :=
    ⟨hd0, fun c hc => (Finset.mem_filter.mp hc).2, fun c hc => (Finset.mem_filter.mp hc).2⟩
  -- Pick `e` minimizing `∑ k, (e k).toNat` among `Good` vectors
  have hex_wt : ∃ M : ℕ, ∃ e : Fin (m + 2) → ℤ, Good e ∧ ∑ k, (e k).toNat = M :=
    ⟨∑ k, (d k).toNat, d, hd_good, rfl⟩
  classical
  let Mmin := Nat.find hex_wt
  obtain ⟨e, he_good, he_sum⟩ := Nat.find_spec hex_wt
  have he_min : ∀ e', Good e' → Mmin ≤ ∑ k, (e' k).toNat :=
    fun e' he' => Nat.find_min' hex_wt ⟨e', he', rfl⟩
  let eq : Fin (m + 2) → ℚ := fun k => (e k : ℚ)
  have heq0 : eq 0 = 1 := by simp [eq, he_good.1]
  have heqE : ∀ c ∈ E, dot c eq = 0 := he_good.2.1
  have heqS : ∀ c ∈ S, 0 ≤ dot c eq := fun c hc => (he_good.2.2 c hc).le
  -- Decompose `eq = p + r` via `poly_decomp`
  obtain ⟨p, r, hp0, hpE, hpS, hpb, hr0, hrE, hrS, hpr⟩ :=
    poly_decomp E S hES hbasisS (m + 1) eq heq0 heqE heqS
      (by calc Module.finrank ℚ (orthSubspace _) ≤ Module.finrank ℚ (Fin (m + 1) → ℚ) :=
                Submodule.finrank_le _
            _ = m + 1 := Module.finrank_fin_fun ℚ)
  -- Decompose `r` via `cone_decomp`
  obtain ⟨k0, lam0, ws0, hlam0, hws0, hr_eq⟩ :=
    cone_decomp E S hES hbasisS (m + 1) r hr0 hrE hrS
      (by calc Module.finrank ℚ (orthSubspace _) ≤ Module.finrank ℚ (Fin (m + 1) → ℚ) :=
                Submodule.finrank_le _
            _ = m + 1 := Module.finrank_fin_fun ℚ)
  -- Reduce to `s ≤ m + 1` rays via Carathéodory
  let IsRay (w : Fin (m + 2) → ℚ) : Prop :=
    ∃ wi : Fin (m + 2) → ℤ, w = (fun l => (wi l : ℚ)) ∧
      wi 0 = 0 ∧ wi ≠ 0 ∧ (∀ c ∈ E, dot c w = 0) ∧ (∀ c ∈ S, 0 ≤ dot c w) ∧
      (∀ l, |wi l| ≤ (m.factorial : ℤ))
  obtain ⟨s, lam, ws, hs_le, hlam, _, hws_ray, hsum_r⟩ :=
    caratheodory_cone IsRay k0 lam0 (fun i l => (ws0 i l : ℚ)) hlam0
      (fun i => by simp [(hws0 i).1])
      (fun i => ⟨ws0 i, rfl, (hws0 i).1, (hws0 i).2.1, (hws0 i).2.2.1, (hws0 i).2.2.2.1, (hws0 i).2.2.2.2⟩)
  choose wi hwi_eq hwi0 hwine hwiE hwiS hwi_b using hws_ray
  have heq_full : eq = p + ∑ i : Fin s, lam i • ws i := by
    rw [hpr, hr_eq, ← hsum_r]
  -- Key claim: `∀ i, lam i ≤ 1` (by minimality of `e`)!
  have hlam_le1 : ∀ i : Fin s, lam i ≤ 1 := by
    intro i₀
    by_contra hgt
    push_neg at hgt
    let e' : Fin (m + 2) → ℤ := e - wi i₀
    have he'q : (fun l => (e' l : ℚ)) = eq - ws i₀ := by
      ext l; simp [e', eq, hwi_eq i₀]
    have he'_good : Good e' := by
      refine ⟨by simp [e', he_good.1, hwi0 i₀], ?_, ?_⟩
      · intro c hc
        rw [he'q, dot_sub, heqE c hc, hwiE i₀ c hc, sub_zero]
      · intro c hc
        rw [he'q, dot_sub]
        have hdecomp : dot c eq = dot c p + ∑ i : Fin s, lam i * dot c (ws i) := by
          rw [heq_full, dot_add, dot_sum]
          congr 1; apply Finset.sum_congr rfl; intro i _; rw [dot_smul]
        have hdecomp' : dot c eq - dot c (ws i₀) =
            dot c p + (lam i₀ - 1) * dot c (ws i₀) +
            ∑ i ∈ Finset.univ.erase i₀, lam i * dot c (ws i) := by
          rw [hdecomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          ring
        rw [hdecomp']
        have hpos_tot : 0 < dot c eq := he_good.2.2 c hc
        rw [hdecomp, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hpos_tot
        have hp_nn : 0 ≤ dot c p := hpS c hc
        have hwi0_nn : 0 ≤ dot c (ws i₀) := hwiS i₀ c hc
        have hrest_nn : 0 ≤ ∑ i ∈ Finset.univ.erase i₀, lam i * dot c (ws i) :=
          Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (hwiS i c hc)
        have h1_pos : 0 < lam i₀ - 1 := by linarith
        by_cases h1 : 0 < dot c p
        · linarith [mul_nonneg h1_pos.le hwi0_nn]
        · by_cases h2 : 0 < dot c (ws i₀)
          · linarith [mul_pos h1_pos h2]
          · have h20 : dot c (ws i₀) = 0 := le_antisymm (not_lt.mp h2) hwi0_nn
            have h10 : dot c p = 0 := le_antisymm (not_lt.mp h1) hp_nn
            rw [h10, h20] at hpos_tot ⊢
            linarith
    -- Show `∑ k, (e' k).toNat < ∑ k, (e k).toNat`, contradicting minimality!
    have hwi_nn : ∀ l, 0 ≤ wi i₀ l := by
      intro l
      have := hwiS i₀ (Pi.single l 1) (hbasisS l)
      rw [hwi_eq i₀] at this
      have hdot : dot (Pi.single l (1 : ℤ)) (fun j => (wi i₀ j : ℚ)) = (wi i₀ l : ℚ) := by
        simp [dot, Pi.single_apply]
      rw [hdot] at this
      exact_mod_cast this
    obtain ⟨l₀, hl₀_ne⟩ := Function.ne_iff.mp (hwine i₀)
    have hl₀_pos : 0 < wi i₀ l₀ := lt_of_le_of_ne (hwi_nn l₀) hl₀_ne.symm
    have hlt_sum : ∑ l, (e' l).toNat < ∑ l, (e l).toNat := by
      apply Finset.sum_lt_sum
      · intro l _
        have he'_pos := hGood_pos e' he'_good l
        have hwi_l := hwi_nn l
        dsimp [e'] at he'_pos ⊢
        omega
      · refine ⟨l₀, Finset.mem_univ _, ?_⟩
        have he'_pos := hGood_pos e' he'_good l₀
        dsimp [e'] at he'_pos ⊢
        omega
    have hge := he_min e' he'_good
    omega
  -- Now bound every coordinate `e k ≤ 2 * (m + 1)!`!
  have he_bound : ∀ k : Fin (m + 2), e k ≤ 2 * ((m + 1).factorial : ℤ) := by
    intro k
    have hq : (e k : ℚ) ≤ (2 * ((m + 1).factorial : ℤ) : ℚ) := by
      have hk_eq : (e k : ℚ) = p k + ∑ i : Fin s, lam i * ws i k := by
        have := congrFun heq_full k
        simpa [eq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      rw [hk_eq]
      have hsum_le : ∑ i : Fin s, lam i * ws i k ≤ (s : ℚ) * (m.factorial : ℚ) := by
        calc ∑ i : Fin s, lam i * ws i k
            ≤ ∑ _i : Fin s, (m.factorial : ℚ) := by
              apply Finset.sum_le_sum
              intro i _
              have hwi_le : ws i k ≤ (m.factorial : ℚ) := by
                rw [hwi_eq i]
                show (wi i k : ℚ) ≤ (m.factorial : ℚ)
                have := le_trans (le_abs_self (wi i k)) (hwi_b i k)
                exact_mod_cast this
              have hwi_nn : 0 ≤ ws i k := by
                have := hwiS i (Pi.single k 1) (hbasisS k)
                simpa [dot, Pi.single_apply] using this
              nlinarith [hlam i, hlam_le1 i]
          _ = (s : ℚ) * (m.factorial : ℚ) := by simp
      have hs_q : (s : ℚ) ≤ (m + 1 : ℚ) := by exact_mod_cast hs_le
      have hfact : ((m + 1).factorial : ℚ) = (m + 1 : ℚ) * (m.factorial : ℚ) := by
        exact_mod_cast Nat.factorial_succ m
      have hmf_nn : (0 : ℚ) ≤ (m.factorial : ℚ) := by positivity
      have h1 : (s : ℚ) * (m.factorial : ℚ) ≤ ((m + 1).factorial : ℚ) := by
        rw [hfact]; exact mul_le_mul_of_nonneg_right hs_q hmf_nn
      have h2 : p k ≤ ((m + 1).factorial : ℚ) := hpb k
      push_cast
      linarith
    exact_mod_cast hq
  -- Verify equivalence of zero-sum relations on `Ternary`
  refine ⟨e, he_good.1, hGood_pos e he_good, he_bound, ?_⟩
  intro c hc
  have hcT : c ∈ Ternary := (hmem_tern c).mpr hc
  constructor
  · intro h0
    exact he_good.2.1 c (Finset.mem_filter.mpr ⟨hcT, h0⟩)
  · intro he0
    by_contra hd_ne
    rcases lt_or_gt_of_ne hd_ne with hd_neg | hd_pos
    · have hneg_c : -c ∈ S := by
        refine Finset.mem_filter.mpr ⟨(hmem_tern (-c)).mpr ?_, ?_⟩
        · intro k; rcases hc k with h | h | h <;> simp [h]
        · have : dot (-c) dq = -dot c dq := by simp [dot, Finset.sum_neg_distrib]
          linarith
      have hpos := he_good.2.2 (-c) hneg_c
      have hzero : dot (-c) (fun k => (e k : ℚ)) = -dot c (fun k => (e k : ℚ)) := by
        simp [dot, Finset.sum_neg_distrib]
      linarith
    · have hpos := he_good.2.2 c (Finset.mem_filter.mpr ⟨hcT, hd_pos⟩)
      linarith

end OMA.P_mo_514729_R2_H2

theorem OMA.solution : OMA.R_mo_514729_R2.H2 := by
  intro a ha h0 n
  cases n with
  | zero =>
    exact ⟨a, ha, h0, by omega, fun _ _ _ => rfl⟩
  | succ m =>
    let d : Fin (m + 2) → ℤ := fun k => (OMA.P_mo_514729_R2_H2.delta a k : ℤ)
    have hd0 : d 0 = 1 := by simp [d, OMA.P_mo_514729_R2_H2.delta]
    have hdpos : ∀ k : Fin (m + 2), 1 ≤ d k := by
      intro k
      refine Fin.cases ?_ ?_ k
      · simp [d, OMA.P_mo_514729_R2_H2.delta]
      · intro j
        have hlt : a j < a (j + 1) := ha (Nat.lt_succ_self j)
        simp only [d, Fin.val_succ, OMA.P_mo_514729_R2_H2.delta]
        omega
    obtain ⟨e, he0, hepos, heb, hecoll⟩ :=
      OMA.P_mo_514729_R2_H2.exists_small_weights d hd0 hdpos
    -- Define `b : ℕ → ℕ` with `b 0 = 2` and step `e (k + 1)` for `k ≤ m`, step `1` afterwards
    let step : ℕ → ℕ := fun k =>
      if hk : k < m + 1 then (e ⟨k + 1, by omega⟩).toNat else 1
    let b : ℕ → ℕ := fun r => 2 + ∑ k ∈ Finset.range r, step k
    have hstep_pos : ∀ k, 1 ≤ step k := by
      intro k
      by_cases hk : k < m + 1
      · simp only [step, dif_pos hk]
        have := hepos ⟨k + 1, by omega⟩
        omega
      · simp only [step, dif_neg hk, le_refl]
    have hb_strict : StrictMono b := by
      refine strictMono_nat_of_lt_succ fun r => ?_
      dsimp only [b]
      rw [Finset.sum_range_succ]
      have := hstep_pos r
      omega
    have hb0 : b 0 = 2 := by simp [b]
    have hdelta_b : ∀ k : Fin (m + 2),
        (OMA.P_mo_514729_R2_H2.delta b k : ℤ) = e k := by
      intro k
      refine Fin.cases ?_ ?_ k
      · simp [OMA.P_mo_514729_R2_H2.delta, he0]
      · intro j
        have hsub : b (j.val + 1) - b j.val = step j.val := by
          dsimp only [b]; rw [Finset.sum_range_succ]; omega
        simp only [OMA.P_mo_514729_R2_H2.delta, Fin.val_succ, hsub, step, dif_pos j.isLt]
        have hej : 1 ≤ e ⟨j.val + 1, by omega⟩ := hepos ⟨j.val + 1, by omega⟩
        have hcast : ((e ⟨j.val + 1, by omega⟩).toNat : ℤ) = e ⟨j.val + 1, by omega⟩ :=
          Int.toNat_of_nonneg (by omega)
        exact hcast
    have hbn_le : b (m + 1) ≤ 2 + 3 * (m + 1) * (m + 1).factorial := by
      have hsum_le : ∑ k ∈ Finset.range (m + 1), step k ≤
          (m + 1) * (2 * (m + 1).factorial) := by
        calc ∑ k ∈ Finset.range (m + 1), step k
            ≤ ∑ _k ∈ Finset.range (m + 1), (2 * (m + 1).factorial) := by
              apply Finset.sum_le_sum
              intro k hk
              have hlt : k < m + 1 := Finset.mem_range.mp hk
              simp only [step, dif_pos hlt]
              have hle := heb ⟨k + 1, by omega⟩
              omega
          _ = (m + 1) * (2 * (m + 1).factorial) := by simp
      dsimp only [b]
      nlinarith [Nat.factorial_pos (m + 1)]
    have hcoll_bool : ∀ u v : Fin (m + 2) → Bool,
        OMA.P_mo_514729_R2_H2.subsetSum a (m + 1) u = OMA.P_mo_514729_R2_H2.subsetSum a (m + 1) v ↔
        OMA.P_mo_514729_R2_H2.subsetSum b (m + 1) u = OMA.P_mo_514729_R2_H2.subsetSum b (m + 1) v := by
      intro u v
      let c : Fin (m + 2) → ℤ := fun k => (if u k then 1 else 0) - (if v k then 1 else 0)
      have hc_tern : ∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1 := by
        intro k; cases hu : u k <;> cases hv : v k <;> simp [c, hu, hv]
      have hdot_a : OMA.P_mo_514729_R2_H2.dot c (fun k => (d k : ℚ)) =
          (OMA.P_mo_514729_R2_H2.subsetSum a (m + 1) u : ℚ) -
          (OMA.P_mo_514729_R2_H2.subsetSum a (m + 1) v : ℚ) := by
        simp only [OMA.P_mo_514729_R2_H2.dot, OMA.P_mo_514729_R2_H2.subsetSum, d, c,
          Nat.cast_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        cases u k <;> cases v k <;> simp
      have hdot_b : OMA.P_mo_514729_R2_H2.dot c (fun k => (e k : ℚ)) =
          (OMA.P_mo_514729_R2_H2.subsetSum b (m + 1) u : ℚ) -
          (OMA.P_mo_514729_R2_H2.subsetSum b (m + 1) v : ℚ) := by
        simp only [OMA.P_mo_514729_R2_H2.dot, OMA.P_mo_514729_R2_H2.subsetSum, c,
          Nat.cast_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro k _
        have hdb : (e k : ℚ) = (OMA.P_mo_514729_R2_H2.delta b k : ℚ) := by
          exact_mod_cast (hdelta_b k).symm
        rw [hdb]
        cases u k <;> cases v k <;> simp
      have heqv := hecoll c hc_tern
      rw [hdot_a, hdot_b, sub_eq_zero, sub_eq_zero] at heqv
      exact_mod_cast heqv
    exact ⟨b, hb_strict, hb0, hbn_le,
      fun p f hf0 => OMA.P_mo_514729_R2_H2.sum_f_mass_eq ha h0 hb_strict hb0 (m + 1) hcoll_bool p f hf0⟩
