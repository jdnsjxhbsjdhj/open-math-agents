import OMAReductions.R_wp_hodge_conjecture_R2_H3_R3
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Analysis.SpecificLimits.Basic

-- Credit: @scipher888

/-!
# Proof of `wp-hodge-conjecture.R2.H3.R3.H2` (Hatcher, Algebraic Topology, Prop. 2.21)

Two-set barycentric subdivision for rational singular cycles:
given any topological space `E`, subset `Y ⊆ U ∪ V` with `U, V` open, and any `j`-cycle `a`
supported in `Y`, there exists a `j`-cycle `u` supported in `Y` whose simplices each map
entirely into `U` or entirely into `V`, and a `(j+1)`-chain `b` supported in `Y` with
`boundary j b = a - u`.

Proof outline:
1. Work with formal rational linear combinations of affine simplices `Fin (k + 1) → BarySimplex m`
   (`AffChain k m`), with affine boundary `affBoundary` and cone `affCone`.
2. Define universal barycentric subdivision `subdiv k` and chain homotopy `homotop k` recursively
   on `k`, proving the exact chain-map (`∂ S = S ∂`) and chain-homotopy (`∂ T + T ∂ = id - S`)
   identities via the simplicial cancellation `∂² = 0`.
3. Push `subdiv` and `homotop` to arbitrary topological spaces `E` via `pushChain`, yielding
   natural operators `subdivChain` and `homotopChain` on `Chain k E` that preserve `ChainIn Y`.
4. Prove the `(k / (k + 1))` mesh-diameter contraction in the `ℓ^∞` (`Pi`) metric on `BarySimplex m`
   for each barycentric subdivision step.
5. For a cycle `a` with finite support in `Y ⊆ U ∪ V`, apply the Lebesgue number lemma on the
   compact metric space `BarySimplex j` to each simplex in `a.support`, take a common positive
   Lebesgue number `δ > 0`, pick `r` with `(j / (j + 1))^r < δ`, and set `u = subdivChain^[r] a`
   and `b = ∑ t < r, homotopChain (subdivChain^[t] a)`.
-/

namespace OMA.P_wp_hodge_conjecture_R2_H3_R3_H2

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 OMA.R_wp_hodge_conjecture_R2_H3_R3
open scoped BigOperators

noncomputable section

/-! ### Part 1: Pushforward of singular chains and basic `ChainIn` lemmas -/

private def pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) : Chain k A →ₗ[ℚ] Chain k B :=
  Finsupp.linearCombination ℚ (fun s : Simplex k A => Finsupp.single (f.comp s) (1 : ℚ))

private lemma pushChain_single {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (s : Simplex k A) (q : ℚ) :
    pushChain f (Finsupp.single s q) = Finsupp.single (f.comp s) q := by
  simp [pushChain]

private lemma pushChain_comp {k : ℕ} {A B C_ : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C_]
    (f : C(B, C_)) (g : C(A, B)) (c : Chain k A) :
    pushChain f (pushChain g c) = pushChain (f.comp g) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, pushChain_single, pushChain_single]
    rfl

private lemma pushChain_id {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    pushChain (ContinuousMap.id A) c = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single]
    rfl

private lemma boundary_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val) := by
  simp [boundary]

private lemma boundary_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain (k + 1) A) :
    boundary k (pushChain f c) = pushChain f (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, boundary_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pushChain_single]
    rfl

private lemma chainIn_zero {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) :
    ChainIn X (0 : Chain k E) := by
  intro s hs; exact absurd rfl hs

private lemma chainIn_add {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c₁ c₂ : Chain k E} (h₁ : ChainIn X c₁) (h₂ : ChainIn X c₂) :
    ChainIn X (c₁ + c₂) := by
  intro s hs t
  have : c₁ s ≠ 0 ∨ c₂ s ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (by simp [h.1, h.2])
  rcases this with h | h
  · exact h₁ s h t
  · exact h₂ s h t

private lemma chainIn_smul {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    {c : Chain k E} (q : ℚ) (hc : ChainIn X c) :
    ChainIn X (q • c) := by
  intro s hs t
  have : c s ≠ 0 := by
    intro h0; exact hs (by simp [h0])
  exact hc s this t

private lemma chainIn_sum {k : ℕ} {E ι : Type*} [TopologicalSpace E] {X : Set E}
    (S : Finset ι) (f : ι → Chain k E) (hf : ∀ i ∈ S, ChainIn X (f i)) :
    ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using chainIn_zero X
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact chainIn_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma chainIn_single {k : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E}
    (s : Simplex k E) (q : ℚ) (hs : ∀ t, s t ∈ X) :
    ChainIn X (Finsupp.single s q) := by
  intro σ hσ t
  by_cases hEq : σ = s
  · subst hEq; exact hs t
  · exact absurd (Finsupp.single_eq_of_ne hEq) hσ

private lemma chainIn_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {X : Set A} {Y : Set B} {f : C(A, B)} (hf : ∀ x ∈ X, f x ∈ Y)
    {c : Chain k A} (hc : ChainIn X c) :
    ChainIn Y (pushChain f c) := by
  have hsum : pushChain f c = ∑ s ∈ c.support, Finsupp.single (f.comp s) (c s) := by
    rw [pushChain, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_single (f.comp s) (c s) fun t => hf (s t) (hc s hs0 t)

private lemma chainIn_univ {k : ℕ} {A : Type*} [TopologicalSpace A] (c : Chain k A) :
    ChainIn Set.univ c := fun _ _ _ => trivial

/-! ### Part 2: Affine simplices and affine chains inside `BarySimplex m` -/

private def stdVert (m : ℕ) (j : Fin (m + 1)) : BarySimplex m :=
  ⟨fun r => if r = j then (1 : ℝ) else 0, by
    refine ⟨fun r => by dsimp only; split_ifs <;> norm_num, ?_⟩
    simp⟩

private def affSimplex {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) :
    Simplex k (BarySimplex m) where
  toFun t :=
    ⟨fun r => ∑ i : Fin (k + 1), t.val i * (v i).val r, by
      refine ⟨fun r => Finset.sum_nonneg fun i _ => mul_nonneg (t.property.1 i) ((v i).property.1 r), ?_⟩
      calc (∑ r : Fin (m + 1), ∑ i : Fin (k + 1), t.val i * (v i).val r)
          = ∑ i : Fin (k + 1), ∑ r : Fin (m + 1), t.val i * (v i).val r := Finset.sum_comm
        _ = ∑ i : Fin (k + 1), t.val i * ∑ r : Fin (m + 1), (v i).val r :=
            Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ i : Fin (k + 1), t.val i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [(v i).property.2, mul_one]
        _ = 1 := t.property.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun r => ?_
    refine continuous_finsetSum Finset.univ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

private lemma affSimplex_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (t : BarySimplex k) (r : Fin (m + 1)) :
    (affSimplex v t).val r = ∑ i : Fin (k + 1), t.val i * (v i).val r := rfl

private lemma affSimplex_stdVert_apply {k m : ℕ} (v : Fin (k + 1) → BarySimplex m)
    (a : Fin (k + 1)) : affSimplex v (stdVert k a) = v a := by
  ext r
  change ∑ i : Fin (k + 1), (if i = a then (1 : ℝ) else 0) * (v i).val r = (v a).val r
  simp

private lemma affSimplex_stdVert (m : ℕ) :
    affSimplex (stdVert m) = ContinuousMap.id (BarySimplex m) := by
  ext t r
  change ∑ i : Fin (m + 1), t.val i * (if r = i then (1 : ℝ) else 0) = t.val r
  simp

private lemma affSimplex_comp {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    (affSimplex v).comp (affSimplex w) = affSimplex (fun i => affSimplex v (w i)) := by
  ext t r
  change (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r) =
    ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r
  calc (∑ j : Fin (l + 1), (∑ i : Fin (k + 1), t.val i * (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), t.val i * (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun j _ => Finset.sum_mul _ _ _
    _ = ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), t.val i * ((w i).val j * (v j).val r) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    _ = ∑ i : Fin (k + 1), t.val i * ∑ j : Fin (l + 1), (w i).val j * (v j).val r :=
        Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm

private lemma stdSimplex_map_eq_affSimplex {k : ℕ} (i : Fin (k + 2)) :
    (⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩ :
      Simplex k (BarySimplex (k + 1))) =
    affSimplex (stdVert (k + 1) ∘ i.succAbove) := by
  ext t r
  change (Finsupp.mapDomain i.succAbove (Finsupp.equivFunOnFinite.symm t.val)) r =
    ∑ a : Fin (k + 1), t.val a * if r = i.succAbove a then (1 : ℝ) else 0
  by_cases hr : ∃ a : Fin (k + 1), i.succAbove a = r
  · rcases hr with ⟨a₀, rfl⟩
    rw [Finsupp.mapDomain_apply (Fin.succAbove_right_injective)]
    change t.val a₀ = ∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0
    have hsum : (∑ a : Fin (k + 1), t.val a * if i.succAbove a₀ = i.succAbove a then (1 : ℝ) else 0) =
        ∑ a : Fin (k + 1), if a = a₀ then t.val a else 0 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : a = a₀
      · subst h; simp
      · have hne : i.succAbove a₀ ≠ i.succAbove a := fun heq =>
          h (Fin.succAbove_right_injective heq).symm
        simp [h, hne]
    rw [hsum]; simp
  · rw [Finsupp.mapDomain_of_notMem_range _ _ hr]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    have hne : r ≠ i.succAbove a := fun h => hr ⟨a, h.symm⟩
    simp [hne]

private lemma simplexFace_affSimplex {k m : ℕ}
    (v : Fin (k + 2) → BarySimplex m) (i : Fin (k + 2)) :
    simplexFace (affSimplex v) i = affSimplex (v ∘ i.succAbove) := by
  unfold simplexFace
  rw [stdSimplex_map_eq_affSimplex, affSimplex_comp]
  congr 1
  funext a
  exact affSimplex_stdVert_apply v (i.succAbove a)

private def bary {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) : BarySimplex m :=
  ⟨fun r => (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (v i).val r, by
    refine ⟨fun r => mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => (v i).property.1 r), ?_⟩
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hsum : (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r) = (k : ℝ) + 1 := by
      calc (∑ i : Fin (k + 1), ∑ r : Fin (m + 1), (v i).val r)
          = ∑ _i : Fin (k + 1), (1 : ℝ) := Finset.sum_congr rfl fun i _ => (v i).property.2
        _ = (k : ℝ) + 1 := by simp
    rw [hsum]
    have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp⟩

private lemma affSimplex_bary {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (w : Fin (k + 1) → BarySimplex l) :
    affSimplex v (bary w) = bary (fun i => affSimplex v (w i)) := by
  ext r
  simp only [affSimplex_apply, bary]
  calc (∑ j : Fin (l + 1), ((1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j) * (v j).val r)
      = ∑ j : Fin (l + 1), (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), (w i).val j * (v j).val r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (1 / ((k : ℝ) + 1)) * ∑ j : Fin (l + 1), ∑ i : Fin (k + 1), (w i).val j * (v j).val r :=
        (Finset.mul_sum _ _ _).symm
    _ = (1 / ((k : ℝ) + 1)) * ∑ i : Fin (k + 1), ∑ j : Fin (l + 1), (w i).val j * (v j).val r := by
        rw [Finset.sum_comm]

/-! ### Part 3: Affine chains, cone operator, and `∂² = 0` -/

private abbrev AffChain (k m : ℕ) := (Fin (k + 1) → BarySimplex m) →₀ ℚ

private def evalAff {k m : ℕ} : AffChain k m →ₗ[ℚ] Chain k (BarySimplex m) :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (affSimplex v) (1 : ℚ))

private lemma evalAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    evalAff (Finsupp.single v q) = Finsupp.single (affSimplex v) q := by
  simp [evalAff]

private def affBoundary (k m : ℕ) : AffChain (k + 1) m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v =>
    ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val))

private lemma affBoundary_single {k m : ℕ} (v : Fin (k + 2) → BarySimplex m) (q : ℚ) :
    affBoundary k m (Finsupp.single v q) =
      q • ∑ i : Fin (k + 2), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
  simp [affBoundary]

private lemma evalAff_affBoundary {k m : ℕ} (c : AffChain (k + 1) m) :
    evalAff (affBoundary k m c) = boundary k (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [affBoundary_single, evalAff_single, boundary_single, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [evalAff_single, simplexFace_affSimplex]

private def affCone {k m : ℕ} (p : BarySimplex m) : AffChain k m →ₗ[ℚ] AffChain (k + 1) m :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (Fin.cons p v) (1 : ℚ))

private lemma affCone_single {k m : ℕ} (p : BarySimplex m)
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affCone p (Finsupp.single v q) = Finsupp.single (Fin.cons p v) q := by
  simp [affCone]

private def aug {m : ℕ} : AffChain 0 m →ₗ[ℚ] ℚ :=
  Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))

private lemma aug_single {m : ℕ} (v : Fin 1 → BarySimplex m) (q : ℚ) :
    aug (Finsupp.single v q) = q := by
  simp [aug]

private lemma affBoundary_affCone_zero {m : ℕ} (p : BarySimplex m) (c : AffChain 0 m) :
    affBoundary 0 m (affCone p c) = c - aug c • Finsupp.single (fun _ => p) (1 : ℚ) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, add_smul]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, aug_single, Fin.sum_univ_two]
    have h0 : Fin.cons p v ∘ (0 : Fin 2).succAbove = v := by
      funext a; fin_cases a; rfl
    have h1 : Fin.cons p v ∘ (1 : Fin 2).succAbove = fun _ => p := by
      funext a; fin_cases a; rfl
    rw [h0, h1]
    simp only [Fin.val_zero, pow_zero, Fin.val_one, pow_one, smul_add, Finsupp.smul_single,
      sub_eq_add_neg]
    simp

private lemma affBoundary_affCone_succ {k m : ℕ} (p : BarySimplex m) (c : AffChain (k + 1) m) :
    affBoundary (k + 1) m (affCone p c) = c - affCone p (affBoundary k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single v q =>
    rw [affCone_single, affBoundary_single, affBoundary_single, Fin.sum_univ_succ]
    have h0 : Fin.cons p v ∘ (0 : Fin (k + 3)).succAbove = v := by
      funext a; simp
    have hsucc : ∀ i : Fin (k + 2),
        Fin.cons p v ∘ i.succ.succAbove = Fin.cons p (v ∘ i.succAbove) := by
      intro i
      funext a
      cases a using Fin.cases with
      | zero => simp [Fin.succAbove]
      | succ b =>
        simp only [Function.comp_apply, Fin.cons_succ]
        have hidx : i.succ.succAbove b.succ = (i.succAbove b).succ := by
          ext
          simp only [Fin.succAbove]
          split_ifs with h1 h2 h2 <;> (simp_all [Fin.lt_def, Fin.castSucc]; try omega)
        rw [hidx, Fin.cons_succ]
    rw [h0, Fin.val_zero, pow_zero, smul_add, Finsupp.smul_single, smul_eq_mul, mul_one,
      map_smul, map_sum, sub_eq_add_neg, ← smul_neg]
    congr 1
    rw [← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hsucc i, affCone_single, Fin.val_succ, pow_succ, mul_neg_one, ← Finsupp.single_neg]

private lemma succAbove_comp_swap {k : ℕ} {i : Fin (k + 3)} {r : Fin (k + 2)}
    (hir : i.val ≤ r.val) :
    r.succ.succAbove ∘ (⟨i.val, by omega⟩ : Fin (k + 2)).succAbove =
      i.succAbove ∘ r.succAbove := by
  funext x
  simp only [Function.comp_apply, Fin.succAbove]
  ext
  split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> simp_all [Fin.lt_def, Fin.castSucc] <;> omega

private lemma double_face_cancel {k : ℕ} {α : Type*} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (g : (Fin (k + 1) → α) → M) (v : Fin (k + 3) → α) :
    (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) = 0 := by
  classical
  have hprod : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) •
      ∑ r : Fin (k + 2), ((-1 : ℚ) ^ r.val) • g (v ∘ i.succAbove ∘ r.succAbove)) =
      ∑ p : Fin (k + 3) × Fin (k + 2),
        ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← pow_add]
  rw [hprod]
  let P := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)
  let Q_ := Finset.univ.filter (fun p : Fin (k + 3) × Fin (k + 2) => ¬ p.1.val ≤ p.2.val)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin (k + 3) × Fin (k + 2) => p.1.val ≤ p.2.val)]
  change (∑ p ∈ P, _) + (∑ p ∈ Q_, _) = 0
  suffices hneg : (∑ p ∈ Q_, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      -(∑ p ∈ P, ((-1 : ℚ) ^ (p.1.val + p.2.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) by
    rw [hneg, add_neg_cancel]
  rw [← Finset.sum_neg_distrib]
  symm
  refine Finset.sum_bij (fun p hp => (p.2.succ, (⟨p.1.val, by
    have hle := (Finset.mem_filter.mp hp).2; omega⟩ : Fin (k + 2)))) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [P, Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    dsimp; omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun x => x.2.val) heq
    dsimp at h1 h2
    exact Prod.ext (Fin.ext h2) (Fin.succ_inj.mp h1)
  · intro q hq
    simp only [Q_, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hgt : q.2.val < q.1.val := not_le.mp hq
    let p : Fin (k + 3) × Fin (k + 2) :=
      (⟨q.2.val, by omega⟩, ⟨q.1.val - 1, by omega⟩)
    refine ⟨p, ?_, ?_⟩
    · simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, p]; omega
    · apply Prod.ext
      · apply Fin.ext; dsimp [p]; omega
      · apply Fin.ext; dsimp [p]
  · intro p hp
    have hle : p.1.val ≤ p.2.val := (Finset.mem_filter.mp hp).2
    have hcomp : p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        p.1.succAbove ∘ p.2.succAbove := succAbove_comp_swap hle
    have hfun : v ∘ p.2.succ.succAbove ∘ (⟨p.1.val, by omega⟩ : Fin (k + 2)).succAbove =
        v ∘ p.1.succAbove ∘ p.2.succAbove := by
      funext x; exact congrArg v (congrFun hcomp x)
    rw [hfun]
    have hpow : (-1 : ℚ) ^ (p.2.succ.val + p.1.val) = -((-1 : ℚ) ^ (p.1.val + p.2.val)) := by
      rw [Fin.val_succ, show p.2.val + 1 + p.1.val = (p.1.val + p.2.val) + 1 by omega,
        pow_succ, mul_neg_one]
    change -((-1 : ℚ) ^ (p.1.val + p.2.val) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)) =
      ((-1 : ℚ) ^ (p.2.succ.val + p.1.val)) • g (v ∘ p.1.succAbove ∘ p.2.succAbove)
    rw [hpow, neg_smul]

private def affMap {k m m' : ℕ} (f : BarySimplex m → BarySimplex m') :
    AffChain k m →ₗ[ℚ] AffChain k m' :=
  Finsupp.linearCombination ℚ (fun v => Finsupp.single (f ∘ v) (1 : ℚ))

private lemma affMap_single {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    affMap f (Finsupp.single v q) = Finsupp.single (f ∘ v) q := by
  simp [affMap]

private lemma evalAff_affMap {k l m : ℕ}
    (v : Fin (l + 1) → BarySimplex m) (c : AffChain k l) :
    evalAff (affMap (affSimplex v) c) = pushChain (affSimplex v) (evalAff c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affMap_single, evalAff_single, evalAff_single, pushChain_single, affSimplex_comp]
    rfl

private lemma affMap_affCone {k m m' : ℕ} (f : BarySimplex m → BarySimplex m')
    (p : BarySimplex m) (c : AffChain k m) :
    affMap f (affCone p c) = affCone (f p) (affMap f c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single w q =>
    rw [affCone_single, affMap_single, affMap_single, affCone_single]
    congr 1
    funext a
    cases a using Fin.cases <;> simp

/-! ### Part 4: Universal barycentric subdivision `subdiv` and chain homotopy `homotop` -/

private def subdiv : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain k m
  | 0, _, v => Finsupp.single v 1
  | k + 1, _, v =>
    affCone (bary v) (∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove))

private def homotop : (k : ℕ) → {m : ℕ} → (Fin (k + 1) → BarySimplex m) → AffChain (k + 1) m
  | 0, _, _ => 0
  | k + 1, _, v =>
    affCone (bary v) (Finsupp.single v 1 - subdiv (k + 1) v -
      ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove))

private lemma affMap_subdiv {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (subdiv k w) = subdiv k (affSimplex f ∘ w)
  | 0, w => by simp [subdiv, affMap_single]
  | k + 1, w => by
    rw [subdiv, subdiv, affMap_affCone, affSimplex_bary, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_subdiv f k (w ∘ i.succAbove)]
    rfl

private lemma affMap_homotop {l m : ℕ} (f : Fin (l + 1) → BarySimplex m) :
    ∀ (k : ℕ) (w : Fin (k + 1) → BarySimplex l),
      affMap (affSimplex f) (homotop k w) = homotop k (affSimplex f ∘ w)
  | 0, w => by simp [homotop]
  | k + 1, w => by
    rw [homotop, homotop, affMap_affCone, affSimplex_bary]
    congr 1
    rw [map_sub, map_sub, affMap_single, affMap_subdiv, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, affMap_homotop f k (w ∘ i.succAbove)]
    rfl

private lemma affBoundary_subdiv :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary k m (subdiv (k + 1) v) =
        ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • subdiv k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [subdiv, affBoundary_affCone_zero]
    have haug : aug (∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove)) = 0 := by
      simp only [subdiv]
      rw [Fin.sum_univ_two, map_add, map_smul, map_smul, aug_single, aug_single]
      norm_num
    rw [haug, zero_smul, sub_zero]
  | k + 1, m, v => by
    rw [subdiv, affBoundary_affCone_succ]
    have hzero : affBoundary k m
        (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary k m (((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • subdiv k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_subdiv k m (v ∘ i.succAbove)]
        rfl
      simp_rw [hterm]
      exact double_face_cancel (fun w => subdiv k w) v
    rw [hzero, map_zero, sub_zero]

private lemma affBoundary_homotop_zero (m : ℕ) (v : Fin 1 → BarySimplex m) :
    affBoundary 0 m (homotop 0 v) = Finsupp.single v 1 - subdiv 0 v := by
  simp [homotop, subdiv]

private lemma affBoundary_homotop_succ :
    ∀ (k m : ℕ) (v : Fin (k + 2) → BarySimplex m),
      affBoundary (k + 1) m (homotop (k + 1) v) =
        Finsupp.single v 1 - subdiv (k + 1) v -
          ∑ i : Fin (k + 2), ((-1 : ℚ) ^ i.val) • homotop k (v ∘ i.succAbove)
  | 0, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have h0 : affBoundary 0 m (Finsupp.single v 1 - subdiv 1 v -
        ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • homotop 0 (v ∘ i.succAbove)) = 0 := by
      simp only [homotop, smul_zero, Finset.sum_const_zero, sub_zero, map_sub,
        affBoundary_single, affBoundary_subdiv, one_smul]
      have heq : (∑ i : Fin 2, Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val)) =
          ∑ i : Fin 2, ((-1 : ℚ) ^ i.val) • subdiv 0 (v ∘ i.succAbove) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [subdiv]
      rw [heq, sub_self]
    rw [h0, map_zero, sub_zero]
  | k + 1, m, v => by
    rw [homotop, affBoundary_affCone_succ]
    have hzero : affBoundary (k + 1) m (Finsupp.single v 1 - subdiv (k + 2) v -
        ∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) = 0 := by
      rw [map_sub, map_sub, affBoundary_single, one_smul, affBoundary_subdiv, map_sum]
      have hterm : ∀ i : Fin (k + 3),
          affBoundary (k + 1) m (((-1 : ℚ) ^ i.val) • homotop (k + 1) (v ∘ i.succAbove)) =
          ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) 1 -
          ((-1 : ℚ) ^ i.val) • subdiv (k + 1) (v ∘ i.succAbove) -
          ((-1 : ℚ) ^ i.val) • ∑ r : Fin (k + 2),
            ((-1 : ℚ) ^ r.val) • homotop k (v ∘ i.succAbove ∘ r.succAbove) := by
        intro i
        rw [map_smul, affBoundary_homotop_succ k m (v ∘ i.succAbove), smul_sub, smul_sub]
        rfl
      simp_rw [hterm]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        double_face_cancel (fun w => homotop k w) v, sub_zero]
      have h1 : (∑ i : Fin (k + 3), ((-1 : ℚ) ^ i.val) • Finsupp.single (v ∘ i.succAbove) (1 : ℚ)) =
          ∑ i : Fin (k + 3), Finsupp.single (v ∘ i.succAbove) ((-1 : ℚ) ^ i.val) := by
        refine Finset.sum_congr rfl fun i _ => by simp
      rw [h1, sub_sub_sub_cancel_right, sub_self]
    rw [hzero, map_zero, sub_zero]

/-! ### Part 5: Subdivision and homotopy operators on singular chains `Chain k E` -/

private def subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (subdiv k (stdVert k))))

private def homotopChain (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain k E →ₗ[ℚ] Chain (k + 1) E :=
  Finsupp.linearCombination ℚ (fun s : Simplex k E =>
    pushChain s (evalAff (homotop k (stdVert k))))

private lemma subdivChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    subdivChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (subdiv k (stdVert k))) := by
  simp [subdivChain]

private lemma homotopChain_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex k E) (q : ℚ) :
    homotopChain k (Finsupp.single s q) =
      q • pushChain s (evalAff (homotop k (stdVert k))) := by
  simp [homotopChain]

private lemma boundary_subdivChain (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary k (subdivChain (k + 1) c) = subdivChain k (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [subdivChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_subdiv, map_sum, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subdivChain_single, map_smul, map_smul]
    congr 1
    unfold simplexFace
    rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
        stdVert (k + 1) ∘ i.succAbove := by
      funext a; exact affSimplex_stdVert_apply _ a
    rw [hcomp]

private lemma boundary_homotopChain_zero {E : Type*} [TopologicalSpace E] (c : Chain 0 E) :
    boundary 0 (homotopChain 0 c) = c - subdivChain 0 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, hx, hy]
    abel
  | single s q =>
    rw [homotopChain_single, subdivChain_single, map_smul, boundary_pushChain,
      ← evalAff_affBoundary, affBoundary_homotop_zero, map_sub, map_sub,
      evalAff_single, pushChain_single, affSimplex_stdVert, ContinuousMap.comp_id,
      smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]

private lemma boundary_homotopChain_succ (k : ℕ) {E : Type*} [TopologicalSpace E]
    (c : Chain (k + 1) E) :
    boundary (k + 1) (homotopChain (k + 1) c) + homotopChain k (boundary k c) =
      c - subdivChain (k + 1) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    have h := congrArg₂ (· + ·) hx hy
    have hlhs : boundary (k + 1) (homotopChain (k + 1) x) +
        boundary (k + 1) (homotopChain (k + 1) y) +
        (homotopChain k (boundary k x) + homotopChain k (boundary k y)) =
        (boundary (k + 1) (homotopChain (k + 1) x) + homotopChain k (boundary k x)) +
        (boundary (k + 1) (homotopChain (k + 1) y) + homotopChain k (boundary k y)) := by abel
    rw [hlhs, h]
    abel
  | single s q =>
    rw [homotopChain_single, boundary_single, map_smul, map_smul, map_sum,
      boundary_pushChain, ← evalAff_affBoundary, affBoundary_homotop_succ,
      map_sub, map_sub, map_sub, map_sub, evalAff_single, pushChain_single,
      affSimplex_stdVert, ContinuousMap.comp_id, map_sum, map_sum, subdivChain_single,
      smul_sub, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one]
    have hsum : (∑ i : Fin (k + 2), homotopChain k (Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))) =
        ∑ i : Fin (k + 2), pushChain s (evalAff (((-1 : ℚ) ^ i.val) • homotop k (stdVert (k + 1) ∘ i.succAbove))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [homotopChain_single, map_smul, map_smul]
      congr 1
      unfold simplexFace
      rw [stdSimplex_map_eq_affSimplex, ← pushChain_comp, ← evalAff_affMap, affMap_homotop]
      have hcomp : affSimplex (stdVert (k + 1) ∘ i.succAbove) ∘ stdVert k =
          stdVert (k + 1) ∘ i.succAbove := by
        funext a; exact affSimplex_stdVert_apply _ a
      rw [hcomp]
    rw [hsum]
    abel

private lemma chainIn_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (subdivChain k c) := by
  have hsum : subdivChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (subdiv k (stdVert k))) := by
    rw [subdivChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma chainIn_homotopChain {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y (homotopChain k c) := by
  have hsum : homotopChain k c = ∑ s ∈ c.support, c s • pushChain s (evalAff (homotop k (stdVert k))) := by
    rw [homotopChain, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hsum]
  refine chainIn_sum c.support _ fun s hs => ?_
  have hs0 : c s ≠ 0 := Finsupp.mem_support_iff.mp hs
  exact chainIn_smul (c s) (chainIn_pushChain (fun x _ => hc s hs0 x) (chainIn_univ _))

private lemma isCycle_subdivChain {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    IsCycle (subdivChain k c) := by
  cases k with
  | zero => trivial
  | succ j =>
    change boundary j (subdivChain (j + 1) c) = 0
    rw [boundary_subdivChain, hc, map_zero]

private lemma boundary_homotopChain_of_isCycle {k : ℕ} {E : Type*} [TopologicalSpace E]
    {c : Chain k E} (hc : IsCycle c) :
    boundary k (homotopChain k c) = c - subdivChain k c := by
  cases k with
  | zero => exact boundary_homotopChain_zero c
  | succ j =>
    have h := boundary_homotopChain_succ j c
    have hc' : boundary j c = 0 := hc
    rw [hc', map_zero, add_zero] at h
    exact h

/-! ### Part 6: Iterated subdivision and mesh-diameter contraction -/

private lemma chainIn_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hc : ChainIn Y c) :
    ChainIn Y ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact chainIn_subdivChain ih

private lemma isCycle_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) {c : Chain k E} (hc : IsCycle c) :
    IsCycle ((subdivChain k)^[r] c) := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact isCycle_subdivChain ih

private lemma exists_homotopy_subdivIter {k : ℕ} {E : Type*} [TopologicalSpace E] {Y : Set E}
    (r : ℕ) {c : Chain k E} (hY : ChainIn Y c) (hc : IsCycle c) :
    ∃ b : Chain (k + 1) E, ChainIn Y b ∧ boundary k b = c - (subdivChain k)^[r] c := by
  refine ⟨∑ t ∈ Finset.range r, homotopChain k ((subdivChain k)^[t] c), ?_, ?_⟩
  · refine chainIn_sum (Finset.range r) _ fun t _ => ?_
    exact chainIn_homotopChain (chainIn_subdivIter t hY)
  · rw [map_sum]
    have hterm : ∀ t ∈ Finset.range r,
        boundary k (homotopChain k ((subdivChain k)^[t] c)) =
          (subdivChain k)^[t] c - (subdivChain k)^[t + 1] c := by
      intro t _
      rw [boundary_homotopChain_of_isCycle (isCycle_subdivIter t hc), Function.iterate_succ_apply']
    rw [Finset.sum_congr rfl hterm]
    clear hterm
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      abel

/-- Affine-level iterated subdivision operator `AffChain k m →ₗ[ℚ] AffChain k m`. -/
private def subdivAff (k m : ℕ) : AffChain k m →ₗ[ℚ] AffChain k m :=
  Finsupp.linearCombination ℚ (fun v : Fin (k + 1) → BarySimplex m => subdiv k v)

private lemma subdivAff_single {k m : ℕ} (v : Fin (k + 1) → BarySimplex m) (q : ℚ) :
    subdivAff k m (Finsupp.single v q) = q • subdiv k v := by
  simp [subdivAff]

private lemma subdivChain_evalAff {k m : ℕ} (c : AffChain k m) :
    subdivChain k (evalAff c) = evalAff (subdivAff k m c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single v q =>
    rw [evalAff_single, subdivChain_single, subdivAff_single, map_smul,
      ← evalAff_affMap, affMap_subdiv]
    have hcomp : affSimplex v ∘ stdVert k = v := by
      funext a; exact affSimplex_stdVert_apply v a
    rw [hcomp]

private lemma subdivChain_pushChain {k : ℕ} {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : C(A, B)) (c : Chain k A) :
    subdivChain k (pushChain f c) = pushChain f (subdivChain k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single s q =>
    rw [pushChain_single, subdivChain_single, subdivChain_single, map_smul, pushChain_comp]

private lemma subdivIter_single {k : ℕ} {E : Type*} [TopologicalSpace E]
    (r : ℕ) (s : Simplex k E) :
    (subdivChain k)^[r] (Finsupp.single s (1 : ℚ)) =
      pushChain s (evalAff ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ)))) := by
  induction r with
  | zero =>
    simp [evalAff_single, pushChain_single, affSimplex_stdVert]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, subdivChain_pushChain, subdivChain_evalAff,
      Function.iterate_succ_apply']

/-! ### Part 7: Metric diameter contraction in `BarySimplex m` -/

private lemma dist_le_one_barySimplex {m : ℕ} (x y : BarySimplex m) :
    dist x y ≤ 1 := by
  rw [Subtype.dist_eq, dist_pi_le_iff zero_le_one]
  intro r
  rw [Real.dist_eq]
  have hx0 : 0 ≤ x.val r := x.property.1 r
  have hy0 : 0 ≤ y.val r := y.property.1 r
  have hx1 : x.val r ≤ 1 := by
    calc x.val r ≤ ∑ i : Fin (m + 1), x.val i :=
          Finset.single_le_sum (fun i _ => x.property.1 i) (Finset.mem_univ r)
      _ = 1 := x.property.2
  have hy1 : y.val r ≤ 1 := by
    calc y.val r ≤ ∑ i : Fin (m + 1), y.val i :=
          Finset.single_le_sum (fun i _ => y.property.1 i) (Finset.mem_univ r)
      _ = 1 := y.property.2
  rw [abs_le]
  constructor <;> linarith

private lemma dist_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (x y : BarySimplex k) :
    dist (affSimplex v x) (affSimplex v y) ≤ D := by
  rw [Subtype.dist_eq, dist_pi_le_iff hD]
  intro r
  rw [Real.dist_eq, affSimplex_apply, affSimplex_apply]
  have hdiff : (∑ i : Fin (k + 1), x.val i * (v i).val r) -
      (∑ j : Fin (k + 1), y.val j * (v j).val r) =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r) := by
    have h1 : (∑ i : Fin (k + 1), x.val i * (v i).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := by
      refine Finset.sum_congr rfl fun i _ => ?_
      calc x.val i * (v i).val r = x.val i * (∑ j : Fin (k + 1), y.val j) * (v i).val r := by
            rw [y.property.2, mul_one]
        _ = (∑ j : Fin (k + 1), x.val i * y.val j) * (v i).val r := by rw [Finset.mul_sum]
        _ = ∑ j : Fin (k + 1), x.val i * y.val j * (v i).val r := Finset.sum_mul _ _ _
    have h2 : (∑ j : Fin (k + 1), y.val j * (v j).val r) =
        ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * (v j).val r := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      calc y.val j * (v j).val r = (∑ i : Fin (k + 1), x.val i) * y.val j * (v j).val r := by
            rw [x.property.2, one_mul]
        _ = (∑ i : Fin (k + 1), x.val i * y.val j) * (v j).val r := by rw [Finset.sum_mul]
        _ = ∑ i : Fin (k + 1), x.val i * y.val j * (v j).val r := Finset.sum_mul _ _ _
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)|
      ≤ ∑ i : Fin (k + 1), |∑ j : Fin (k + 1), x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), |x.val i * y.val j * ((v i).val r - (v j).val r)| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (mul_nonneg (x.property.1 i) (y.property.1 j))]
        have hcoord : |(v i).val r - (v j).val r| ≤ D := by
          have := dist_le_pi_dist (v i).val (v j).val r
          rw [Real.dist_eq] at this
          exact this.trans (hv i j)
        exact mul_le_mul_of_nonneg_left hcoord (mul_nonneg (x.property.1 i) (y.property.1 j))
    _ = D := by
        have : (∑ i : Fin (k + 1), ∑ j : Fin (k + 1), x.val i * y.val j * D) =
            (∑ i : Fin (k + 1), x.val i) * (∑ j : Fin (k + 1), y.val j) * D := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [this, x.property.2, y.property.2, one_mul, one_mul]

private lemma dist_bary_vertex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (a : Fin (k + 1)) :
    dist (bary v) (v a) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq]
  change |(1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r| ≤ _
  have hdiff : (1 / ((k : ℝ) + 1)) * (∑ i : Fin (k + 1), (v i).val r) - (v a).val r =
      (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hsum_va : (∑ i : Fin (k + 1), (v a).val r) = ((k : ℝ) + 1) * (v a).val r := by
      simp
    have herase : (∑ i : Fin (k + 1), ((v i).val r - (v a).val r)) =
        ∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a), sub_self, zero_add]
    rw [← herase, Finset.sum_sub_distrib, hsum_va]
    field_simp
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1))]
  have hcard : (Finset.univ.erase a).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    omega
  calc (1 / ((k : ℝ) + 1)) * |∑ i ∈ Finset.univ.erase a, ((v i).val r - (v a).val r)|
      ≤ (1 / ((k : ℝ) + 1)) * ∑ i ∈ Finset.univ.erase a, |(v i).val r - (v a).val r| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / ((k : ℝ) + 1)) * ∑ _i ∈ Finset.univ.erase a, D := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
        have := dist_le_pi_dist (v i).val (v a).val r
        rw [Real.dist_eq] at this
        exact this.trans (hv i a)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
        ring

private lemma dist_bary_affSimplex_le {k m : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (v : Fin (k + 1) → BarySimplex m) (hv : ∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D)
    (t : BarySimplex k) :
    dist (bary v) (affSimplex v t) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
  have hRHS : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by positivity
  rw [Subtype.dist_eq, dist_pi_le_iff hRHS]
  intro r
  rw [Real.dist_eq, affSimplex_apply]
  have hdiff : (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r =
      ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
    calc (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r
        = (∑ i : Fin (k + 1), t.val i) * (bary v).val r - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [t.property.2, one_mul]
      _ = (∑ i : Fin (k + 1), t.val i * (bary v).val r) - ∑ i : Fin (k + 1), t.val i * (v i).val r := by
          rw [Finset.sum_mul]
      _ = ∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  calc |∑ i : Fin (k + 1), t.val i * ((bary v).val r - (v i).val r)|
      ≤ ∑ i : Fin (k + 1), |t.val i * ((bary v).val r - (v i).val r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (k + 1), t.val i * (((k : ℝ) / ((k : ℝ) + 1)) * D) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (t.property.1 i)]
        have hcoord : |(bary v).val r - (v i).val r| ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D := by
          have := dist_le_pi_dist (bary v).val (v i).val r
          rw [Real.dist_eq] at this
          exact this.trans (dist_bary_vertex_le hD v hv i)
        exact mul_le_mul_of_nonneg_left hcoord (t.property.1 i)
    _ = ((k : ℝ) / ((k : ℝ) + 1)) * D := by
        rw [← Finset.sum_mul, t.property.2, one_mul]

private lemma support_affCone_mem {k m : ℕ} (p : BarySimplex m) (c : AffChain k m)
    {w : Fin (k + 2) → BarySimplex m} (hw : affCone p c w ≠ 0) :
    ∃ w' : Fin (k + 1) → BarySimplex m, c w' ≠ 0 ∧ w = Fin.cons p w' := by
  have hsum : affCone p c = ∑ w' ∈ c.support, Finsupp.single (Fin.cons p w') (c w') := by
    rw [affCone, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun w' _ => by simp
  rw [hsum, Finsupp.finsetSum_apply] at hw
  obtain ⟨w', hw'mem, hw'ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  refine ⟨w', Finsupp.mem_support_iff.mp hw'mem, ?_⟩
  by_contra hne
  exact hw'ne (Finsupp.single_eq_of_ne hne)

private lemma subdiv_support_diam :
    ∀ (k m : ℕ) {D : ℝ}, 0 ≤ D →
      ∀ (v : Fin (k + 1) → BarySimplex m),
        (∀ a b : Fin (k + 1), dist (v a) (v b) ≤ D) →
        ∀ w : Fin (k + 1) → BarySimplex m, subdiv k v w ≠ 0 →
          (∀ c : Fin (k + 1), ∃ t : BarySimplex k, w c = affSimplex v t) ∧
          (∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) * D)
  | 0, m, D, hD, v, _, w, hw => by
    have heq : w = v := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    refine ⟨fun c => ⟨stdVert 0 c, (affSimplex_stdVert_apply w c).symm⟩, fun a b => ?_⟩
    have : a = b := Fin.ext (by omega)
    subst this; simp
  | k + 1, m, D, hD, v, hv, w, hw => by
    simp only [subdiv] at hw
    obtain ⟨w', hw'ne, rfl⟩ := support_affCone_mem (bary v) _ hw
    rw [Finsupp.finsetSum_apply] at hw'ne
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw'ne
    have hsub_ne : subdiv k (v ∘ i.succAbove) w' ≠ 0 := by
      intro h0; exact hi (by simp [h0])
    have hv_i : ∀ a b : Fin (k + 1), dist ((v ∘ i.succAbove) a) ((v ∘ i.succAbove) b) ≤ D :=
      fun a b => hv (i.succAbove a) (i.succAbove b)
    obtain ⟨hconv', hdiam'⟩ := subdiv_support_diam k m hD (v ∘ i.succAbove) hv_i w' hsub_ne
    have hconv_v : ∀ c : Fin (k + 1), ∃ t : BarySimplex (k + 1), w' c = affSimplex v t := by
      intro c
      obtain ⟨t', ht'⟩ := hconv' c
      refine ⟨affSimplex (stdVert (k + 1) ∘ i.succAbove) t', ?_⟩
      rw [ht']
      have hface := simplexFace_affSimplex v i
      unfold simplexFace at hface
      rw [stdSimplex_map_eq_affSimplex] at hface
      exact (congrArg (fun (f : Simplex k (BarySimplex m)) => f t') hface).symm
    have hratio : ((k : ℝ) / ((k : ℝ) + 1)) ≤ (((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + 1)) := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    refine ⟨fun c => ?_, fun a b => ?_⟩
    · cases c using Fin.cases with
      | zero =>
        refine ⟨bary (stdVert (k + 1)), ?_⟩
        rw [Fin.cons_zero, affSimplex_bary]
        congr 1
        funext j; exact (affSimplex_stdVert_apply v j).symm
      | succ c' =>
        rw [Fin.cons_succ]
        exact hconv_v c'
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => simp; positivity
        | succ b' =>
          rw [Fin.cons_zero, Fin.cons_succ]
          obtain ⟨t, ht⟩ := hconv_v b'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          rw [Fin.cons_succ, Fin.cons_zero, dist_comm]
          obtain ⟨t, ht⟩ := hconv_v a'
          rw [ht]
          exact dist_bary_affSimplex_le hD v hv t
        | succ b' =>
          rw [Fin.cons_succ, Fin.cons_succ]
          exact (hdiam' a' b').trans (mul_le_mul_of_nonneg_right hratio hD)

private lemma subdivAffIter_diam (k : ℕ) :
    ∀ r : ℕ, ∀ w : Fin (k + 1) → BarySimplex k,
      ((subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))) w ≠ 0 →
        ∀ a b : Fin (k + 1), dist (w a) (w b) ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by
  intro r
  induction r with
  | zero =>
    intro w hw a b
    have heq : w = stdVert k := by
      by_contra hne
      exact hw (Finsupp.single_eq_of_ne hne)
    subst heq
    simpa using dist_le_one_barySimplex (stdVert k a) (stdVert k b)
  | succ r ih =>
    intro w hw a b
    rw [Function.iterate_succ_apply'] at hw
    set c := (subdivAff k k)^[r] (Finsupp.single (stdVert k) (1 : ℚ))
    have hsum : subdivAff k k c = ∑ v ∈ c.support, c v • subdiv k v := by
      rw [subdivAff, Finsupp.linearCombination_apply, Finsupp.sum]
    rw [hsum, Finsupp.finsetSum_apply] at hw
    obtain ⟨v, hvmem, hvne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hsub_ne : subdiv k v w ≠ 0 := by
      intro h0; exact hvne (by simp [h0])
    have hv_diam := ih v (Finsupp.mem_support_iff.mp hvmem)
    have hD0 : 0 ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ r := by positivity
    have hstep := (subdiv_support_diam k k hD0 v hv_diam w hsub_ne).2 a b
    simpa [pow_succ'] using hstep

/-! ### Part 8: Compactness of `BarySimplex j` and Lebesgue number lemma -/

private lemma isCompact_barySimplex (j : ℕ) :
    IsCompact (Set.univ : Set (BarySimplex j)) := by
  have hsub : _root_.stdSimplex ℝ (Fin (j + 1)) ⊆ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    refine ⟨hx.1 i, ?_⟩
    calc x i ≤ ∑ r : Fin (j + 1), x r := Finset.single_le_sum (fun r _ => hx.1 r) (Finset.mem_univ i)
      _ = 1 := hx.2
  have hclosed : IsClosed (_root_.stdSimplex ℝ (Fin (j + 1))) := by
    have heq : _root_.stdSimplex ℝ (Fin (j + 1)) =
        (⋂ i : Fin (j + 1), {x : Fin (j + 1) → ℝ | 0 ≤ x i}) ∩
        {x : Fin (j + 1) → ℝ | ∑ i : Fin (j + 1), x i = 1} := by
      ext x; simp [_root_.stdSimplex]
    rw [heq]
    refine IsClosed.inter ?_ ?_
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
  have hcomp_box : IsCompact (Set.pi Set.univ (fun _ : Fin (j + 1) => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have : CompactSpace (BarySimplex j) :=
    isCompact_iff_compactSpace.mp (hcomp_box.of_isClosed_subset hclosed hsub)
  exact isCompact_univ

private lemma exists_lebesgue_two_open {E : Type} [TopologicalSpace E]
    {Y U V : Set E} (hU : IsOpen U) (hV : IsOpen V) (hYUV : Y ⊆ U ∪ V)
    {j : ℕ} (s : Simplex j E) (hsY : ∀ x, s x ∈ Y) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (w : Fin (j + 1) → BarySimplex j),
        (∀ a b : Fin (j + 1), dist (w a) (w b) < δ) →
        (∀ x : BarySimplex j, s (affSimplex w x) ∈ U) ∨
        (∀ x : BarySimplex j, s (affSimplex w x) ∈ V) := by
  let cov : Bool → Set (BarySimplex j) := fun b => if b then s ⁻¹' U else s ⁻¹' V
  have hopen : ∀ b : Bool, IsOpen (cov b) := by
    intro b; cases b <;> simp [cov]
    · exact hV.preimage s.continuous
    · exact hU.preimage s.continuous
  have hcover : (Set.univ : Set (BarySimplex j)) ⊆ ⋃ b : Bool, cov b := by
    intro x _
    rcases hYUV (hsY x) with hxU | hxV
    · exact Set.mem_iUnion.mpr ⟨true, hxU⟩
    · exact Set.mem_iUnion.mpr ⟨false, hxV⟩
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformity_basis_dist.lebesgue_number_lemma
    (isCompact_barySimplex j) hopen hcover
  refine ⟨δ, hδpos, fun w hw => ?_⟩
  let x₀ : BarySimplex j := affSimplex w (stdVert j 0)
  obtain ⟨b, hb⟩ := hδ x₀ (Set.mem_univ x₀)
  have hball : ∀ x : BarySimplex j, dist x₀ (affSimplex w x) < δ := by
    intro x
    let D := Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
    have hD_lt : D < δ := by
      rw [Finset.sup'_lt_iff]
      intro p _
      exact hw p.1 p.2
    have hD_nonneg : 0 ≤ D := le_trans dist_nonneg
      (Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ ((0 : Fin (j + 1)), (0 : Fin (j + 1)))))
    have hv : ∀ a c : Fin (j + 1), dist (w a) (w c) ≤ D := fun a c =>
      Finset.le_sup' (f := fun p : Fin (j + 1) × Fin (j + 1) => dist (w p.1) (w p.2))
        (Finset.mem_univ (a, c))
    exact lt_of_le_of_lt (dist_affSimplex_le hD_nonneg w hv (stdVert j 0) x) hD_lt
  cases b
  · right
    intro x
    exact hb (hball x)
  · left
    intro x
    exact hb (hball x)

/-! ### Main theorem -/

private lemma main_proof : OMA.R_wp_hodge_conjecture_R2_H3_R3.H2 := by
  intro E _ Y U V hU hV hYUV j a haY haCyc
  classical
  -- Obtain a positive Lebesgue number δ for each simplex in `a.support`
  have hex : ∀ s ∈ a.support,
      ∃ δ : ℝ, 0 < δ ∧
        ∀ (w : Fin (j + 1) → BarySimplex j),
          (∀ p q : Fin (j + 1), dist (w p) (w q) < δ) →
          (∀ x : BarySimplex j, s (affSimplex w x) ∈ U) ∨
          (∀ x : BarySimplex j, s (affSimplex w x) ∈ V) := fun s hs =>
    exists_lebesgue_two_open hU hV hYUV s (haY s (Finsupp.mem_support_iff.mp hs))
  choose δf hδpos hδsmall using hex
  -- Uniform positive lower bound δ across the finite support of `a`
  let δ : ℝ :=
    if hne : a.support.Nonempty then
      a.support.attach.inf' (Finset.attach_nonempty_iff.mpr hne) (fun s => δf s.1 s.2)
    else 1
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    split_ifs with hne
    · rw [Finset.lt_inf'_iff]
      intro s _
      exact hδpos s.1 s.2
    · exact one_pos
  have hδ_le : ∀ (s : Simplex j E) (hs : s ∈ a.support), δ ≤ δf s hs := by
    intro s hs
    have hne : a.support.Nonempty := ⟨s, hs⟩
    dsimp only [δ]
    rw [dif_pos hne]
    exact Finset.inf'_le (f := fun x : {x // x ∈ a.support} => δf x.1 x.2) (Finset.mem_attach _ ⟨s, hs⟩)
  -- Choose iteration count r with `(j / (j + 1))^r < δ`
  have hq_nonneg : (0 : ℝ) ≤ (j : ℝ) / ((j : ℝ) + 1) := by positivity
  have hq_lt_one : (j : ℝ) / ((j : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have htend : Filter.Tendsto (fun r : ℕ => ((j : ℝ) / ((j : ℝ) + 1)) ^ r) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq_lt_one
  obtain ⟨r, hr⟩ := (Metric.tendsto_atTop.mp htend δ hδ_pos)
  have hpow_lt : ((j : ℝ) / ((j : ℝ) + 1)) ^ r < δ := by
    have h := hr r le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hq_nonneg r)] at h
    exact h
  -- Set u = subdivChain^[r] a and extract b from telescoping homotopy
  refine ⟨(subdivChain j)^[r] a, chainIn_subdivIter r haY, isCycle_subdivIter r haCyc, ?_,
    exists_homotopy_subdivIter r haY haCyc⟩
  -- Verify every simplex in the support of `u` maps into U or into V
  intro σ hσ
  have ha_eq : a = ∑ s ∈ a.support, a s • Finsupp.single s (1 : ℚ) := by
    conv_lhs => rw [← Finsupp.sum_single a]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun s _ => by simp
  have hu_eq : (subdivChain j)^[r] a =
      ∑ s ∈ a.support, a s • ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) := by
    have hlin : ∀ m : ℕ, ∀ (f : Simplex j E → Chain j E),
        (subdivChain j)^[m] (∑ s ∈ a.support, a s • f s) =
          ∑ s ∈ a.support, a s • (subdivChain j)^[m] (f s) := by
      intro m f
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Function.iterate_succ_apply', ihm, map_sum]
        refine Finset.sum_congr rfl fun s _ => by
          rw [map_smul, Function.iterate_succ_apply']
    conv_lhs => rw [ha_eq]
    exact hlin r (fun s => Finsupp.single s (1 : ℚ))
  rw [hu_eq, Finsupp.finsetSum_apply] at hσ
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hσ
  have hiter_ne : ((subdivChain j)^[r] (Finsupp.single s (1 : ℚ))) σ ≠ 0 := by
    intro h0; exact hsne (by simp [h0])
  rw [subdivIter_single] at hiter_ne
  set c := (subdivAff j j)^[r] (Finsupp.single (stdVert j) (1 : ℚ))
  have hpush_eq : pushChain s (evalAff c) =
      ∑ w ∈ c.support, Finsupp.single (s.comp (affSimplex w)) (c w) := by
    have heval : evalAff c = ∑ w ∈ c.support, Finsupp.single (affSimplex w) (c w) := by
      rw [evalAff, Finsupp.linearCombination_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w _ => by simp
    rw [heval, map_sum]
    refine Finset.sum_congr rfl fun w _ => pushChain_single s (affSimplex w) (c w)
  rw [hpush_eq, Finsupp.finsetSum_apply] at hiter_ne
  obtain ⟨w, hwmem, hwne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hiter_ne
  have hσ_eq : σ = s.comp (affSimplex w) := by
    by_contra hne
    exact hwne (Finsupp.single_eq_of_ne hne)
  subst hσ_eq
  have hw_diam : ∀ p q : Fin (j + 1), dist (w p) (w q) < δf s hs := fun p q =>
    lt_of_le_of_lt (subdivAffIter_diam j r w (Finsupp.mem_support_iff.mp hwmem) p q)
      (lt_of_lt_of_le hpow_lt (hδ_le s hs))
  exact hδsmall s hs w hw_diam

end

end OMA.P_wp_hodge_conjecture_R2_H3_R3_H2

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R2_H3_R3.H2 :=
  OMA.P_wp_hodge_conjecture_R2_H3_R3_H2.main_proof
