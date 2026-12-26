import OMAStatements.S_cdcl_no_restarts_vs_resolution
import Mathlib

namespace OMA.S_cdcl_no_restarts_vs_resolution

/-! ### Part 1: Resolution Rule Soundness & General/Pool Soundness -/

lemma satClause_resolveOn {α : Assign} {x : ℕ} {C₁ C₂ : Clause}
    (h1 : satClause α C₁) (h2 : satClause α C₂) :
    satClause α (resolveOn x C₁ C₂) := by
  cases hx : α x with
  | false =>
    rcases h1 with ⟨l, hl, hsat⟩
    refine ⟨l, ?_, hsat⟩
    unfold resolveOn
    refine Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨?_, hl⟩)
    rintro rfl
    simp [evalLit, hx] at hsat
  | true =>
    rcases h2 with ⟨l, hl, hsat⟩
    refine ⟨l, ?_, hsat⟩
    unfold resolveOn
    refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨?_, hl⟩)
    rintro rfl
    simp [evalLit, hx] at hsat

lemma not_satClause_empty (α : Assign) : ¬ satClause α ∅ := by
  rintro ⟨l, hl, _⟩
  exact Finset.notMem_empty l hl

lemma resProof_sound {F : CNF} {steps : List Clause} (hp : IsResProof F steps)
    {α : Assign} (hsat : satCNF α F) :
    ∀ i (hi : i < steps.length), satClause α steps[i] := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rcases hp i hi with hmem | ⟨j, k, hj, hk, x, _, _, heq⟩
    · exact hsat _ hmem
    · rw [heq]
      exact satClause_resolveOn (ih j hj (lt_trans hj hi)) (ih k hk (lt_trans hk hi))

lemma resRefutation_sound {F : CNF} {steps : List Clause} (hr : IsResRefutation F steps) :
    ∀ α, ¬ satCNF α F := by
  intro α hsat
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hr.2
  have hs := resProof_sound hr.1 hsat i hi
  rw [heq] at hs
  exact not_satClause_empty α hs

lemma poolValid_sound {F : CNF} {seen : Finset ℕ} {pool poolOut : Finset Clause} {T : ResTree}
    (hv : PoolValid F seen pool T poolOut) {α : Assign} (hsat : satCNF α F)
    (hpool : ∀ C ∈ pool, satClause α C) :
    satClause α T.clause ∧ ∀ C ∈ poolOut, satClause α C := by
  induction hv with
  | axiomLeaf hmem =>
    refine ⟨hsat _ hmem, ?_⟩
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact hsat _ hmem
    · exact hpool C hC'
  | lemmaLeaf hmem =>
    exact ⟨hpool _ hmem, hpool⟩
  | @resolveNode _ _ _ _ x _ _ _ _ _ _ _ ih1 ih2 =>
    obtain ⟨h1, hp1⟩ := ih1 hpool
    obtain ⟨h2, hp2⟩ := ih2 hp1
    have hr := satClause_resolveOn (x := x) h1 h2
    refine ⟨hr, ?_⟩
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC'
    · exact hr
    · exact hp2 C hC'

lemma poolRefutation_sound {F : CNF} {T : ResTree} (hr : IsPoolRefutation F T) :
    ∀ α, ¬ satCNF α F := by
  intro α hsat
  rcases hr with ⟨hempty, poolOut, hv⟩
  have ⟨hc, _⟩ := poolValid_sound hv hsat (by simp)
  rw [hempty] at hc
  exact not_satClause_empty α hc

/-! ### Part 2: Exact Linear-Size Simulation (`Pool Resolution ≤ General DAG Resolution`) -/

lemma isResProof_append_axiom {F : CNF} {steps : List Clause} {C : Clause}
    (hp : IsResProof F steps) (hC : C ∈ F) :
    IsResProof F (steps ++ [C]) := by
  intro i hi
  by_cases hlt : i < steps.length
  · rw [List.getElem_append_left hlt]
    rcases hp i hlt with hm | ⟨j, k, hj, hk, x, hx1, hx2, heq⟩
    · left; exact hm
    · right
      refine ⟨j, k, hj, hk, x, ?_, ?_, ?_⟩
      · rwa [List.getElem_append_left (lt_trans hj hlt)]
      · rwa [List.getElem_append_left (lt_trans hk hlt)]
      · rwa [List.getElem_append_left (lt_trans hj hlt),
             List.getElem_append_left (lt_trans hk hlt)]
  · have hi_eq : i = steps.length := by simp at hi; omega
    subst hi_eq
    left
    simp [hC]

lemma isResProof_append_resolve {F : CNF} {steps : List Clause} {C₁ C₂ : Clause} {x : ℕ}
    (hp : IsResProof F steps) (h1 : C₁ ∈ steps) (h2 : C₂ ∈ steps)
    (hx1 : (x, true) ∈ C₁) (hx2 : (x, false) ∈ C₂) :
    IsResProof F (steps ++ [resolveOn x C₁ C₂]) := by
  intro i hi
  by_cases hlt : i < steps.length
  · rw [List.getElem_append_left hlt]
    rcases hp i hlt with hm | ⟨j, k, hj, hk, y, hy1, hy2, heq⟩
    · left; exact hm
    · right
      refine ⟨j, k, hj, hk, y, ?_, ?_, ?_⟩
      · rwa [List.getElem_append_left (lt_trans hj hlt)]
      · rwa [List.getElem_append_left (lt_trans hk hlt)]
      · rwa [List.getElem_append_left (lt_trans hj hlt),
             List.getElem_append_left (lt_trans hk hlt)]
  · have hi_eq : i = steps.length := by simp at hi; omega
    subst hi_eq
    right
    obtain ⟨j, hj, hjeq⟩ := List.mem_iff_getElem.mp h1
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp h2
    refine ⟨j, k, hj, hk, x, ?_, ?_, ?_⟩
    · rw [List.getElem_append_left hj, hjeq]; exact hx1
    · rw [List.getElem_append_left hk, hkeq]; exact hx2
    · simp [List.getElem_append_left hj, List.getElem_append_left hk, hjeq, hkeq]

lemma poolValid_to_resProof {F : CNF} {seen : Finset ℕ} {pool poolOut : Finset Clause} {T : ResTree}
    (hv : PoolValid F seen pool T poolOut) :
    ∀ steps, IsResProof F steps → (∀ C ∈ pool, C ∈ steps) →
      ∃ steps', IsResProof F steps' ∧
        (∀ C ∈ steps, C ∈ steps') ∧
        T.clause ∈ steps' ∧
        (∀ C ∈ poolOut, C ∈ steps') ∧
        steps'.length ≤ steps.length + T.size := by
  induction hv with
  | @axiomLeaf seen pool C hC =>
    intro steps hp hpool
    refine ⟨steps ++ [C], isResProof_append_axiom hp hC, ?_, ?_, ?_, ?_⟩
    · intro D hD; exact List.mem_append_left _ hD
    · simp [ResTree.clause]
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hD'
      · simp
      · exact List.mem_append_left _ (hpool D hD')
    · simp [ResTree.size]
  | @lemmaLeaf seen pool C hC =>
    intro steps hp hpool
    refine ⟨steps, hp, fun _ h => h, hpool C hC, hpool, ?_⟩
    simp [ResTree.size]
  | @resolveNode seen pool pool₁ pool₂ x l r hnot hl hr hx1 hx2 ih1 ih2 =>
    intro steps hp hpool
    obtain ⟨steps₁, hp₁, hsub₁, hl_mem, hpool₁, hlen₁⟩ := ih1 steps hp hpool
    obtain ⟨steps₂, hp₂, hsub₂, hr_mem, hpool₂, hlen₂⟩ := ih2 steps₁ hp₁ hpool₁
    have hl_in2 : l.clause ∈ steps₂ := hsub₂ _ hl_mem
    let R := resolveOn x l.clause r.clause
    refine ⟨steps₂ ++ [R], isResProof_append_resolve hp₂ hl_in2 hr_mem hx1 hx2, ?_, ?_, ?_, ?_⟩
    · intro D hD; exact List.mem_append_left _ (hsub₂ _ (hsub₁ _ hD))
    · simp [ResTree.clause, R]
    · intro D hD
      rcases Finset.mem_insert.mp hD with rfl | hD'
      · simp [R]
      · exact List.mem_append_left _ (hpool₂ D hD')
    · simp only [List.length_append, List.length_singleton, ResTree.size]
      omega

lemma part2_pool_to_res :
    ∀ F T, IsPoolRefutation F T →
      ∃ steps, IsResRefutation F steps ∧ steps.length ≤ T.size := by
  intro F T ⟨hempty, poolOut, hv⟩
  obtain ⟨steps, hp, _, hmem, _, hlen⟩ := poolValid_to_resProof hv [] (by intro i hi; simp at hi) (by simp)
  rw [hempty] at hmem
  simp at hlen
  exact ⟨steps, ⟨hp, hmem⟩, hlen⟩

/-! ### Part 3: Exact Size-Preserving Embedding (`Regular Tree ≤ Pool Resolution`) -/

lemma regTreeValid_to_poolValid {F : CNF} {seen : Finset ℕ} {T : ResTree}
    (hv : T.IsRegTreeValid F seen) :
    ∀ pool, ∃ poolOut, PoolValid F seen pool T poolOut := by
  induction T generalizing seen with
  | leaf C =>
    intro pool
    exact ⟨insert C pool, PoolValid.axiomLeaf hv⟩
  | node x l r ihl ihr =>
    intro pool
    rcases hv with ⟨hnot, hx1, hx2, hvl, hvr⟩
    obtain ⟨pool₁, hpl⟩ := ihl hvl pool
    obtain ⟨pool₂, hpr⟩ := ihr hvr pool₁
    exact ⟨insert (resolveOn x l.clause r.clause) pool₂,
      PoolValid.resolveNode hnot hpl hpr hx1 hx2⟩

lemma part3_regTree_to_pool :
    ∀ F T, T.IsRegTreeValid F ∅ → T.clause = ∅ → IsPoolRefutation F T := by
  intro F T hv hempty
  exact ⟨hempty, regTreeValid_to_poolValid hv ∅⟩

/-! ### Part 4: Universal Semantic Completeness of Regular Tree, Pool, and General Resolution -/

/-- Restrict a CNF `F` by assigning variable `v` to Boolean `b`:
remove clauses satisfied by `(v, b)` and erase `(v, !b)` from all remaining clauses. -/
def restrictCNF (v : ℕ) (b : Bool) (F : CNF) : CNF :=
  (F.filter (fun C => (v, b) ∉ C)).image (fun C => C.erase (v, !b))

lemma varsBelow_restrict {n : ℕ} {F : CNF} (hvb : VarsBelow (n + 1) F) (b : Bool) :
    VarsBelow n (restrictCNF n b F) := by
  intro C hC l hl
  unfold restrictCNF at hC
  rcases Finset.mem_image.mp hC with ⟨C₀, hC₀, rfl⟩
  have hC₀F : C₀ ∈ F := (Finset.mem_filter.mp hC₀).1
  have hnot_b : (n, b) ∉ C₀ := (Finset.mem_filter.mp hC₀).2
  have hl_ne : l ≠ (n, !b) := (Finset.mem_erase.mp hl).1
  have hl_C₀ : l ∈ C₀ := (Finset.mem_erase.mp hl).2
  have hlt : l.1 < n + 1 := hvb C₀ hC₀F l hl_C₀
  have hne_n : l.1 ≠ n := by
    intro heq
    rcases l with ⟨lv, lp⟩
    dsimp only at heq
    subst heq
    cases lp <;> cases b
    · exact hnot_b hl_C₀
    · exact hl_ne rfl
    · exact hl_ne rfl
    · exact hnot_b hl_C₀
  omega

lemma unsat_restrict {n : ℕ} {F : CNF} (hunsat : ∀ α, ¬ satCNF α F) (b : Bool) :
    ∀ α, ¬ satCNF α (restrictCNF n b F) := by
  intro α hsat
  let β : Assign := fun k => if k = n then b else α k
  apply hunsat β
  intro C hC
  by_cases hmem : (n, b) ∈ C
  · refine ⟨(n, b), hmem, ?_⟩
    simp [evalLit, β]
  · have hC' : C.erase (n, !b) ∈ restrictCNF n b F := by
      unfold restrictCNF
      exact Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hmem⟩, rfl⟩
    obtain ⟨l, hl, hl_sat⟩ := hsat _ hC'
    have hl_ne : l ≠ (n, !b) := (Finset.mem_erase.mp hl).1
    have hl_C : l ∈ C := (Finset.mem_erase.mp hl).2
    refine ⟨l, hl_C, ?_⟩
    rcases l with ⟨lv, lp⟩
    by_cases hln : lv = n
    · subst hln
      cases lp <;> cases b
      · exact absurd hl_C hmem
      · exact absurd rfl hl_ne
      · exact absurd rfl hl_ne
      · exact absurd hl_C hmem
    · simp [evalLit, β, hln] at hl_sat ⊢
      exact hl_sat

/-- All pivot variables appearing in a `ResTree` are `< n`. -/
def ResTree.pivotsBelow (n : ℕ) : ResTree → Prop
  | .leaf _ => True
  | .node x l r => x < n ∧ l.pivotsBelow n ∧ r.pivotsBelow n

lemma lift_regTree_from_restrict {n : ℕ} {F : CNF} {b : Bool} {seen : Finset ℕ} {T : ResTree}
    (hseen : ∀ x ∈ seen, x < n)
    (hpiv : T.pivotsBelow n)
    (hv : T.IsRegTreeValid (restrictCNF n b F) seen) :
    ∃ T' : ResTree,
      T'.IsRegTreeValid F seen ∧
      T'.pivotsBelow n ∧
      (T'.clause = T.clause ∨ T'.clause = insert (n, !b) T.clause) := by
  induction T generalizing seen with
  | leaf C =>
    unfold ResTree.IsRegTreeValid at hv
    unfold restrictCNF at hv
    rcases Finset.mem_image.mp hv with ⟨C₀, hC₀, hEq⟩
    have hC₀F : C₀ ∈ F := (Finset.mem_filter.mp hC₀).1
    refine ⟨.leaf C₀, hC₀F, trivial, ?_⟩
    simp only [ResTree.clause]
    by_cases hnb : (n, !b) ∈ C₀
    · right
      rw [← hEq, Finset.insert_erase hnb]
    · left
      rw [← hEq, Finset.erase_eq_of_notMem hnb]
  | node x l r ihl ihr =>
    rcases hv with ⟨hnot, hx1, hx2, hvl, hvr⟩
    rcases hpiv with ⟨hx_lt, hpl, hpr⟩
    have hseen' : ∀ y ∈ insert x seen, y < n := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hx_lt
      · exact hseen y hy'
    obtain ⟨l', hvl', hpl', hcl⟩ := ihl hseen' hpl hvl
    obtain ⟨r', hvr', hpr', hcr⟩ := ihr hseen' hpr hvr
    have hx_ne_n : x ≠ n := Nat.ne_of_lt hx_lt
    have hpair1 : (x, true) ≠ (n, !b) := fun h => hx_ne_n (congrArg Prod.fst h)
    have hpair2 : (x, false) ≠ (n, !b) := fun h => hx_ne_n (congrArg Prod.fst h)
    have hx1' : (x, true) ∈ l'.clause := by
      rcases hcl with hcl | hcl <;> rw [hcl]
      · exact hx1
      · exact Finset.mem_insert_of_mem hx1
    have hx2' : (x, false) ∈ r'.clause := by
      rcases hcr with hcr | hcr <;> rw [hcr]
      · exact hx2
      · exact Finset.mem_insert_of_mem hx2
    refine ⟨.node x l' r', ⟨hnot, hx1', hx2', hvl', hvr'⟩, ⟨hx_lt, hpl', hpr'⟩, ?_⟩
    simp only [ResTree.clause, resolveOn]
    rcases hcl with hcl | hcl <;> rcases hcr with hcr | hcr <;> rw [hcl, hcr]
    · left; rfl
    · right
      ext a
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, rfl | h2⟩)
        · right; left; exact ⟨h1, h2⟩
        · left; rfl
        · right; right; exact ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · right; exact ⟨hpair2.symm, Or.inl rfl⟩
        · left; exact ⟨h1, h2⟩
        · right; exact ⟨h1, Or.inr h2⟩
    · right
      ext a
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro (⟨h1, rfl | h2⟩ | ⟨h1, h2⟩)
        · left; rfl
        · right; left; exact ⟨h1, h2⟩
        · right; right; exact ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨hpair1.symm, Or.inl rfl⟩
        · left; exact ⟨h1, Or.inr h2⟩
        · right; exact ⟨h1, h2⟩
    · right
      ext a
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
      constructor
      · rintro (⟨h1, rfl | h2⟩ | ⟨h1, rfl | h2⟩)
        · left; rfl
        · right; left; exact ⟨h1, h2⟩
        · left; rfl
        · right; right; exact ⟨h1, h2⟩
      · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; exact ⟨hpair1.symm, Or.inl rfl⟩
        · left; exact ⟨h1, Or.inr h2⟩
        · right; exact ⟨h1, Or.inr h2⟩

lemma regTreeValid_insert_fresh {F : CNF} {n : ℕ} {seen : Finset ℕ} {T : ResTree}
    (hpiv : T.pivotsBelow n) (hv : T.IsRegTreeValid F seen) :
    T.IsRegTreeValid F (insert n seen) := by
  induction T generalizing seen with
  | leaf C => exact hv
  | node x l r ihl ihr =>
    rcases hv with ⟨hnot, hx1, hx2, hvl, hvr⟩
    rcases hpiv with ⟨hx_lt, hpl, hpr⟩
    have hnot' : x ∉ insert n seen := by
      intro hmem
      rcases Finset.mem_insert.mp hmem with rfl | hmem'
      · exact Nat.lt_irrefl _ hx_lt
      · exact hnot hmem'
    have hswap : insert x (insert n seen) = insert n (insert x seen) := Finset.insert_comm x n seen
    refine ⟨hnot', hx1, hx2, ?_, ?_⟩
    · rw [hswap]; exact ihl hpl hvl
    · rw [hswap]; exact ihr hpr hvr

lemma regTree_complete :
    ∀ (n : ℕ) (F : CNF), VarsBelow n F → (∀ α, ¬ satCNF α F) →
      ∃ T : ResTree, T.IsRegTreeValid F ∅ ∧ T.pivotsBelow n ∧ T.clause = ∅ := by
  intro n
  induction n with
  | zero =>
    intro F hvb hunsat
    have hempty_in : ∅ ∈ F := by
      by_contra hnot
      apply hunsat (fun _ => false)
      intro C hC
      have hC_ne : C ≠ ∅ := fun h => hnot (h ▸ hC)
      obtain ⟨l, hl⟩ := Finset.nonempty_iff_ne_empty.mpr hC_ne
      exact absurd (hvb C hC l hl) (Nat.not_lt_zero _)
    exact ⟨.leaf ∅, hempty_in, trivial, rfl⟩
  | succ n ih =>
    intro F hvb hunsat
    obtain ⟨T1, hv1, hp1, hc1⟩ := ih (restrictCNF n true F) (varsBelow_restrict hvb true)
      (unsat_restrict hunsat true)
    obtain ⟨T0, hv0, hp0, hc0⟩ := ih (restrictCNF n false F) (varsBelow_restrict hvb false)
      (unsat_restrict hunsat false)
    obtain ⟨T1', hv1', hp1', hc1'⟩ := lift_regTree_from_restrict (by simp) hp1 hv1
    obtain ⟨T0', hv0', hp0', hc0'⟩ := lift_regTree_from_restrict (by simp) hp0 hv0
    rw [hc1] at hc1'
    rw [hc0] at hc0'
    have hpb_mono : ∀ {T : ResTree}, T.pivotsBelow n → T.pivotsBelow (n + 1) := by
      intro T
      induction T with
      | leaf _ => intro _; trivial
      | node x l r ihl ihr =>
        rintro ⟨hx, hpl, hpr⟩
        exact ⟨Nat.lt_succ_of_lt hx, ihl hpl, ihr hpr⟩
    rcases hc1' with hc1_emp | hc1_unit
    · exact ⟨T1', hv1', hpb_mono hp1', hc1_emp⟩
    · rcases hc0' with hc0_emp | hc0_unit
      · exact ⟨T0', hv0', hpb_mono hp0', hc0_emp⟩
      · simp only [Bool.not_true, Bool.not_false] at hc1_unit hc0_unit
        refine ⟨.node n T0' T1', ?_, ⟨Nat.lt_succ_self n, hpb_mono hp0', hpb_mono hp1'⟩, ?_⟩
        · refine ⟨by simp, ?_, ?_,
            regTreeValid_insert_fresh hp0' hv0',
            regTreeValid_insert_fresh hp1' hv1'⟩
          · rw [hc0_unit]; simp
          · rw [hc1_unit]; simp
        · simp [ResTree.clause, resolveOn, hc0_unit, hc1_unit]

lemma part4_completeness :
    ∀ (n : ℕ) (F : CNF), VarsBelow n F → (∀ α, ¬ satCNF α F) →
      ∃ T, T.IsRegTreeValid F ∅ ∧ T.clause = ∅ ∧ IsPoolRefutation F T ∧
        ∃ steps, IsResRefutation F steps ∧ steps.length ≤ T.size := by
  intro n F hvb hunsat
  obtain ⟨T, hv, _, hempty⟩ := regTree_complete n F hvb hunsat
  have hpool := part3_regTree_to_pool F T hv hempty
  obtain ⟨steps, hres, hlen⟩ := part2_pool_to_res F T hpool
  exact ⟨T, hv, hempty, hpool, steps, hres, hlen⟩

/-! ### Part 5: Linear-Size Pool Resolution with Lemma Reuse on `diamondCNF n` -/

lemma diamond_mem_x0 (n : ℕ) : ({(0, true)} : Clause) ∈ diamondCNF n := by
  unfold diamondCNF; simp

lemma diamond_mem_y0 (n : ℕ) : ({(1, true)} : Clause) ∈ diamondCNF n := by
  unfold diamondCNF; simp

lemma diamond_mem_notxn (n : ℕ) : ({(2 * n, false)} : Clause) ∈ diamondCNF n := by
  unfold diamondCNF; simp

lemma diamond_mem_impX {n i : ℕ} (hi : i < n) :
    ({(2 * i, false), (2 * i + 1, false), (2 * (i + 1), true)} : Clause) ∈ diamondCNF n := by
  unfold diamondCNF
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩)
  simp

lemma diamond_mem_impY {n i : ℕ} (hi : i < n) :
    ({(2 * i, false), (2 * i + 1, false), (2 * (i + 1) + 1, true)} : Clause) ∈ diamondCNF n := by
  unfold diamondCNF
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩)
  simp

def diamondPairTree (n : ℕ) : (k : ℕ) → k < n → ResTree
  | k, hk =>
    if hlast : k + 1 = n then
      .node (2 * n)
        (.leaf {(2 * k, false), (2 * k + 1, false), (2 * (k + 1), true)})
        (.leaf {(2 * n, false)})
    else
      have hk1 : k + 1 < n := by omega
      .node (2 * (k + 1))
        (.leaf {(2 * k, false), (2 * k + 1, false), (2 * (k + 1), true)})
        (.node (2 * (k + 1) + 1)
          (.leaf {(2 * k, false), (2 * k + 1, false), (2 * (k + 1) + 1, true)})
          (diamondPairTree n (k + 1) hk1))
termination_by k _ => n - k

def diamondRefTree : (n : ℕ) → ResTree
  | 0 => .node 0 (.leaf {(0, true)}) (.leaf {(0, false)})
  | n + 1 =>
    .node 0
      (.leaf {(0, true)})
      (.node 1
        (.leaf {(1, true)})
        (diamondPairTree (n + 1) 0 (Nat.zero_lt_succ n)))

lemma diamondPairTree_spec (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n),
      (diamondPairTree n k hk).clause = {(2 * k, false), (2 * k + 1, false)} ∧
      (diamondPairTree n k hk).size ≤ 4 * (n - k) - 1 ∧
      ∀ seen : Finset ℕ, (∀ x ∈ seen, x < 2 * (k + 1)) →
        (diamondPairTree n k hk).IsRegTreeValid (diamondCNF n) seen := by
  intro k hk
  induction hd : n - k generalizing k with
  | zero => omega
  | succ d ih =>
    unfold diamondPairTree
    split_ifs with hlast
    · have hkn : k + 1 = n := hlast
      refine ⟨?_, ?_, ?_⟩
      · simp only [ResTree.clause, resolveOn, hkn]
        ext l
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl⟩)
          · left; rfl
          · right; rfl
          · exact absurd rfl hne
          · exact absurd rfl hne
        · rintro (rfl | rfl)
          · left; refine ⟨?_, Or.inl rfl⟩
            intro h; have := congrArg Prod.fst h; omega
          · left; refine ⟨?_, Or.inr (Or.inl rfl)⟩
            intro h; have := congrArg Prod.fst h; omega
      · simp [ResTree.size]; omega
      · intro seen hseen
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro hmem; have := hseen _ hmem; omega
        · simp [ResTree.clause, hkn]
        · simp [ResTree.clause]
        · exact diamond_mem_impX hk
        · exact diamond_mem_notxn n
    · have hk1 : k + 1 < n := by omega
      have hd1 : n - (k + 1) = d := by omega
      obtain ⟨hclause, hsize, hreg⟩ := ih (k + 1) hk1 hd1
      refine ⟨?_, ?_, ?_⟩
      · simp only [ResTree.clause, resolveOn, hclause]
        ext l
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (⟨hne1, rfl | rfl | rfl⟩ | ⟨hne1, ⟨hne2, rfl | rfl | rfl⟩ | ⟨hne2, rfl | rfl⟩⟩)
          · left; rfl
          · right; rfl
          · exact absurd rfl hne1
          · left; rfl
          · right; rfl
          · exact absurd rfl hne2
          · exact absurd rfl hne1
          · exact absurd rfl hne2
        · rintro (rfl | rfl)
          · left; refine ⟨?_, Or.inl rfl⟩
            intro h; have := congrArg Prod.fst h; omega
          · left; refine ⟨?_, Or.inr (Or.inl rfl)⟩
            intro h; have := congrArg Prod.fst h; omega
      · simp only [ResTree.size]
        omega
      · intro seen hseen
        have hnot1 : 2 * (k + 1) ∉ seen := fun hm => by have := hseen _ hm; omega
        have hnot2 : 2 * (k + 1) + 1 ∉ insert (2 * (k + 1)) seen := by
          intro hm
          rcases Finset.mem_insert.mp hm with heq | hm'
          · omega
          · have := hseen _ hm'; omega
        have hseen_inner : ∀ x ∈ insert (2 * (k + 1) + 1) (insert (2 * (k + 1)) seen),
            x < 2 * (k + 1 + 1) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · rcases Finset.mem_insert.mp hx' with rfl | hx''
            · omega
            · have := hseen _ hx''; omega
        have hinner_clause :
            (ResTree.node (2 * (k + 1) + 1)
              (ResTree.leaf {(2 * k, false), (2 * k + 1, false), (2 * (k + 1) + 1, true)})
              (diamondPairTree n (k + 1) hk1)).clause =
            {(2 * k, false), (2 * k + 1, false), (2 * (k + 1), false)} := by
          simp only [ResTree.clause, resolveOn, hclause]
          ext l
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨hne, rfl | rfl | rfl⟩ | ⟨hne, rfl | rfl⟩)
            · left; rfl
            · right; left; rfl
            · exact absurd rfl hne
            · right; right; rfl
            · exact absurd rfl hne
          · rintro (rfl | rfl | rfl)
            · left; refine ⟨?_, Or.inl rfl⟩
              intro h; have := congrArg Prod.fst h; omega
            · left; refine ⟨?_, Or.inr (Or.inl rfl)⟩
              intro h; have := congrArg Prod.fst h; omega
            · right; refine ⟨?_, Or.inl rfl⟩
              intro h; have := congrArg Prod.fst h; omega
        refine ⟨hnot1, ?_, ?_, diamond_mem_impX hk, ?_⟩
        · simp [ResTree.clause]
        · rw [hinner_clause]; simp
        · refine ⟨hnot2, ?_, ?_, diamond_mem_impY hk, hreg _ hseen_inner⟩
          · simp [ResTree.clause]
          · rw [hclause]; simp

lemma part5_diamond :
    ∀ n : ℕ, ∃ T, IsPoolRefutation (diamondCNF n) T ∧ T.size ≤ 8 * n + 3 := by
  intro n
  cases n with
  | zero =>
    refine ⟨diamondRefTree 0, ?_, by simp [diamondRefTree, ResTree.size]⟩
    refine part3_regTree_to_pool _ _ ?_ ?_
    · refine ⟨by simp, by simp [ResTree.clause], by simp [ResTree.clause],
        diamond_mem_x0 0, diamond_mem_notxn 0⟩
    · simp [diamondRefTree, ResTree.clause, resolveOn]
  | succ n =>
    obtain ⟨hclause, hsize, hreg⟩ := diamondPairTree_spec (n + 1) 0 (Nat.zero_lt_succ n)
    refine ⟨diamondRefTree (n + 1), ?_, ?_⟩
    · refine part3_regTree_to_pool _ _ ?_ ?_
      · have hinner_clause :
            (ResTree.node 1 (ResTree.leaf {(1, true)})
              (diamondPairTree (n + 1) 0 (Nat.zero_lt_succ n))).clause = {(0, false)} := by
          simp only [ResTree.clause, resolveOn, hclause]
          ext l
          simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (⟨hne, rfl⟩ | ⟨hne, rfl | rfl⟩)
            · exact absurd rfl hne
            · rfl
            · exact absurd rfl hne
          · rintro rfl
            right
            refine ⟨by decide, Or.inl rfl⟩
        refine ⟨by simp, by simp [ResTree.clause], ?_, diamond_mem_x0 (n + 1), ?_⟩
        · rw [hinner_clause]; simp
        · refine ⟨by decide, by simp [ResTree.clause], ?_, diamond_mem_y0 (n + 1), ?_⟩
          · rw [hclause]; simp
          · refine hreg {1, 0} ?_
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            omega
      · simp only [diamondRefTree, ResTree.clause, resolveOn, hclause]
        ext l
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false]
        rintro (⟨hne, rfl⟩ | ⟨hne, ⟨hne2, rfl⟩ | ⟨hne2, rfl | rfl⟩⟩)
        · exact hne rfl
        · exact hne2 rfl
        · exact hne rfl
        · exact hne2 rfl
    · simp only [diamondRefTree, ResTree.size]
      omega

theorem main_proof :
    (∀ F : CNF,
      (∀ steps, IsResRefutation F steps → ∀ α, ¬ satCNF α F) ∧
      (∀ T, IsPoolRefutation F T → ∀ α, ¬ satCNF α F)) ∧
    (∀ F T, IsPoolRefutation F T →
      ∃ steps, IsResRefutation F steps ∧ steps.length ≤ T.size) ∧
    (∀ F T, T.IsRegTreeValid F ∅ → T.clause = ∅ → IsPoolRefutation F T) ∧
    (∀ (n : ℕ) (F : CNF), VarsBelow n F → (∀ α, ¬ satCNF α F) →
      ∃ T, T.IsRegTreeValid F ∅ ∧ T.clause = ∅ ∧ IsPoolRefutation F T ∧
        ∃ steps, IsResRefutation F steps ∧ steps.length ≤ T.size) ∧
    (∀ n : ℕ, ∃ T, IsPoolRefutation (diamondCNF n) T ∧ T.size ≤ 8 * n + 3) :=
  ⟨fun _ => ⟨fun _ h => resRefutation_sound h, fun _ h => poolRefutation_sound h⟩,
   part2_pool_to_res,
   part3_regTree_to_pool,
   part4_completeness,
   part5_diamond⟩

end OMA.S_cdcl_no_restarts_vs_resolution

theorem OMA.solution :
    type_of% @OMA.S_cdcl_no_restarts_vs_resolution.main :=
  OMA.S_cdcl_no_restarts_vs_resolution.main_proof
