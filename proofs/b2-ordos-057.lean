import OMAStatements.S_b2_ordos_057
import Mathlib

namespace OMA.S_b2_ordos_057

open scoped BigOperators

/-! ### Part 1: Configuration LP Weak Duality & Generalized Hall Subset-Demand Upper Bound -/

lemma integral_implies_configLP {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
    (inst : SantaClausInstance P R) (T : ℝ) (alloc : Allocation P R)
    (hach : AchievesIntegral inst alloc T) :
    ConfigLPFeasible inst T := by
  let cfg : P → Finset R := fun p => Finset.univ.filter (fun r : R => alloc r = some p ∧ inst.desire p r = true)
  let x : P → Finset R → ℝ := fun p C => if C = cfg p then 1 else 0
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro p C
    dsimp only [x]
    split_ifs <;> norm_num
  · intro p C hne
    dsimp only [x] at hne
    have hC : C = cfg p := by
      by_contra hne'
      simp [hne'] at hne
    subst hC
    constructor
    · intro r hr
      simp only [cfg, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact hr.2
    · have hval : ∑ r ∈ cfg p, inst.v r = bundleVal inst alloc p := by
        unfold bundleVal
        simp [cfg, Finset.sum_filter]
      rw [hval]
      exact hach p
  · intro p
    dsimp only [x]
    simp
  · intro r
    have hinner : ∀ p : P,
        ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C =
          if r ∈ cfg p then (1 : ℝ) else 0 := by
      intro p
      dsimp only [x]
      rw [Finset.sum_ite_eq']
      simp
    simp_rw [hinner]
    cases halloc : alloc r with
    | none =>
      have hzero : ∀ p : P, (if r ∈ cfg p then (1 : ℝ) else 0) = 0 := by
        intro p
        have hnot : r ∉ cfg p := by
          simp [cfg, halloc]
        simp [hnot]
      simp [hzero]
    | some p₀ =>
      have hle : ∑ p : P, (if r ∈ cfg p then (1 : ℝ) else 0) ≤
          ∑ p : P, (if p = p₀ then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hmem : r ∈ cfg p
        · have hp : p = p₀ := by
            simp only [cfg, Finset.mem_filter, Finset.mem_univ, true_and, halloc,
              Option.some.injEq] at hmem
            exact hmem.1.symm
          subst hp; simp [hmem]
        · split_ifs <;> norm_num
      have hsum1 : ∑ p : P, (if p = p₀ then (1 : ℝ) else 0) = 1 := by simp
      linarith

lemma configLP_subset_demand {P R : Type} [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
    (inst : SantaClausInstance P R) (T : ℝ) (hlp : ConfigLPFeasible inst T) (S : Finset P) :
    (S.card : ℝ) * T ≤
      ∑ r ∈ Finset.univ.filter (fun r : R => ∃ p ∈ S, inst.desire p r = true), inst.v r := by
  rcases hlp with ⟨x, hx_nonneg, hx_supp, hx_sum, hx_load⟩
  let NS : Finset R := Finset.univ.filter (fun r : R => ∃ p ∈ S, inst.desire p r = true)
  have h1 : (S.card : ℝ) * T = ∑ p ∈ S, ∑ C : Finset R, x p C * T := by
    calc
      (S.card : ℝ) * T = ∑ _p ∈ S, T := by simp
      _ = ∑ p ∈ S, (∑ C : Finset R, x p C) * T := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hx_sum p, one_mul]
      _ = ∑ p ∈ S, ∑ C : Finset R, x p C * T := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_mul _ _ _
  have h2 : ∑ p ∈ S, ∑ C : Finset R, x p C * T ≤
      ∑ p ∈ S, ∑ C : Finset R, x p C * (∑ r ∈ C, inst.v r) := by
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun C _ => ?_
    by_cases h0 : x p C = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hx_supp p C h0).2 (hx_nonneg p C)
  have h3 : ∑ p ∈ S, ∑ C : Finset R, x p C * (∑ r ∈ C, inst.v r) =
      ∑ r ∈ NS, inst.v r * (∑ p ∈ S, ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C) := by
    have hrewrite : ∀ p ∈ S, ∀ C : Finset R,
        x p C * (∑ r ∈ C, inst.v r) = ∑ r ∈ NS, if r ∈ C then x p C * inst.v r else 0 := by
      intro p hp C
      by_cases h0 : x p C = 0
      · simp [h0]
      · rw [Finset.mul_sum]
        have hsub : C ⊆ NS := by
          intro r hr
          simp only [NS, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨p, hp, (hx_supp p C h0).1 r hr⟩
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
    calc
      ∑ p ∈ S, ∑ C : Finset R, x p C * (∑ r ∈ C, inst.v r)
          = ∑ p ∈ S, ∑ C : Finset R, ∑ r ∈ NS, (if r ∈ C then x p C * inst.v r else 0) := by
              refine Finset.sum_congr rfl fun p hp => Finset.sum_congr rfl fun C _ => hrewrite p hp C
      _ = ∑ p ∈ S, ∑ r ∈ NS, ∑ C : Finset R, (if r ∈ C then x p C * inst.v r else 0) := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = ∑ r ∈ NS, ∑ p ∈ S, ∑ C : Finset R, (if r ∈ C then x p C * inst.v r else 0) :=
              Finset.sum_comm
      _ = ∑ r ∈ NS, inst.v r *
            (∑ p ∈ S, ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C) := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun C _ => ?_
              split_ifs <;> ring
  have h4 : ∑ r ∈ NS, inst.v r *
        (∑ p ∈ S, ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C) ≤
      ∑ r ∈ NS, inst.v r := by
    refine Finset.sum_le_sum fun r _ => ?_
    have hload_S : ∑ p ∈ S, ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C ≤ 1 := by
      calc
        ∑ p ∈ S, ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C
            ≤ ∑ p : P, ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C := by
                refine Finset.sum_le_univ_sum_of_nonneg fun p => ?_
                exact Finset.sum_nonneg fun C _ => hx_nonneg p C
        _ ≤ 1 := hx_load r
    calc
      inst.v r * (∑ p ∈ S, ∑ C ∈ Finset.univ.filter (fun C : Finset R => r ∈ C), x p C)
          ≤ inst.v r * 1 := mul_le_mul_of_nonneg_left hload_S (inst.v_nonneg r)
      _ = inst.v r := mul_one _
  linarith

lemma part1_duality :
    ∀ (P R : Type) [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
      (inst : SantaClausInstance P R) (T : ℝ),
      (∀ alloc : Allocation P R, AchievesIntegral inst alloc T → ConfigLPFeasible inst T) ∧
      (ConfigLPFeasible inst T →
        ∀ S : Finset P,
          (S.card : ℝ) * T ≤
            ∑ r ∈ Finset.univ.filter (fun r : R => ∃ p ∈ S, inst.desire p r = true), inst.v r) :=
  fun _ _ _ _ _ _ inst T =>
    ⟨integral_implies_configLP inst T, configLP_subset_demand inst T⟩

/-! ### Part 2: Exact Configuration LP Integrality Gap of `2` on `gapInstance` -/

def bigCfg (p : Fin 6) : Finset (Fin 9) :=
  match p.val with
  | 0 => {⟨0, by decide⟩}
  | 1 => {⟨0, by decide⟩}
  | 2 => {⟨1, by decide⟩}
  | 3 => {⟨1, by decide⟩}
  | 4 => {⟨2, by decide⟩}
  | _ => {⟨2, by decide⟩}

def smallCfg (p : Fin 6) : Finset (Fin 9) :=
  match p.val with
  | 0 => {⟨3, by decide⟩, ⟨5, by decide⟩}
  | 1 => {⟨6, by decide⟩, ⟨8, by decide⟩}
  | 2 => {⟨3, by decide⟩, ⟨4, by decide⟩}
  | 3 => {⟨6, by decide⟩, ⟨7, by decide⟩}
  | 4 => {⟨4, by decide⟩, ⟨5, by decide⟩}
  | _ => {⟨7, by decide⟩, ⟨8, by decide⟩}

lemma bigCfg_ne_smallCfg (p : Fin 6) : bigCfg p ≠ smallCfg p := by
  fin_cases p <;> decide

lemma gap_configLP_two : ConfigLPFeasible gapInstance 2 := by
  let x : Fin 6 → Finset (Fin 9) → ℝ := fun p C =>
    (if C = bigCfg p then (1 / 2 : ℝ) else 0) + (if C = smallCfg p then (1 / 2 : ℝ) else 0)
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · intro p C
    dsimp only [x]
    split_ifs <;> norm_num
  · intro p C hne
    dsimp only [x] at hne
    have hC : C = bigCfg p ∨ C = smallCfg p := by
      by_contra hnor
      push_neg at hnor
      simp [hnor.1, hnor.2] at hne
    rcases hC with rfl | rfl
    · constructor
      · intro r hr
        fin_cases p <;> fin_cases r <;> simp [bigCfg, gapInstance, gapDesire] at hr ⊢
      · fin_cases p <;> simp [bigCfg, gapInstance, gapVal]
    · constructor
      · intro r hr
        fin_cases p <;> fin_cases r <;> simp [smallCfg, gapInstance, gapDesire] at hr ⊢
      · fin_cases p <;> simp [smallCfg, gapInstance, gapVal] <;> norm_num
  · intro p
    dsimp only [x]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  · intro r
    have hinner : ∀ p : Fin 6,
        ∑ C ∈ Finset.univ.filter (fun C : Finset (Fin 9) => r ∈ C), x p C =
          (if r ∈ bigCfg p then (1 / 2 : ℝ) else 0) +
          (if r ∈ smallCfg p then (1 / 2 : ℝ) else 0) := by
      intro p
      dsimp only [x]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    simp_rw [hinner]
    fin_cases r <;>
      simp [Fin.sum_univ_succ, bigCfg, smallCfg] <;> norm_num

def gapAllocOne : Allocation (Fin 6) (Fin 9) := fun r =>
  match r.val with
  | 0 => some ⟨0, by decide⟩
  | 1 => some ⟨2, by decide⟩
  | 2 => some ⟨4, by decide⟩
  | 6 => some ⟨1, by decide⟩
  | 7 => some ⟨3, by decide⟩
  | 8 => some ⟨5, by decide⟩
  | _ => none

lemma gap_integral_one : AchievesIntegral gapInstance gapAllocOne 1 := by
  intro p
  unfold bundleVal
  fin_cases p <;>
    simp [Fin.sum_univ_succ, gapInstance, gapVal, gapDesire, gapAllocOne] <;> norm_num

lemma gap_bundle_bound (alloc : Allocation (Fin 6) (Fin 9)) (p : Fin 6) :
    bundleVal gapInstance alloc p =
      ∑ r ∈ bigCfg p ∪ smallCfg p, if alloc r = some p then gapVal r else 0 := by
  unfold bundleVal
  have hsub : ∀ r : Fin 9,
      (if alloc r = some p ∧ gapInstance.desire p r = true then gapInstance.v r else 0) =
        if r ∈ bigCfg p ∪ smallCfg p then
          (if alloc r = some p then gapVal r else 0)
        else 0 := by
    intro r
    have hdes : gapInstance.desire p r = true ↔ r ∈ bigCfg p ∪ smallCfg p := by
      fin_cases p <;> fin_cases r <;> decide
    by_cases hm : r ∈ bigCfg p ∪ smallCfg p
    · have hd : gapDesire p r = true := hdes.mpr hm
      simp [hm, hd, gapInstance]
    · have hnd : ¬ gapInstance.desire p r = true := fun hd => hm (hdes.mp hd)
      simp [hm, hnd]
  simp_rw [hsub]
  rw [← Finset.sum_filter]
  congr 1
  ext r
  simp

lemma gap_no_big_implies_both_small {alloc : Allocation (Fin 6) (Fin 9)} {p : Fin 6}
    {b s₁ s₂ : Fin 9} (hb : bigCfg p = {b}) (hs : smallCfg p = {s₁, s₂})
    (_hb_val : gapVal b = 2) (hs1_val : gapVal s₁ = 1) (hs2_val : gapVal s₂ = 1)
    (hne1 : b ≠ s₁) (hne2 : b ≠ s₂) (hne12 : s₁ ≠ s₂)
    (hgt : 1 < bundleVal gapInstance alloc p) (hno_b : alloc b ≠ some p) :
    alloc s₁ = some p ∧ alloc s₂ = some p := by
  rw [gap_bundle_bound, hb, hs] at hgt
  have hunion : ({b} : Finset (Fin 9)) ∪ {s₁, s₂} = {b, s₁, s₂} := by
    ext x; simp; tauto
  rw [hunion, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton] at hgt
  simp only [hno_b, ↓reduceIte, zero_add, hs1_val, hs2_val] at hgt
  constructor
  · by_contra h1
    simp only [h1, ↓reduceIte, zero_add] at hgt
    split_ifs at hgt <;> linarith
  · by_contra h2
    simp only [h2, ↓reduceIte, add_zero] at hgt
    split_ifs at hgt <;> linarith

lemma gap_integral_le_one (alloc : Allocation (Fin 6) (Fin 9)) (T : ℝ)
    (hach : AchievesIntegral gapInstance alloc T) : T ≤ 1 := by
  by_contra hgt
  push_neg at hgt
  have hgt_p : ∀ p : Fin 6, 1 < bundleVal gapInstance alloc p :=
    fun p => lt_of_lt_of_le hgt (hach p)
  -- Each player `p` who doesn't get their big item must get BOTH of their small items
  have h0 : alloc ⟨0, by decide⟩ ≠ some ⟨0, by decide⟩ →
      alloc ⟨3, by decide⟩ = some ⟨0, by decide⟩ ∧ alloc ⟨5, by decide⟩ = some ⟨0, by decide⟩ :=
    gap_no_big_implies_both_small rfl rfl (by simp [gapVal]) (by simp [gapVal]) (by simp [gapVal])
      (by decide) (by decide) (by decide) (hgt_p ⟨0, by decide⟩)
  have h1 : alloc ⟨0, by decide⟩ ≠ some ⟨1, by decide⟩ →
      alloc ⟨6, by decide⟩ = some ⟨1, by decide⟩ ∧ alloc ⟨8, by decide⟩ = some ⟨1, by decide⟩ :=
    gap_no_big_implies_both_small rfl rfl (by simp [gapVal]) (by simp [gapVal]) (by simp [gapVal])
      (by decide) (by decide) (by decide) (hgt_p ⟨1, by decide⟩)
  have h2 : alloc ⟨1, by decide⟩ ≠ some ⟨2, by decide⟩ →
      alloc ⟨3, by decide⟩ = some ⟨2, by decide⟩ ∧ alloc ⟨4, by decide⟩ = some ⟨2, by decide⟩ :=
    gap_no_big_implies_both_small rfl rfl (by simp [gapVal]) (by simp [gapVal]) (by simp [gapVal])
      (by decide) (by decide) (by decide) (hgt_p ⟨2, by decide⟩)
  have h3 : alloc ⟨1, by decide⟩ ≠ some ⟨3, by decide⟩ →
      alloc ⟨6, by decide⟩ = some ⟨3, by decide⟩ ∧ alloc ⟨7, by decide⟩ = some ⟨3, by decide⟩ :=
    gap_no_big_implies_both_small rfl rfl (by simp [gapVal]) (by simp [gapVal]) (by simp [gapVal])
      (by decide) (by decide) (by decide) (hgt_p ⟨3, by decide⟩)
  have h4 : alloc ⟨2, by decide⟩ ≠ some ⟨4, by decide⟩ →
      alloc ⟨4, by decide⟩ = some ⟨4, by decide⟩ ∧ alloc ⟨5, by decide⟩ = some ⟨4, by decide⟩ :=
    gap_no_big_implies_both_small rfl rfl (by simp [gapVal]) (by simp [gapVal]) (by simp [gapVal])
      (by decide) (by decide) (by decide) (hgt_p ⟨4, by decide⟩)
  have h5 : alloc ⟨2, by decide⟩ ≠ some ⟨5, by decide⟩ →
      alloc ⟨7, by decide⟩ = some ⟨5, by decide⟩ ∧ alloc ⟨8, by decide⟩ = some ⟨5, by decide⟩ :=
    gap_no_big_implies_both_small rfl rfl (by simp [gapVal]) (by simp [gapVal]) (by simp [gapVal])
      (by decide) (by decide) (by decide) (hgt_p ⟨5, by decide⟩)
  -- At most one player in `{0, 2, 4}` can miss their big item, and at most one in `{1, 3, 5}`
  have heven02 : alloc ⟨0, by decide⟩ = some ⟨0, by decide⟩ ∨
      alloc ⟨1, by decide⟩ = some ⟨2, by decide⟩ := by
    by_contra hnor; push_neg at hnor
    have := (h0 hnor.1).1.symm.trans (h2 hnor.2).1
    exact absurd this (by decide)
  have heven24 : alloc ⟨1, by decide⟩ = some ⟨2, by decide⟩ ∨
      alloc ⟨2, by decide⟩ = some ⟨4, by decide⟩ := by
    by_contra hnor; push_neg at hnor
    have := (h2 hnor.1).2.symm.trans (h4 hnor.2).1
    exact absurd this (by decide)
  have heven40 : alloc ⟨2, by decide⟩ = some ⟨4, by decide⟩ ∨
      alloc ⟨0, by decide⟩ = some ⟨0, by decide⟩ := by
    by_contra hnor; push_neg at hnor
    have := (h4 hnor.1).2.symm.trans (h0 hnor.2).2
    exact absurd this (by decide)
  have hodd13 : alloc ⟨0, by decide⟩ = some ⟨1, by decide⟩ ∨
      alloc ⟨1, by decide⟩ = some ⟨3, by decide⟩ := by
    by_contra hnor; push_neg at hnor
    have := (h1 hnor.1).1.symm.trans (h3 hnor.2).1
    exact absurd this (by decide)
  have hodd35 : alloc ⟨1, by decide⟩ = some ⟨3, by decide⟩ ∨
      alloc ⟨2, by decide⟩ = some ⟨5, by decide⟩ := by
    by_contra hnor; push_neg at hnor
    have := (h3 hnor.1).2.symm.trans (h5 hnor.2).1
    exact absurd this (by decide)
  have hodd51 : alloc ⟨2, by decide⟩ = some ⟨5, by decide⟩ ∨
      alloc ⟨0, by decide⟩ = some ⟨1, by decide⟩ := by
    by_contra hnor; push_neg at hnor
    have := (h5 hnor.1).2.symm.trans (h1 hnor.2).2
    exact absurd this (by decide)
  -- Big item `b` can go to at most one of its two players!
  have hne01 : ¬ (alloc ⟨0, by decide⟩ = some ⟨0, by decide⟩ ∧
      alloc ⟨0, by decide⟩ = some ⟨1, by decide⟩) := fun ⟨a, b⟩ => absurd (a.symm.trans b) (by decide)
  have hne23 : ¬ (alloc ⟨1, by decide⟩ = some ⟨2, by decide⟩ ∧
      alloc ⟨1, by decide⟩ = some ⟨3, by decide⟩) := fun ⟨a, b⟩ => absurd (a.symm.trans b) (by decide)
  have hne45 : ¬ (alloc ⟨2, by decide⟩ = some ⟨4, by decide⟩ ∧
      alloc ⟨2, by decide⟩ = some ⟨5, by decide⟩) := fun ⟨a, b⟩ => absurd (a.symm.trans b) (by decide)
  by_cases c0 : alloc ⟨0, by decide⟩ = some ⟨0, by decide⟩
  · have n1 : alloc ⟨0, by decide⟩ ≠ some ⟨1, by decide⟩ := fun h => hne01 ⟨c0, h⟩
    have c3 : alloc ⟨1, by decide⟩ = some ⟨3, by decide⟩ := hodd13.resolve_left n1
    have c5 : alloc ⟨2, by decide⟩ = some ⟨5, by decide⟩ := hodd51.resolve_right n1
    have n2 : alloc ⟨1, by decide⟩ ≠ some ⟨2, by decide⟩ := fun h => hne23 ⟨h, c3⟩
    have n4 : alloc ⟨2, by decide⟩ ≠ some ⟨4, by decide⟩ := fun h => hne45 ⟨h, c5⟩
    exact heven24.elim n2 n4
  · have c2 : alloc ⟨1, by decide⟩ = some ⟨2, by decide⟩ := heven02.resolve_left c0
    have c4 : alloc ⟨2, by decide⟩ = some ⟨4, by decide⟩ := heven40.resolve_right c0
    have n3 : alloc ⟨1, by decide⟩ ≠ some ⟨3, by decide⟩ := fun h => hne23 ⟨c2, h⟩
    have n5 : alloc ⟨2, by decide⟩ ≠ some ⟨5, by decide⟩ := fun h => hne45 ⟨c4, h⟩
    exact hodd35.elim n3 n5

lemma part2_gap :
    ConfigLPFeasible gapInstance 2 ∧
    (∃ alloc : Allocation (Fin 6) (Fin 9), AchievesIntegral gapInstance alloc 1) ∧
    (∀ alloc : Allocation (Fin 6) (Fin 9), ∀ T : ℝ,
      AchievesIntegral gapInstance alloc T → T ≤ 1) :=
  ⟨gap_configLP_two, ⟨gapAllocOne, gap_integral_one⟩, gap_integral_le_one⟩

/-! ### Part 3: Explicit Polynomial-Time Min-Load Greedy Algorithm (`greedyMinAlloc`) -/

lemma argminLoad_le {m : ℕ} (hm : 1 ≤ m) (load : Fin m → ℝ) (p : Fin m) :
    load (argminLoad hm load) ≤ load p := by
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact Classical.choose_spec (Finite.exists_min load) p

lemma greedyPrefix_spec {m n : ℕ} (hm : 1 ≤ m) (v : Fin n → ℝ) (hv0 : ∀ r, 0 ≤ v r)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ r, v r ≤ M) :
    ∀ (k : ℕ) (hk : k ≤ n),
      (∀ s : Fin n, s.val < k → ∃ p : Fin m, (greedyPrefix hm v k hk).1 s = some p) ∧
      (∀ s : Fin n, k ≤ s.val → (greedyPrefix hm v k hk).1 s = none) ∧
      (∀ p : Fin m, (greedyPrefix hm v k hk).2 p =
        ∑ s : Fin n, if s.val < k ∧ (greedyPrefix hm v k hk).1 s = some p then v s else 0) ∧
      (∀ p q : Fin m, (greedyPrefix hm v k hk).2 q ≤ (greedyPrefix hm v k hk).2 p + M) := by
  intro k
  induction k with
  | zero =>
    intro hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs; omega
    · intro s _; rfl
    · intro p; simp [greedyPrefix]
    · intro p q; simp [greedyPrefix, hM0]
  | succ k ih =>
    intro hk
    have hk' : k ≤ n := Nat.le_of_succ_le hk
    obtain ⟨hcov, hnone, hsum, hspread⟩ := ih hk'
    set prev := greedyPrefix hm v k hk'
    set r : Fin n := ⟨k, hk⟩
    set pStar := argminLoad hm prev.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      change ∃ p : Fin m, (if s = r then some pStar else prev.1 s) = some p
      by_cases hsr : s = r
      · subst hsr; exact ⟨pStar, by simp⟩
      · have hslt : s.val < k := by
          have : s.val ≠ k := fun heq => hsr (Fin.ext heq)
          omega
        simp only [hsr, ↓reduceIte]
        exact hcov s hslt
    · intro s hs
      change (if s = r then some pStar else prev.1 s) = none
      have hsr : s ≠ r := fun heq => by
        have := congrArg Fin.val heq
        dsimp only [r] at this
        omega
      simp only [hsr, ↓reduceIte]
      exact hnone s (by omega)
    · intro p
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      have hrt : r.val < k + 1 := by dsimp only [r]; omega
      have hhead :
          (if r.val < k + 1 ∧ (greedyPrefix hm v (k + 1) hk).1 r = some p then v r else 0) =
          if p = pStar then v r else 0 := by
        have hr_alloc : (greedyPrefix hm v (k + 1) hk).1 r = some pStar := by
          simp [greedyPrefix, r, pStar, prev]
        rw [hr_alloc]
        by_cases hp : p = pStar
        · subst hp; simp [hrt]
        · have hps : pStar ≠ p := Ne.symm hp
          simp [hrt, hp, hps]
      have hrest :
          ∑ s ∈ Finset.univ.erase r,
            (if s.val < k + 1 ∧ (greedyPrefix hm v (k + 1) hk).1 s = some p then v s else 0) =
          prev.2 p := by
        rw [hsum p, ← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        have hr0 : (if r.val < k ∧ prev.1 r = some p then v r else 0) = 0 := by
          have : ¬ (r.val < k) := by dsimp only [r]; omega
          simp [this]
        rw [hr0, zero_add]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsr : s ≠ r := Finset.ne_of_mem_erase hs
        have hval_ne : s.val ≠ k := fun heq => hsr (Fin.ext heq)
        have hlt_iff : s.val < k + 1 ↔ s.val < k := by omega
        have hs_alloc : (greedyPrefix hm v (k + 1) hk).1 s = prev.1 s := by
          simp [greedyPrefix, r, prev, hsr]
        rw [hs_alloc]
        simp [hlt_iff]
      rw [hhead, hrest]
      change (if p = pStar then prev.2 p + v r else prev.2 p) =
        (if p = pStar then v r else 0) + prev.2 p
      split_ifs <;> ring
    · intro p q
      have hmin_p : prev.2 pStar ≤ prev.2 p := argminLoad_le hm prev.2 p
      have hvr_nonneg : 0 ≤ v r := hv0 r
      have hvr_le : v r ≤ M := hM r
      change (if q = pStar then prev.2 q + v r else prev.2 q) ≤
        (if p = pStar then prev.2 p + v r else prev.2 p) + M
      by_cases hq : q = pStar
      · subst hq
        by_cases hp : p = pStar
        · subst hp; simp only [↓reduceIte]; linarith
        · simp only [↓reduceIte, hp]; linarith
      · by_cases hp : p = pStar
        · subst hp
          simp only [hq, ↓reduceIte]
          have := hspread pStar q
          linarith
        · simp only [hq, hp, ↓reduceIte]
          exact hspread p q

lemma part3_greedy :
    ∀ (m n : ℕ) (hm : 1 ≤ m) (inst : SantaClausInstance (Fin m) (Fin n)),
      (∀ p r, inst.desire p r = true) →
      (∀ M : ℝ, 0 ≤ M → (∀ r, inst.v r ≤ M) →
        (∀ p q : Fin m,
          bundleVal inst (greedyMinAlloc hm inst.v) q ≤
            bundleVal inst (greedyMinAlloc hm inst.v) p + M) ∧
        (∀ p : Fin m,
          ∑ r : Fin n, inst.v r ≤
            (m : ℝ) * bundleVal inst (greedyMinAlloc hm inst.v) p + ((m - 1 : ℕ) : ℝ) * M)) ∧
      (∀ T : ℝ, ConfigLPFeasible inst T → (∀ r, inst.v r ≤ T / 2) →
        AchievesIntegral inst (greedyMinAlloc hm inst.v) (T / 2)) := by
  intro m n hm inst hdes
  have hbundle_eq : ∀ p : Fin m,
      bundleVal inst (greedyMinAlloc hm inst.v) p = (greedyPrefix hm inst.v n le_rfl).2 p := by
    intro p
    obtain ⟨_, _, hsum, _⟩ := greedyPrefix_spec hm inst.v inst.v_nonneg
      (∑ r : Fin n, inst.v r)
      (Finset.sum_nonneg fun r _ => inst.v_nonneg r)
      (fun r => Finset.single_le_sum (fun s _ => inst.v_nonneg s) (Finset.mem_univ r))
      n le_rfl
    rw [hsum p]
    unfold bundleVal greedyMinAlloc
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [r.isLt, hdes p r]
  have hsum_all : ∑ p : Fin m, bundleVal inst (greedyMinAlloc hm inst.v) p =
      ∑ r : Fin n, inst.v r := by
    obtain ⟨hcov, _, _, _⟩ := greedyPrefix_spec hm inst.v inst.v_nonneg
      (∑ r : Fin n, inst.v r)
      (Finset.sum_nonneg fun r _ => inst.v_nonneg r)
      (fun r => Finset.single_le_sum (fun s _ => inst.v_nonneg s) (Finset.mem_univ r))
      n le_rfl
    unfold bundleVal
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    obtain ⟨p₀, hp₀⟩ := hcov r r.isLt
    change ∑ p : Fin m, (if (greedyPrefix hm inst.v n le_rfl).1 r = some p ∧ inst.desire p r = true
        then inst.v r else 0) = inst.v r
    simp_rw [hp₀, Option.some.injEq, hdes, and_true]
    have hite : ∀ p : Fin m, (if p₀ = p then inst.v r else 0) =
        if p = p₀ then inst.v r else 0 := fun p => by
      by_cases h : p = p₀
      · subst h; simp
      · have h' : p₀ ≠ p := Ne.symm h; simp [h, h']
    simp_rw [hite]
    simp
  have hpartM : ∀ M : ℝ, 0 ≤ M → (∀ r, inst.v r ≤ M) →
      (∀ p q : Fin m,
        bundleVal inst (greedyMinAlloc hm inst.v) q ≤
          bundleVal inst (greedyMinAlloc hm inst.v) p + M) ∧
      (∀ p : Fin m,
        ∑ r : Fin n, inst.v r ≤
          (m : ℝ) * bundleVal inst (greedyMinAlloc hm inst.v) p + ((m - 1 : ℕ) : ℝ) * M) := by
    intro M hM0 hM
    obtain ⟨_, _, _, hspread⟩ := greedyPrefix_spec hm inst.v inst.v_nonneg M hM0 hM n le_rfl
    have hsp : ∀ p q : Fin m,
        bundleVal inst (greedyMinAlloc hm inst.v) q ≤
          bundleVal inst (greedyMinAlloc hm inst.v) p + M := by
      intro p q
      rw [hbundle_eq q, hbundle_eq p]
      exact hspread p q
    refine ⟨hsp, ?_⟩
    intro p
    rw [← hsum_all, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
    have hrest :
        ∑ q ∈ Finset.univ.erase p, bundleVal inst (greedyMinAlloc hm inst.v) q ≤
          ∑ _q ∈ Finset.univ.erase p, (bundleVal inst (greedyMinAlloc hm inst.v) p + M) :=
      Finset.sum_le_sum fun q _ => hsp p q
    have hcard : (Finset.univ.erase p).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at hrest
    have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm
    set B := bundleVal inst (greedyMinAlloc hm inst.v) p
    calc
      B + ∑ q ∈ Finset.univ.erase p, bundleVal inst (greedyMinAlloc hm inst.v) q
          ≤ B + ((m - 1 : ℕ) : ℝ) * (B + M) := by linarith
      _ = (((m - 1 : ℕ) : ℝ) + 1) * B + ((m - 1 : ℕ) : ℝ) * M := by ring
      _ = (m : ℝ) * B + ((m - 1 : ℕ) : ℝ) * M := by rw [hm_cast]
  refine ⟨hpartM, ?_⟩
  intro T hlp hsmall p
  by_cases hT : T ≤ 0
  · have hnonneg : 0 ≤ bundleVal inst (greedyMinAlloc hm inst.v) p := by
      unfold bundleVal
      exact Finset.sum_nonneg fun r _ => by split_ifs <;> [exact inst.v_nonneg r; exact le_rfl]
    linarith
  · push_neg at hT
    have hM0 : 0 ≤ T / 2 := by linarith
    have hadd := (hpartM (T / 2) hM0 hsmall).2 p
    have hhall2 : (m : ℝ) * T ≤ ∑ r : Fin n, inst.v r := by
      have hle := configLP_subset_demand inst T hlp Finset.univ
      rw [Finset.card_fin] at hle
      refine le_trans hle (le_of_eq (Finset.sum_congr ?_ (fun _ _ => rfl)))
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨⟨0, hm⟩, hdes ⟨0, hm⟩ r⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel hm
    nlinarith

theorem main_proof :
    (∀ (P R : Type) [Fintype P] [Fintype R] [DecidableEq P] [DecidableEq R]
      (inst : SantaClausInstance P R) (T : ℝ),
      (∀ alloc : Allocation P R, AchievesIntegral inst alloc T → ConfigLPFeasible inst T) ∧
      (ConfigLPFeasible inst T →
        ∀ S : Finset P,
          (S.card : ℝ) * T ≤
            ∑ r ∈ Finset.univ.filter (fun r : R => ∃ p ∈ S, inst.desire p r = true), inst.v r)) ∧
    (ConfigLPFeasible gapInstance 2 ∧
      (∃ alloc : Allocation (Fin 6) (Fin 9), AchievesIntegral gapInstance alloc 1) ∧
      (∀ alloc : Allocation (Fin 6) (Fin 9), ∀ T : ℝ,
        AchievesIntegral gapInstance alloc T → T ≤ 1)) ∧
    (∀ (m n : ℕ) (hm : 1 ≤ m) (inst : SantaClausInstance (Fin m) (Fin n)),
      (∀ p r, inst.desire p r = true) →
      (∀ M : ℝ, 0 ≤ M → (∀ r, inst.v r ≤ M) →
        (∀ p q : Fin m,
          bundleVal inst (greedyMinAlloc hm inst.v) q ≤
            bundleVal inst (greedyMinAlloc hm inst.v) p + M) ∧
        (∀ p : Fin m,
          ∑ r : Fin n, inst.v r ≤
            (m : ℝ) * bundleVal inst (greedyMinAlloc hm inst.v) p + ((m - 1 : ℕ) : ℝ) * M)) ∧
      (∀ T : ℝ, ConfigLPFeasible inst T → (∀ r, inst.v r ≤ T / 2) →
        AchievesIntegral inst (greedyMinAlloc hm inst.v) (T / 2))) :=
  ⟨part1_duality, part2_gap, part3_greedy⟩

end OMA.S_b2_ordos_057

theorem OMA.solution :
    type_of% @OMA.S_b2_ordos_057.main :=
  OMA.S_b2_ordos_057.main_proof
