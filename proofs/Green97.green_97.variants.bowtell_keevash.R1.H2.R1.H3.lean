import OMAReductions.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Deterministic Greedy Cover-Down in the Linear Toroidal Queens Hypergraph

Proves `OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H3`:
for any odd `n` and any toroidal matching `M` avoiding reserve `(AR, AC, AM, AP)` with at most
`k` uncovered vertices per part outside the reserve, greedily covering the uncovered rows,
columns, minus-diagonals, and plus-diagonals one by one using edges with three endpoints in the
outer shell `(UR, UC, UM, UP)` succeeds whenever every vertex outside the reserve has cover-down
degree at least `12 * k`. Linearity of the toroidal hypergraph for odd `n` ensures each already
added edge blocks at most 3 candidate extensions at any uncovered vertex.
-/

namespace OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H3

open Finset

private def dm {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) - (p.1.val : ZMod n)

private def dp {n : ℕ} (p : Fin n × Fin n) : ZMod n :=
  (p.2.val : ZMod n) + (p.1.val : ZMod n)

private def IsMatch {n : ℕ} (Q : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q

private lemma isMatch_insert {n : ℕ} {Q : Finset (Fin n × Fin n)} {e : Fin n × Fin n}
    (hQ : IsMatch Q)
    (hdisj : ∀ q ∈ Q, e.1 ≠ q.1 ∧ e.2 ≠ q.2 ∧ dm e ≠ dm q ∧ dp e ≠ dp q) :
    IsMatch (insert e Q) := by
  intro p hp q hq hne
  rcases mem_insert.mp hp with rfl | hpQ <;> rcases mem_insert.mp hq with rfl | hqQ
  · exact absurd rfl hne
  · exact hdisj q hqQ
  · have h := hdisj p hpQ
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  · exact hQ p hpQ q hqQ hne

private lemma fin_zmod_inj {n : ℕ} [NeZero n] {a b : Fin n}
    (h : (a.val : ZMod n) = (b.val : ZMod n)) : a = b := by
  apply Fin.ext
  have ha : ((a.val : ZMod n)).val = a.val := ZMod.val_natCast_of_lt a.isLt
  have hb : ((b.val : ZMod n)).val = b.val := ZMod.val_natCast_of_lt b.isLt
  rw [← ha, ← hb, h]

private lemma two_mul_cancel_zmod {n : ℕ} (hodd : Odd n) {x y : ZMod n}
    (h : (2 : ZMod n) * x = (2 : ZMod n) * y) : x = y := by
  have hcop : Nat.Coprime 2 n := Nat.coprime_two_left.mpr hodd
  have hu : IsUnit (2 : ZMod n) := (ZMod.isUnit_iff_coprime 2 n).mpr hcop
  exact hu.mul_left_cancel h

private lemma card_filter_le_one_of_subsingleton {α : Type*} [DecidableEq α]
    (s : Finset α) (P : α → Prop) [DecidablePred P]
    (h : ∀ a ∈ s, ∀ b ∈ s, P a → P b → a = b) :
    (s.filter P).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro a ha b hb
  exact h a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 (mem_filter.mp ha).2 (mem_filter.mp hb).2

private lemma card_filter_or3_le_three {α : Type*} [DecidableEq α]
    (s : Finset α) (P₁ P₂ P₃ : α → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred P₃]
    (h₁ : ∀ a ∈ s, ∀ b ∈ s, P₁ a → P₁ b → a = b)
    (h₂ : ∀ a ∈ s, ∀ b ∈ s, P₂ a → P₂ b → a = b)
    (h₃ : ∀ a ∈ s, ∀ b ∈ s, P₃ a → P₃ b → a = b) :
    (s.filter fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x).card ≤ 3 := by
  have hsub : s.filter (fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x) ⊆
      (s.filter P₁) ∪ ((s.filter P₂) ∪ (s.filter P₃)) := by
    intro x hx
    rcases mem_filter.mp hx with ⟨hxs, h1 | h2 | h3⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hxs, h1⟩)
    · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hxs, h2⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hxs, h3⟩))
  calc (s.filter fun x ↦ P₁ x ∨ P₂ x ∨ P₃ x).card
      ≤ ((s.filter P₁) ∪ ((s.filter P₂) ∪ (s.filter P₃))).card := card_le_card hsub
    _ ≤ (s.filter P₁).card + ((s.filter P₂) ∪ (s.filter P₃)).card := card_union_le _ _
    _ ≤ (s.filter P₁).card + ((s.filter P₂).card + (s.filter P₃).card) :=
        Nat.add_le_add_left (card_union_le _ _) _
    _ ≤ 1 + (1 + 1) :=
        Nat.add_le_add (card_filter_le_one_of_subsingleton s P₁ h₁)
          (Nat.add_le_add (card_filter_le_one_of_subsingleton s P₂ h₂)
            (card_filter_le_one_of_subsingleton s P₃ h₃))
    _ = 3 := by norm_num

private lemma exists_unblocked {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Cand : Finset α) (E : Finset β) (bad : β → α → Prop)
    [∀ e, DecidablePred (bad e)]
    (hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3)
    (hcard : 3 * E.card < Cand.card) :
    ∃ x ∈ Cand, ∀ e ∈ E, ¬ bad e x := by
  classical
  by_contra hnone
  push Not at hnone
  have hsub : Cand ⊆ E.biUnion fun e ↦ Cand.filter (bad e) := by
    intro x hx
    rcases hnone x hx with ⟨e, he, hbe⟩
    exact mem_biUnion.mpr ⟨e, he, mem_filter.mpr ⟨hx, hbe⟩⟩
  have hle : Cand.card ≤ 3 * E.card := by
    calc Cand.card
        ≤ (E.biUnion fun e ↦ Cand.filter (bad e)).card := card_le_card hsub
      _ ≤ ∑ e ∈ E, (Cand.filter (bad e)).card := card_biUnion_le
      _ ≤ ∑ _e ∈ E, 3 := sum_le_sum hbad
      _ = 3 * E.card := by simp [sum_const, mul_comm]
  omega

private lemma stage1_rows {n k : ℕ} [NeZero n]
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovR : ∀ r ∉ AR, 12 * k ≤ (univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card)
    (M : Finset (Fin n × Fin n))
    (hM : IsMatch M)
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (S : Finset (Fin n)) (hS_out : ∀ r ∈ S, r ∉ AR)
    (hS_uncov : ∀ r ∈ S, ∀ p ∈ M, p.1 ≠ r)
    (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E.card = S.card ∧
      IsMatch (M ∪ E) ∧
      (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ UP) ∧
      (∀ r ∈ S, ∃ e ∈ E, e.1 = r) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨∅, rfl, by simpa using hM, by simp, by simp⟩
  | @insert r S' hrS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AR := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, p.1 ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by
      have := card_insert_of_notMem hrS'
      omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hEcard, hME, hEprop, hEcov⟩
    have hr_out : r ∉ AR := hS_out r (mem_insert_self r S')
    let Cand : Finset (Fin n) :=
      univ.filter fun c : Fin n ↦ c ∈ UC ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovR r hr_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert r S').card = S'.card + 1 := card_insert_of_notMem hrS'
      omega
    let bad : (Fin n × Fin n) → Fin n → Prop :=
      fun e c ↦ e.2 = c ∨ dm e = dm (r, c) ∨ dp e = dp (r, c)
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun c ↦ e.2 = c) (fun c ↦ dm e = dm (r, c)) (fun c ↦ dp e = dp (r, c)) ?_ ?_ ?_
      · intro a _ b _ ha hb; exact ha.symm.trans hb
      · intro a _ b _ ha hb
        have h : dm (r, a) = dm (r, b) := ha.symm.trans hb
        dsimp only [dm] at h
        exact fin_zmod_inj (sub_left_inj.mp h)
      · intro a _ b _ ha hb
        have h : dp (r, a) = dp (r, b) := ha.symm.trans hb
        dsimp only [dp] at h
        exact fin_zmod_inj (add_right_cancel h)
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨c, hcCand, hcGood⟩
    rcases (mem_filter.mp hcCand).2 with ⟨hcUC, hdmUM, hdpUP⟩
    have hne_E : (r, c) ∉ E := by
      intro hmem
      exact hrS' (hEprop (r, c) hmem).1
    have hdisj : ∀ q ∈ M ∪ E, (r, c).1 ≠ q.1 ∧ (r, c).2 ≠ q.2 ∧
        dm (r, c) ≠ dm q ∧ dp (r, c) ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨(hS_uncov r (mem_insert_self r S') q hqM).symm, ?_, ?_, ?_⟩
        · intro heq; exact hqav.2.1 (heq ▸ hUC hcUC)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hdmUM)
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hdpUP)
      · have hnb := hcGood q hqE
        have hqS' := (hEprop q hqE).1
        refine ⟨fun heq ↦ hrS' ((show r = q.1 from heq) ▸ hqS'), ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert (r, c) E, ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hrS']
    · rw [union_insert]
      exact isMatch_insert hME hdisj
    · intro e he
      rcases mem_insert.mp he with rfl | heE
      · exact ⟨mem_insert_self r S', hcUC, hdmUM, hdpUP⟩
      · have hp := hEprop e heE
        exact ⟨mem_insert_of_mem hp.1, hp.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨(x, c), mem_insert_self _ _, rfl⟩
      · rcases hEcov x hxS' with ⟨e, heE, her⟩
        exact ⟨e, mem_insert_of_mem heE, her⟩

private lemma stage2_cols {n k : ℕ} [NeZero n]
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovC : ∀ c ∉ AC, 12 * k ≤ (univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP).card)
    (M E₁ : Finset (Fin n × Fin n))
    (hME₁ : IsMatch (M ∪ E₁))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₁prop : ∀ e ∈ E₁, e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ UP)
    (hE₁card : E₁.card ≤ k)
    (S : Finset (Fin n)) (hS_out : ∀ c ∈ S, c ∉ AC)
    (hS_uncov : ∀ c ∈ S, ∀ p ∈ M, p.2 ≠ c)
    (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₁ ⊆ E ∧
      E.card = E₁.card + S.card ∧
      IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₁, e.1 ∈ UR ∧ e.2 ∈ S ∧ dm e ∈ UM ∧ dp e ∈ UP) ∧
      (∀ c ∈ S, ∃ e ∈ E, e.2 = c) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨E₁, Subset.refl _, by simp, hME₁, by simp, by simp⟩
  | @insert c S' hcS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AC := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, p.2 ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by
      have := card_insert_of_notMem hcS'
      omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₁E, hEcard, hME, hEprop, hEcov⟩
    have hc_out : c ∉ AC := hS_out c (mem_insert_self c S')
    let Cand : Finset (Fin n) :=
      univ.filter fun r : Fin n ↦ r ∈ UR ∧ dm (r, c) ∈ UM ∧ dp (r, c) ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovC c hc_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert c S').card = S'.card + 1 := card_insert_of_notMem hcS'
      omega
    let bad : (Fin n × Fin n) → Fin n → Prop :=
      fun e r ↦ e.1 = r ∨ dm e = dm (r, c) ∨ dp e = dp (r, c)
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun r ↦ e.1 = r) (fun r ↦ dm e = dm (r, c)) (fun r ↦ dp e = dp (r, c)) ?_ ?_ ?_
      · intro a _ b _ ha hb; exact ha.symm.trans hb
      · intro a _ b _ ha hb
        have h : dm (a, c) = dm (b, c) := ha.symm.trans hb
        dsimp only [dm] at h
        exact fin_zmod_inj (sub_right_inj.mp h)
      · intro a _ b _ ha hb
        have h : dp (a, c) = dp (b, c) := ha.symm.trans hb
        dsimp only [dp] at h
        exact fin_zmod_inj (add_left_cancel h)
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨r, hrCand, hrGood⟩
    rcases (mem_filter.mp hrCand).2 with ⟨hrUR, hdmUM, hdpUP⟩
    have hne_cE : ∀ q ∈ E, q.2 ≠ c := by
      intro q hqE heq
      by_cases hq1 : q ∈ E₁
      · exact hc_out (heq ▸ hUC (hE₁prop q hq1).1)
      · exact hcS' (heq ▸ (hEprop q (mem_sdiff.mpr ⟨hqE, hq1⟩)).2.1)
    have hne_E : (r, c) ∉ E := fun hmem ↦ hne_cE (r, c) hmem rfl
    have hdisj : ∀ q ∈ M ∪ E, (r, c).1 ≠ q.1 ∧ (r, c).2 ≠ q.2 ∧
        dm (r, c) ≠ dm q ∧ dp (r, c) ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, (hS_uncov c (mem_insert_self c S') q hqM).symm, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hrUR)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hdmUM)
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hdpUP)
      · have hnb := hrGood q hqE
        refine ⟨?_, (hne_cE q hqE).symm, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert (r, c) E, Subset.trans hE₁E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hcS']; omega
    · rw [union_insert]
      exact isMatch_insert hME hdisj
    · intro e he
      rcases mem_sdiff.mp he with ⟨heIns, heNot1⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hrUR, mem_insert_self c S', hdmUM, hdpUP⟩
      · have hp := hEprop e (mem_sdiff.mpr ⟨heE, heNot1⟩)
        exact ⟨hp.1, mem_insert_of_mem hp.2.1, hp.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨(r, x), mem_insert_self _ _, rfl⟩
      · rcases hEcov x hxS' with ⟨e, heE, hec⟩
        exact ⟨e, mem_insert_of_mem heE, hec⟩

private lemma stage3_dminus {n k : ℕ} [NeZero n] (hodd : Odd n)
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovM : ∀ m ∉ AM, 12 * k ≤
      (univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP).card)
    (M E₂ : Finset (Fin n × Fin n))
    (hME₂ : IsMatch (M ∪ E₂))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₂prop : ∀ e ∈ E₂, dm e ∈ UM ∧ dp e ∈ UP)
    (hE₂card : E₂.card ≤ 2 * k)
    (S : Finset (ZMod n)) (hS_out : ∀ m ∈ S, m ∉ AM)
    (hS_uncov : ∀ m ∈ S, ∀ p ∈ M, dm p ≠ m)
    (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₂ ⊆ E ∧
      E.card = E₂.card + S.card ∧
      IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₂, e.1 ∈ UR ∧ e.2 ∈ UC ∧ dm e ∈ S ∧ dp e ∈ UP) ∧
      (∀ m ∈ S, ∃ e ∈ E, dm e = m) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨E₂, Subset.refl _, by simp, hME₂, by simp, by simp⟩
  | @insert m S' hmS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AM := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, dm p ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by
      have := card_insert_of_notMem hmS'
      omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₂E, hEcard, hME, hEprop, hEcov⟩
    have hm_out : m ∉ AM := hS_out m (mem_insert_self m S')
    let Cand : Finset (Fin n × Fin n) :=
      univ.filter fun p : Fin n × Fin n ↦ dm p = m ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dp p ∈ UP
    have hCand : 12 * k ≤ Cand.card := hcovM m hm_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert m S').card = S'.card + 1 := card_insert_of_notMem hmS'
      omega
    let bad : (Fin n × Fin n) → (Fin n × Fin n) → Prop :=
      fun e p ↦ e.1 = p.1 ∨ e.2 = p.2 ∨ dp e = dp p
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun p ↦ e.1 = p.1) (fun p ↦ e.2 = p.2) (fun p ↦ dp e = dp p) ?_ ?_ ?_
      · intro a ha b hb h1 h2
        have h1eq : a.1 = b.1 := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm] at hdm
        rw [h1eq] at hdm
        exact Prod.ext h1eq (fin_zmod_inj (sub_left_inj.mp hdm))
      · intro a ha b hb h1 h2
        have h2eq : a.2 = b.2 := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm] at hdm
        rw [h2eq] at hdm
        exact Prod.ext (fin_zmod_inj (sub_right_inj.mp hdm)) h2eq
      · intro a ha b hb h1 h2
        have hdp : dp a = dp b := h1.symm.trans h2
        have hdm : dm a = dm b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm, dp] at hdm hdp
        have h2c : (2 : ZMod n) * (a.2.val : ZMod n) = (2 : ZMod n) * (b.2.val : ZMod n) := by
          linear_combination hdm + hdp
        have h2eq : a.2 = b.2 := fin_zmod_inj (two_mul_cancel_zmod hodd h2c)
        rw [h2eq] at hdm
        exact Prod.ext (fin_zmod_inj (sub_right_inj.mp hdm)) h2eq
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨p, hpCand, hpGood⟩
    rcases (mem_filter.mp hpCand).2 with ⟨hpdm, hpUR, hpUC, hpUP⟩
    have hne_mE : ∀ q ∈ E, dm q ≠ m := by
      intro q hqE heq
      by_cases hq2 : q ∈ E₂
      · exact hm_out (heq ▸ hUM (hE₂prop q hq2).1)
      · exact hmS' (heq ▸ (hEprop q (mem_sdiff.mpr ⟨hqE, hq2⟩)).2.2.1)
    have hne_E : p ∉ E := fun hmem ↦ hne_mE p hmem hpdm
    have hdisj : ∀ q ∈ M ∪ E, p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hpUR)
        · intro heq; exact hqav.2.1 (heq ▸ hUC hpUC)
        · rw [hpdm]; exact (hS_uncov m (mem_insert_self m S') q hqM).symm
        · intro heq; exact hqav.2.2.2 (heq ▸ hUP hpUP)
      · have hnb := hpGood q hqE
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · rw [hpdm]; exact (hne_mE q hqE).symm
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
    refine ⟨insert p E, Subset.trans hE₂E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem hmS']; omega
    · rw [union_insert]
      exact isMatch_insert hME hdisj
    · intro e he
      rcases mem_sdiff.mp he with ⟨heIns, heNot2⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hpUR, hpUC, hpdm ▸ mem_insert_self m S', hpUP⟩
      · have hp := hEprop e (mem_sdiff.mpr ⟨heE, heNot2⟩)
        exact ⟨hp.1, hp.2.1, mem_insert_of_mem hp.2.2.1, hp.2.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨p, mem_insert_self _ _, hpdm⟩
      · rcases hEcov x hxS' with ⟨e, heE, hed⟩
        exact ⟨e, mem_insert_of_mem heE, hed⟩

private lemma stage4_dplus {n k : ℕ} [NeZero n] (hodd : Odd n)
    (AR AC UR UC : Finset (Fin n)) (AM AP UM UP : Finset (ZMod n))
    (hUR : UR ⊆ AR) (hUC : UC ⊆ AC) (hUM : UM ⊆ AM) (hUP : UP ⊆ AP)
    (hcovP : ∀ u ∉ AP, 12 * k ≤
      (univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM).card)
    (M E₃ : Finset (Fin n × Fin n))
    (hME₃ : IsMatch (M ∪ E₃))
    (hMav : ∀ p ∈ M, p.1 ∉ AR ∧ p.2 ∉ AC ∧ dm p ∉ AM ∧ dp p ∉ AP)
    (hE₃prop : ∀ e ∈ E₃, dp e ∈ UP)
    (hE₃card : E₃.card ≤ 3 * k)
    (S : Finset (ZMod n)) (hS_out : ∀ u ∈ S, u ∉ AP)
    (hS_uncov : ∀ u ∈ S, ∀ p ∈ M, dp p ≠ u)
    (hS_card : S.card ≤ k) :
    ∃ E : Finset (Fin n × Fin n),
      E₃ ⊆ E ∧
      E.card = E₃.card + S.card ∧
      IsMatch (M ∪ E) ∧
      (∀ e ∈ E \ E₃, e.1 ∈ UR ∧ e.2 ∈ UC ∧ dm e ∈ UM ∧ dp e ∈ S) ∧
      (∀ u ∈ S, ∃ e ∈ E, dp e = u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨E₃, Subset.refl _, by simp, hME₃, by simp, by simp⟩
  | @insert u S' huS' ih =>
    have hS'_out : ∀ x ∈ S', x ∉ AP := fun x hx ↦ hS_out x (mem_insert_of_mem hx)
    have hS'_uncov : ∀ x ∈ S', ∀ p ∈ M, dp p ≠ x := fun x hx ↦ hS_uncov x (mem_insert_of_mem hx)
    have hS'_card : S'.card ≤ k := by
      have := card_insert_of_notMem huS'
      omega
    rcases ih hS'_out hS'_uncov hS'_card with ⟨E, hE₃E, hEcard, hME, hEprop, hEcov⟩
    have hu_out : u ∉ AP := hS_out u (mem_insert_self u S')
    let Cand : Finset (Fin n × Fin n) :=
      univ.filter fun p : Fin n × Fin n ↦ dp p = u ∧ p.1 ∈ UR ∧ p.2 ∈ UC ∧ dm p ∈ UM
    have hCand : 12 * k ≤ Cand.card := hcovP u hu_out
    have hE_lt : 3 * E.card < Cand.card := by
      have hcard_ins : (insert u S').card = S'.card + 1 := card_insert_of_notMem huS'
      omega
    let bad : (Fin n × Fin n) → (Fin n × Fin n) → Prop :=
      fun e p ↦ e.1 = p.1 ∨ e.2 = p.2 ∨ dm e = dm p
    have hbad : ∀ e ∈ E, (Cand.filter (bad e)).card ≤ 3 := by
      intro e _
      refine card_filter_or3_le_three Cand
        (fun p ↦ e.1 = p.1) (fun p ↦ e.2 = p.2) (fun p ↦ dm e = dm p) ?_ ?_ ?_
      · intro a ha b hb h1 h2
        have h1eq : a.1 = b.1 := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dp] at hdp
        rw [h1eq] at hdp
        exact Prod.ext h1eq (fin_zmod_inj (add_right_cancel hdp))
      · intro a ha b hb h1 h2
        have h2eq : a.2 = b.2 := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dp] at hdp
        rw [h2eq] at hdp
        exact Prod.ext (fin_zmod_inj (add_left_cancel hdp)) h2eq
      · intro a ha b hb h1 h2
        have hdm : dm a = dm b := h1.symm.trans h2
        have hdp : dp a = dp b := (mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm
        dsimp only [dm, dp] at hdm hdp
        have h2c : (2 : ZMod n) * (a.2.val : ZMod n) = (2 : ZMod n) * (b.2.val : ZMod n) := by
          linear_combination hdm + hdp
        have h2eq : a.2 = b.2 := fin_zmod_inj (two_mul_cancel_zmod hodd h2c)
        rw [h2eq] at hdp
        exact Prod.ext (fin_zmod_inj (add_left_cancel hdp)) h2eq
    rcases exists_unblocked Cand E bad hbad hE_lt with ⟨p, hpCand, hpGood⟩
    rcases (mem_filter.mp hpCand).2 with ⟨hpdp, hpUR, hpUC, hpUM⟩
    have hne_uE : ∀ q ∈ E, dp q ≠ u := by
      intro q hqE heq
      by_cases hq3 : q ∈ E₃
      · exact hu_out (heq ▸ hUP (hE₃prop q hq3))
      · exact huS' (heq ▸ (hEprop q (mem_sdiff.mpr ⟨hqE, hq3⟩)).2.2.2)
    have hne_E : p ∉ E := fun hmem ↦ hne_uE p hmem hpdp
    have hdisj : ∀ q ∈ M ∪ E, p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ dm p ≠ dm q ∧ dp p ≠ dp q := by
      intro q hq
      rcases mem_union.mp hq with hqM | hqE
      · have hqav := hMav q hqM
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hqav.1 (heq ▸ hUR hpUR)
        · intro heq; exact hqav.2.1 (heq ▸ hUC hpUC)
        · intro heq; exact hqav.2.2.1 (heq ▸ hUM hpUM)
        · rw [hpdp]; exact (hS_uncov u (mem_insert_self u S') q hqM).symm
      · have hnb := hpGood q hqE
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro heq; exact hnb (Or.inl heq.symm)
        · intro heq; exact hnb (Or.inr (Or.inl heq.symm))
        · intro heq; exact hnb (Or.inr (Or.inr heq.symm))
        · rw [hpdp]; exact (hne_uE q hqE).symm
    refine ⟨insert p E, Subset.trans hE₃E (subset_insert _ _), ?_, ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem hne_E, hEcard, card_insert_of_notMem huS']; omega
    · rw [union_insert]
      exact isMatch_insert hME hdisj
    · intro e he
      rcases mem_sdiff.mp he with ⟨heIns, heNot3⟩
      rcases mem_insert.mp heIns with rfl | heE
      · exact ⟨hpUR, hpUC, hpUM, hpdp ▸ mem_insert_self u S'⟩
      · have hp := hEprop e (mem_sdiff.mpr ⟨heE, heNot3⟩)
        exact ⟨hp.1, hp.2.1, hp.2.2.1, mem_insert_of_mem hp.2.2.2⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hxS'
      · exact ⟨p, mem_insert_self _ _, hpdp⟩
      · rcases hEcov x hxS' with ⟨e, heE, hed⟩
        exact ⟨e, mem_insert_of_mem heE, hed⟩

private lemma card_uncovered {α : Type*} [Fintype α] [DecidableEq α]
    {n s : ℕ} (hcardU : Fintype.card α = n)
    (A : Finset α) (hA : A.card = s)
    {β : Type*} [DecidableEq β] (M : Finset β) (f : β → α)
    (hinj : Set.InjOn f M)
    (hdisj : ∀ p ∈ M, f p ∉ A) :
    ((univ \ A) \ M.image f).card = n - s - M.card ∧ M.card + s ≤ n := by
  have hsub1 : A ⊆ univ := subset_univ A
  have hc1 : (univ \ A).card = n - s := by
    rw [card_sdiff, inter_eq_left.mpr hsub1, card_univ, hcardU, hA]
  have hsub2 : M.image f ⊆ univ \ A := by
    intro x hx
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    exact mem_sdiff.mpr ⟨mem_univ _, hdisj p hp⟩
  have hfim : (M.image f).card = M.card := card_image_of_injOn hinj
  have hle : M.card ≤ n - s := by
    rw [← hfim, ← hc1]
    exact card_le_card hsub2
  have hsle : s ≤ n := by
    rw [← hA, ← hcardU]
    exact card_le_univ A
  refine ⟨?_, by omega⟩
  rw [card_sdiff, inter_eq_left.mpr hsub2, hc1, hfim]

theorem h3_proof : OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H3 := by
  intro n s k AR AC UR UC AM AP UM UP
  dsimp only
  intro hodd hAR hAC hAM hAP hUR hUC hUM hUP
    hcovR hcovC hcovM hcovP M hM hMav hMcard
  have hn_pos : 0 < n := by rcases hodd with ⟨t, rfl⟩; omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hMatch : IsMatch M := hM
  let LR : Finset (Fin n) := (univ \ AR) \ M.image Prod.fst
  let LC : Finset (Fin n) := (univ \ AC) \ M.image Prod.snd
  let LM : Finset (ZMod n) := (univ \ AM) \ M.image dm
  let LP : Finset (ZMod n) := (univ \ AP) \ M.image dp
  have hLR_info := card_uncovered (Fintype.card_fin n) AR hAR M Prod.fst
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).1 hEq)
    (fun p hp ↦ (hMav p hp).1)
  have hLC_info := card_uncovered (Fintype.card_fin n) AC hAC M Prod.snd
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.1 hEq)
    (fun p hp ↦ (hMav p hp).2.1)
  have hLM_info := card_uncovered (ZMod.card n) AM hAM M dm
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.2.1 hEq)
    (fun p hp ↦ (hMav p hp).2.2.1)
  have hLP_info := card_uncovered (ZMod.card n) AP hAP M dp
    (fun p hp q hq hEq ↦ by_contra fun hne ↦ (hMatch p hp q hq hne).2.2.2 hEq)
    (fun p hp ↦ (hMav p hp).2.2.2)
  have hLR_card : LR.card = n - s - M.card := hLR_info.1
  have hLC_card : LC.card = n - s - M.card := hLC_info.1
  have hLM_card : LM.card = n - s - M.card := hLM_info.1
  have hLP_card : LP.card = n - s - M.card := hLP_info.1
  have hMs_le : M.card + s ≤ n := hLR_info.2
  have hk'_le : n - s - M.card ≤ k := by omega
  rcases stage1_rows AR AC UR UC AM AP UM UP hUC hUM hUP hcovR M hMatch hMav LR
    (fun r hr ↦ (mem_sdiff.mp (mem_sdiff.mp hr).1).2)
    (fun r hr p hp hEq ↦ (mem_sdiff.mp hr).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₁, hE₁card, hME₁, hE₁prop, hE₁cov⟩
  rcases stage2_cols AR AC UR UC AM AP UM UP hUR hUC hUM hUP hcovC M E₁ hME₁ hMav
    (fun e he ↦ (hE₁prop e he).2) (by omega) LC
    (fun c hc ↦ (mem_sdiff.mp (mem_sdiff.mp hc).1).2)
    (fun c hc p hp hEq ↦ (mem_sdiff.mp hc).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₂, hE₁₂, hE₂card, hME₂, hE₂prop, hE₂cov⟩
  have hE₂_mp : ∀ e ∈ E₂, dm e ∈ UM ∧ dp e ∈ UP := by
    intro e he
    by_cases he1 : e ∈ E₁
    · exact (hE₁prop e he1).2.2
    · exact (hE₂prop e (mem_sdiff.mpr ⟨he, he1⟩)).2.2
  rcases stage3_dminus hodd AR AC UR UC AM AP UM UP hUR hUC hUM hUP hcovM M E₂ hME₂ hMav
    hE₂_mp (by omega) LM
    (fun m hm ↦ (mem_sdiff.mp (mem_sdiff.mp hm).1).2)
    (fun m hm p hp hEq ↦ (mem_sdiff.mp hm).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₃, hE₂₃, hE₃card, hME₃, hE₃prop, hE₃cov⟩
  have hE₃_p : ∀ e ∈ E₃, dp e ∈ UP := by
    intro e he
    by_cases he2 : e ∈ E₂
    · exact (hE₂_mp e he2).2
    · exact (hE₃prop e (mem_sdiff.mpr ⟨he, he2⟩)).2.2.2
  rcases stage4_dplus hodd AR AC UR UC AM AP UM UP hUR hUC hUM hUP hcovP M E₃ hME₃ hMav
    hE₃_p (by omega) LP
    (fun u hu ↦ (mem_sdiff.mp (mem_sdiff.mp hu).1).2)
    (fun u hu p hp hEq ↦ (mem_sdiff.mp hu).2 (mem_image.mpr ⟨p, hp, hEq⟩))
    (by omega) with ⟨E₄, hE₃₄, hE₄card, hME₄, hE₄prop, hE₄cov⟩
  refine ⟨M ∪ E₄, subset_union_left, hME₄, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    rcases mem_union.mp hq with hqM | hq4
    · have ha := hMav q hqM
      exact ⟨fun h ↦ ha.1 (mem_sdiff.mp h).1, fun h ↦ ha.2.1 (mem_sdiff.mp h).1,
        fun h ↦ ha.2.2.1 (mem_sdiff.mp h).1, fun h ↦ ha.2.2.2 (mem_sdiff.mp h).1⟩
    · by_cases hq1 : q ∈ E₁
      · have hp := hE₁prop q hq1
        have hr_out : q.1 ∉ AR := (mem_sdiff.mp (mem_sdiff.mp hp.1).1).2
        exact ⟨fun h ↦ hr_out (mem_sdiff.mp h).1, fun h ↦ (mem_sdiff.mp h).2 hp.2.1,
          fun h ↦ (mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ (mem_sdiff.mp h).2 hp.2.2.2⟩
      · by_cases hq2 : q ∈ E₂
        · have hp := hE₂prop q (mem_sdiff.mpr ⟨hq2, hq1⟩)
          have hc_out : q.2 ∉ AC := (mem_sdiff.mp (mem_sdiff.mp hp.2.1).1).2
          exact ⟨fun h ↦ (mem_sdiff.mp h).2 hp.1, fun h ↦ hc_out (mem_sdiff.mp h).1,
            fun h ↦ (mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ (mem_sdiff.mp h).2 hp.2.2.2⟩
        · by_cases hq3 : q ∈ E₃
          · have hp := hE₃prop q (mem_sdiff.mpr ⟨hq3, hq2⟩)
            have hm_out : dm q ∉ AM := (mem_sdiff.mp (mem_sdiff.mp hp.2.2.1).1).2
            exact ⟨fun h ↦ (mem_sdiff.mp h).2 hp.1, fun h ↦ (mem_sdiff.mp h).2 hp.2.1,
              fun h ↦ hm_out (mem_sdiff.mp h).1, fun h ↦ (mem_sdiff.mp h).2 hp.2.2.2⟩
          · have hp := hE₄prop q (mem_sdiff.mpr ⟨hq4, hq3⟩)
            have hu_out : dp q ∉ AP := (mem_sdiff.mp (mem_sdiff.mp hp.2.2.2).1).2
            exact ⟨fun h ↦ (mem_sdiff.mp h).2 hp.1, fun h ↦ (mem_sdiff.mp h).2 hp.2.1,
              fun h ↦ (mem_sdiff.mp h).2 hp.2.2.1, fun h ↦ hu_out (mem_sdiff.mp h).1⟩
  · intro r hr
    by_cases hcov : r ∈ M.image Prod.fst
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_left _ hp, rfl⟩
    · have hrLR : r ∈ LR := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hr⟩, hcov⟩
      rcases hE₁cov r hrLR with ⟨e, he1, her⟩
      exact ⟨e, mem_union_right _ (hE₃₄ (hE₂₃ (hE₁₂ he1))), her⟩
  · intro c hc
    by_cases hcov : c ∈ M.image Prod.snd
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_left _ hp, rfl⟩
    · have hcLC : c ∈ LC := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hc⟩, hcov⟩
      rcases hE₂cov c hcLC with ⟨e, he2, hec⟩
      exact ⟨e, mem_union_right _ (hE₃₄ (hE₂₃ he2)), hec⟩
  · intro m hm
    by_cases hcov : m ∈ M.image dm
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_left _ hp, rfl⟩
    · have hmLM : m ∈ LM := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hm⟩, hcov⟩
      rcases hE₃cov m hmLM with ⟨e, he3, hem⟩
      exact ⟨e, mem_union_right _ (hE₃₄ he3), hem⟩
  · intro u hu
    by_cases hcov : u ∈ M.image dp
    · rcases mem_image.mp hcov with ⟨p, hp, rfl⟩
      exact ⟨p, mem_union_left _ hp, rfl⟩
    · have huLP : u ∈ LP := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hu⟩, hcov⟩
      rcases hE₄cov u huLP with ⟨e, he4, heu⟩
      exact ⟨e, mem_union_right _ he4, heu⟩
  · calc (M ∪ E₄).card ≤ M.card + E₄.card := card_union_le M E₄
      _ = M.card + 4 * (n - s - M.card) := by omega
      _ ≤ n - s + 3 * k := by omega

end OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green97_green_97_variants_bowtell_keevash_R1_H2_R1.H3 :=
  OMA.P_Green97_green_97_variants_bowtell_keevash_R1_H2_R1_H3.h3_proof
