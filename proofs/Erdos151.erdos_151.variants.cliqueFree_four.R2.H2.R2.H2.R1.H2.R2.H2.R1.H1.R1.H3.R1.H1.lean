import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
# Erdős 151, Four-Clique-Free Variant: Complete Closure of Pure-Triangle `H(n) = 17`

Unconditionally proves `OMA.R_..._R1_H1_R1_H3_R1.H1`, eliminating the entire pure-triangle
(no-lone-edge) branch at `Erdos151.H n = 17` with zero remaining orders:
1. `n ≤ 91`: ruled out by a compact (~127 KiB), cyclic-gap symmetry-reduced, pure-kernel
   proof of `R(3, 17) ≥ 92` via a 91-vertex 16-regular triangle-free circulant graph on `ℤ/91ℤ`.
2. `n ≥ 102`: ruled out directly by the parent Full-Link Peeling hypothesis at `k = 16`
   (`2 * (n - 1) * (n - 16) ≤ 240 * max (274 - 2 * n) 72`).
3. `92 ≤ n ≤ 101`: ruled out by combining the two-neighbor swap, inductive `R(4, 6) ≤ 52`,
   the KNS `27/7/6` triangle lower bound (`m0 = 31, t0 = 32`), and a new bipartite zero-neighbor
   outsider bound `2 * |U₀| ≤ (17 - d)(16 - d)` (taking a maximal independent set `I₁ ⊆ U₀` and
   a maximal independent set `I₂ ⊆ U₀ \ I₁` yields a bipartite, hence triangle-free, subset
   `I₁ ∪ I₂ ⊆ U₀` with `|I₁| + |I₂| ≤ 16 - d`, halving the naive greedy bound). Together with
   `60 * t ≤ ∑ S + 30 * ∑ d` (`(c - 5)(c - 6) ≥ 0`) and `E(z) + 12 ≤ 7 * kz(z)`, this yields
   `40 * T + S + 30 * d ≤ 2865` per vertex, contradicting `300 * t > 2865 * n` on `92 ≤ n ≤ 101`.
-/


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold17

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/217517
-- The following helpers are from the merged parent reduction by hkalodner.
lemma transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
    (S : Finset (Fin n))
    (hTri : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hLone : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ∃ z, G.Adj z a ∧ G.Adj z b) :
    cliqueTransversalNumber G ≤ n - S.card := by
  have htrans : G.IsCliqueTransversal Sᶜ := by
    intro K ⟨hMax, hCard⟩
    by_contra hnone
    push Not at hnone
    have hKS : K ⊆ S := fun v hv => by
      have := hnone v hv
      simpa using this
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < K.card)
    have hG_ab : G.Adj a b := hMax.prop ha hb hab
    by_cases hK2 : K.card = 2
    · obtain ⟨z, hza, hzb⟩ := hLone a (hKS ha) b (hKS hb) hG_ab
      have hKeq : K = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [hK2, card_pair hab]
      have hzK : z ∉ K := by
        rw [hKeq]
        simp only [mem_insert, mem_singleton, not_or]
        exact ⟨hza.ne, hzb.ne⟩
      have hcl : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
        rw [hKeq]
        intro x hx y hy hxy
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hza
        · exact hzb
        · exact hza.symm
        · exact absurd rfl hxy
        · exact hG_ab
        · exact hzb.symm
        · exact hG_ab.symm
        · exact absurd rfl hxy
      have hle := hMax.le_of_ge hcl (subset_insert z K)
      exact hzK (hle (mem_insert_self z K))
    · have hK3 : 3 ≤ K.card := by omega
      have hpos : 0 < ((K.erase a).erase b).card := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩), card_erase_of_mem ha]
        omega
      obtain ⟨c, hc⟩ := card_pos.mp hpos
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc).2).1
      have hcK : c ∈ K := (mem_erase.mp (mem_erase.mp hc).2).2
      exact hTri a (hKS ha) b (hKS hb) c (hKS hcK)
        ⟨hG_ab, hMax.prop ha hcK hca.symm, hMax.prop hb hcK hcb.symm⟩
  refine Nat.sInf_le ⟨Sᶜ, htrans, ?_⟩
  simp [card_compl, Fintype.card_fin]


lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

lemma sum_filter_adj_even {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
    Even (∑ v ∈ S, (S.filter (G.Adj v)).card) := by
  let P := (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)
  have hcard : ∑ v ∈ S, (S.filter (G.Adj v)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro v _
    rw [Finset.card_filter]
  rw [hcard]
  let P1 := P.filter (fun p => p.1.val < p.2.val)
  let P2 := P.filter (fun p => p.2.val < p.1.val)
  have hdisj : Disjoint P1 P2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (mem_filter.mp hp1).2
    have h2 := (mem_filter.mp hp2).2
    omega
  have hunion : P1 ∪ P2 = P := by
    ext p
    simp only [P1, P2, mem_union, mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hadj : G.Adj p.1 p.2 := (mem_filter.mp hp).2
      have hne : p.1.val ≠ p.2.val := fun h => hadj.ne (Fin.ext h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hp, hlt⟩
      · exact Or.inr ⟨hp, hgt⟩
  have hbij : P1.card = P2.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
    · intro p₁ _ p₂ _ heq
      cases p₁; cases p₂; simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simp only [P1, P2, P, mem_filter, mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.symm⟩, hp.2⟩
  rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨P2.card, rfl⟩

lemma no_tri_of_adj_cliqueFree4 {m : ℕ} {G : SimpleGraph (Fin m)}
    (h4 : G.CliqueFree 4) (v : Fin m) {S : Finset (Fin m)}
    (hS : ∀ x ∈ S, G.Adj v x) :
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := by
  intro a ha b hb c hc ⟨hab, hac, hbc⟩
  have hva := hS a ha
  have hvb := hS b hb
  have hvc := hS c hc
  apply h4 {v, a, b, c}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hva
    · exact hvb
    · exact hvc
    · exact hva.symm
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hvb.symm
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hvc.symm
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [card_insert_of_notMem (by simp [hva.ne, hvb.ne, hvc.ne]),
      card_insert_of_notMem (by simp [hab.ne, hac.ne]), card_pair hbc.ne]

lemma ramsey_4_1 {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : 1 ≤ S.card) :
    ∃ I ⊆ S, I.card = 1 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact G.loopless.irrefl _

lemma ramsey_4_2 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 4 ≤ S.card) :
    ∃ I ⊆ S, I.card = 2 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  apply h4 T
  refine ⟨?_, hTcard⟩
  intro a ha b hb hab
  by_contra hna
  have hsub : ({a, b} : Finset (Fin m)) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hTS ha
    · exact hTS hb
  obtain ⟨x, hx, y, hy, hxy⟩ := hno {a, b} hsub (card_pair hab)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact G.loopless.irrefl _ hxy
  · exact hna hxy
  · exact hna hxy.symm
  · exact G.loopless.irrefl _ hxy

lemma ramsey_3_3 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 6 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase haN.1) b (mem_of_mem_erase hbN.1) ⟨haN.2, hbN.2, hab⟩
  · have hM : 3 ≤ M.card := by omega
    by_cases hne : ∃ a ∈ M, ∃ b ∈ M, a ≠ b ∧ ¬ G.Adj a b
    · obtain ⟨a, ha, b, hb, hab, hnab⟩ := hne
      have haM := mem_filter.mp ha
      have hbM := mem_filter.mp hb
      have hva : v ≠ a := (mem_erase.mp haM.1).1.symm
      have hvb : v ≠ b := (mem_erase.mp hbM.1).1.symm
      refine ⟨{v, a, b}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hv
        · exact mem_of_mem_erase haM.1
        · exact mem_of_mem_erase hbM.1
      · rw [card_insert_of_notMem (by simp [hva, hvb]), card_pair hab]
      · intro x hx y hy hxy
        simp only [mem_insert, mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hxy
        · exact haM.2 hxy
        · exact hbM.2 hxy
        · exact haM.2 hxy.symm
        · exact G.loopless.irrefl _ hxy
        · exact hnab hxy
        · exact hbM.2 hxy.symm
        · exact hnab hxy.symm
        · exact G.loopless.irrefl _ hxy
    · push Not at hne
      obtain ⟨T, hTM, hTcard⟩ := Finset.exists_subset_card_eq hM
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ :
          ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp
          (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
        exact ⟨a, ha, b, mem_of_mem_erase hb, c, mem_of_mem_erase (mem_of_mem_erase hc),
          (mem_erase.mp hb).1.symm, (mem_erase.mp (mem_of_mem_erase hc)).1.symm,
          (mem_erase.mp hc).1.symm⟩
      have haM := hTM ha; have hbM := hTM hb; have hcM := hTM hc
      exact (h3 a (mem_of_mem_erase (mem_filter.mp haM).1)
        b (mem_of_mem_erase (mem_filter.mp hbM).1)
        c (mem_of_mem_erase (mem_filter.mp hcM).1)
        ⟨hne a haM b hbM hab, hne a haM c hcM hac, hne b hbM c hcM hbc⟩).elim

lemma ramsey_4_3 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg6 : ∃ v ∈ S, 6 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, _, hN6⟩ := hdeg6
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_3 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN6
    exact ⟨I, hIN.trans (filter_subset _ _), hIcard, hIind⟩
  · push Not at hdeg6
    have hex : ∃ v ∈ S, 4 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg6 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall5 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 5 := by
          intro v hv
          have hlt := hdeg6 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 45 := by
          rw [Finset.sum_congr rfl hall5, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM4⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_2 h4 M hM4
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma ramsey_3_4 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  by_cases hdeg4 : ∃ v ∈ S, 4 ≤ (S.filter (G.Adj v)).card
  · obtain ⟨v, hv, hN4⟩ := hdeg4
    let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN4
    refine ⟨I, hIN.trans (filter_subset _ _), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a haN.1 b hbN.1 ⟨haN.2, hbN.2, hab⟩
  · push Not at hdeg4
    have hex : ∃ v ∈ S, 6 ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card := by
      by_cases h10 : 10 ≤ S.card
      · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hlt := hdeg4 v hv
        have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        exact ⟨v, hv, by omega⟩
      · have hS9 : S.card = 9 := by omega
        by_contra hno
        push Not at hno
        have hall3 : ∀ v ∈ S, (S.filter (G.Adj v)).card = 3 := by
          intro v hv
          have hlt := hdeg4 v hv
          have hM := hno v hv
          have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
            ext u
            simp only [mem_filter, mem_erase]
            exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
          have hNM : ((S.erase v).filter (G.Adj v)).card +
              ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
            rw [card_filter_add_not, card_erase_of_mem hv]
          rw [hNeq] at hNM
          omega
        have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = 27 := by
          rw [Finset.sum_congr rfl hall3, Finset.sum_const, smul_eq_mul, hS9]
        obtain ⟨k, hk⟩ := sum_filter_adj_even G S
        omega
    obtain ⟨v, hv, hM6⟩ := hex
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_3 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM6
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma ramsey_4_4 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 18 ≤ S.card) :
    ∃ I ⊆ S, I.card = 4 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN9 : 9 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_4 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN9
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM9 : 9 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_3 h4 M hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma mantel_ordered_edges {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
    (h3 : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) :
    2 * (∑ a ∈ N, (N.filter (G.Adj a)).card) ≤ N.card ^ 2 := by
  let d : Fin m → ℕ := fun a => (N.filter (G.Adj a)).card
  let E : ℕ := ∑ a ∈ N, d a
  by_cases hE0 : E = 0
  · simp only [E, d] at hE0 ⊢; omega
  have hpair : ∀ a ∈ N, ∀ b ∈ N.filter (G.Adj a), d a + d b ≤ N.card := by
    intro a ha b hb
    have hbN := (mem_filter.mp hb).1
    have hab := (mem_filter.mp hb).2
    have hdisj : Disjoint (N.filter (G.Adj a)) (N.filter (G.Adj b)) := by
      rw [Finset.disjoint_left]
      intro c hca hcb
      exact h3 a ha b hbN c (mem_filter.mp hca).1 ⟨hab, (mem_filter.mp hca).2, (mem_filter.mp hcb).2⟩
    have hunion : N.filter (G.Adj a) ∪ N.filter (G.Adj b) ⊆ N :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    calc d a + d b
        = (N.filter (G.Adj a) ∪ N.filter (G.Adj b)).card :=
          (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ N.card := Finset.card_le_card hunion
  have hsum_pair : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) ≤ E * N.card := by
    calc ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b)
        ≤ ∑ a ∈ N, ∑ _b ∈ N.filter (G.Adj a), N.card :=
          Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hpair a ha b hb
      _ = ∑ a ∈ N, d a * N.card := by
          apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_const, smul_eq_mul]
      _ = E * N.card := by rw [← Finset.sum_mul]
  have hsum_eq : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), (d a + d b) = 2 * ∑ a ∈ N, d a ^ 2 := by
    have h1 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d a = ∑ a ∈ N, d a ^ 2 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_const, smul_eq_mul, sq]
    have h2 : ∑ a ∈ N, ∑ b ∈ N.filter (G.Adj a), d b = ∑ a ∈ N, d a ^ 2 := by
      trans (∑ a ∈ N, ∑ b ∈ N, if G.Adj a b then d b else 0)
      · apply Finset.sum_congr rfl; intro a _; rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro b _
        have hsym : (∑ a ∈ N, if G.Adj a b then d b else 0) =
            ∑ a ∈ N.filter (G.Adj b), d b := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl; intro a _
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have h' : ¬ G.Adj b a := fun hba => h hba.symm
            simp [h, h']
        rw [hsym, Finset.sum_const, smul_eq_mul, sq]
    simp_rw [Finset.sum_add_distrib]
    rw [h1, h2, two_mul]
  have hcs : E ^ 2 ≤ N.card * ∑ a ∈ N, d a ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ a ∈ N, ∑ b ∈ N, ((d a : ℤ) - (d b : ℤ)) ^ 2 =
        2 * (N.card : ℤ) * (∑ a ∈ N, (d a : ℤ) ^ 2) - 2 * (∑ a ∈ N, (d a : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← Finset.mul_sum]
      ring
    have hle : (∑ a ∈ N, (d a : ℤ)) ^ 2 ≤ (N.card : ℤ) * ∑ a ∈ N, (d a : ℤ) ^ 2 := by linarith
    exact_mod_cast hle
  have hmul : 2 * E ^ 2 ≤ N.card ^ 2 * E := by
    calc 2 * E ^ 2
        ≤ 2 * (N.card * ∑ a ∈ N, d a ^ 2) := Nat.mul_le_mul_left 2 hcs
      _ = N.card * (2 * ∑ a ∈ N, d a ^ 2) := by ring
      _ ≤ N.card * (E * N.card) := Nat.mul_le_mul_left N.card (hsum_eq ▸ hsum_pair)
      _ = N.card ^ 2 * E := by ring
  have hEpos : 0 < E := Nat.pos_of_ne_zero hE0
  exact Nat.le_of_mul_le_mul_right (by linarith [sq E] : 2 * E * E ≤ N.card ^ 2 * E) hEpos


lemma sum_link_ordered_edges_eq_six_tri {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card =
    6 * (G.cliqueFinset 3).card := by
  let P := (univ ×ˢ univ ×ˢ univ : Finset (Fin m × Fin m × Fin m)).filter
    (fun t => G.Adj t.1 t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2)
  have hLHS : ∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
      ((univ.filter (G.Adj w)).filter (G.Adj a)).card = P.card := by
    rw [Finset.card_filter, Finset.sum_product]
    simp_rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro w _
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro a _
    by_cases hwa : G.Adj w a
    · simp only [hwa, ↓reduceIte, true_and]
      rw [Finset.card_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hwb : G.Adj w b <;> by_cases hab : G.Adj a b <;> simp [hwb, hab]
    · simp [hwa]
  rw [hLHS]
  let f : Fin m × Fin m × Fin m → Finset (Fin m) := fun t => {t.1, t.2.1, t.2.2}
  have hf : ∀ t ∈ P, f t ∈ G.cliqueFinset 3 := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := (mem_filter.mp ht).2
    rw [mem_cliqueFinset_iff]
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [f, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact h12
      · exact h13
      · exact h12.symm
      · exact absurd rfl hxy
      · exact h23
      · exact h13.symm
      · exact h23.symm
      · exact absurd rfl hxy
    · simp only [f]
      rw [card_insert_of_notMem (by simp [h12.ne, h13.ne]), card_pair h23.ne]
  have hfiber : ∀ T ∈ G.cliqueFinset 3, (P.filter (fun t => f t = T)).card = 6 := by
    intro T hT
    obtain ⟨hTcl, hTcard⟩ := mem_cliqueFinset_iff.mp hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ :
        ∃ a b c : Fin m, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T = {a, b, c} := by
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem ha]; omega : 0 < (T.erase a).card)
      obtain ⟨c, hc⟩ := Finset.card_pos.mp
        (by rw [card_erase_of_mem hb, card_erase_of_mem ha]; omega : 0 < ((T.erase a).erase b).card)
      have hba : b ≠ a := (mem_erase.mp hb).1
      have hcb : c ≠ b := (mem_erase.mp hc).1
      have hca : c ≠ a := (mem_erase.mp (mem_of_mem_erase hc)).1
      refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hx' : x ∈ ((T.erase a).erase b).erase c := by
          simp only [mem_erase, mem_insert, mem_singleton, not_or] at hnot ⊢
          exact ⟨hnot.2.2, hnot.2.1, hnot.1, hx⟩
        have hpos : 0 < (((T.erase a).erase b).erase c).card := Finset.card_pos.mpr ⟨x, hx'⟩
        rw [card_erase_of_mem hc, card_erase_of_mem hb, card_erase_of_mem ha, hTcard] at hpos
        omega
      · rw [card_insert_of_notMem (by simp [hba.symm, hca.symm]), card_pair hcb.symm, hTcard]
    have h_ab : G.Adj a b := hTcl (by simp) (by simp) hab
    have h_ac : G.Adj a c := hTcl (by simp) (by simp) hac
    have h_bc : G.Adj b c := hTcl (by simp) (by simp) hbc
    let S6 : Finset (Fin m × Fin m × Fin m) :=
      {(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)}
    have hEq : P.filter (fun t => f t = {a, b, c}) = S6 := by
      ext ⟨x, y, z⟩
      simp only [S6, P, f, mem_filter, mem_product, mem_univ, true_and,
        mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hxy, hxz, hyz⟩, hset⟩
        have hx : x ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hy : y ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        have hz : z ∈ ({a, b, c} : Finset (Fin m)) := hset ▸ by simp
        simp only [mem_insert, mem_singleton] at hx hy hz
        rcases hx with rfl | rfl | rfl <;>
        rcases hy with rfl | rfl | rfl <;>
        rcases hz with rfl | rfl | rfl <;>
        first
        | exact absurd rfl hxy.ne
        | exact absurd rfl hxz.ne
        | exact absurd rfl hyz.ne
        | simp
      · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
        · exact ⟨⟨h_ab, h_ac, h_bc⟩, by ext u; simp⟩
        · exact ⟨⟨h_ac, h_ab, h_bc.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ab.symm, h_bc, h_ac⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc, h_ab.symm, h_ac.symm⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_ac.symm, h_bc.symm, h_ab⟩, by ext u; simp; tauto⟩
        · exact ⟨⟨h_bc.symm, h_ac.symm, h_ab.symm⟩, by ext u; simp; tauto⟩
    rw [hEq]
    simp only [S6]
    rw [card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hac, hbc, hac.symm, hbc.symm]),
      card_insert_of_notMem (by simp [hab, hbc, hac.symm, hbc.symm]),
      card_pair (by simp [hab])]
  rw [Finset.card_eq_sum_card_fiberwise hf]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]


lemma ramsey_3_5 {m : ℕ} {G : SimpleGraph (Fin m)}
    (S : Finset (Fin m))
    (h3 : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))
    (hS : 14 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN5 : 5 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN5
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have ha' := mem_filter.mp (hIN ha)
    have hb' := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase ha'.1) b (mem_of_mem_erase hb'.1) ⟨ha'.2, hb'.2, hab⟩
  · have hM9 : 9 ≤ M.card := by omega
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_4 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM9
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

lemma ramsey_4_5 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 32 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN14 : 14 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_5 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN14
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM18 : 18 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_4 h4 M hM18
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma sum_twoS_lower_r5 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4) :
    60 * (G.cliqueFinset 3).card ≤
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      30 * ∑ w : Fin m, (univ.filter (G.Adj w)).card := by
  let C : Fin m → Fin m → Finset (Fin m) := fun a b =>
    univ.filter (fun w => G.Adj w a ∧ G.Adj w b)
  have hsum_eq :
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) =
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card * ((C a b).card - 1) := by
    have hL2 :
        (∑ w : Fin m,
          let N := univ.filter (G.Adj w)
          ∑ z ∈ (univ.erase w) \ N,
            ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) =
        ∑ w : Fin m, ∑ z : Fin m, ∑ a : Fin m, ∑ b : Fin m,
          if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b)
          then 1 else 0 := by
      apply Finset.sum_congr rfl; intro w _
      dsimp only
      have hRz : (univ.erase w) \ (univ.filter (G.Adj w)) =
          univ.filter (fun z => z ≠ w ∧ ¬ G.Adj w z) := by
        ext z; simp
      rw [hRz, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro z _
      have hNa : (univ.filter (G.Adj w)).filter (G.Adj z) =
          univ.filter (fun a => G.Adj w a ∧ G.Adj z a) := by
        ext a; simp
      rw [hNa, Finset.sum_filter]
      by_cases hz : z ≠ w ∧ ¬ G.Adj w z
      · rw [if_pos hz]
        apply Finset.sum_congr rfl; intro a _
        by_cases ha : G.Adj w a ∧ G.Adj z a
        · rw [if_pos ha, Finset.card_filter, Finset.sum_filter]
          apply Finset.sum_congr rfl; intro b _
          by_cases hwbz : G.Adj w b ∧ G.Adj z b
          · rw [if_pos hwbz]
            by_cases hab : G.Adj a b
            · rw [if_pos hab, if_pos ⟨hz.1, ha.1, ha.2, hwbz.1, hwbz.2, hab⟩]
            · rw [if_neg hab, if_neg]; intro h; exact hab h.2.2.2.2.2
          · rw [if_neg hwbz, if_neg]; intro h; exact hwbz ⟨h.2.2.2.1, h.2.2.2.2.1⟩
        · rw [if_neg ha]
          symm; apply Finset.sum_eq_zero; intro b _
          rw [if_neg]; intro h; exact ha ⟨h.2.1, h.2.2.1⟩
      · rw [if_neg hz]
        symm; apply Finset.sum_eq_zero; intro a _
        apply Finset.sum_eq_zero; intro b _
        rw [if_neg]; intro h
        apply hz
        refine ⟨h.1, fun hwz => ?_⟩
        exact no_tri_of_adj_cliqueFree4 h4 w (S := univ.filter (G.Adj w))
          (fun x hx => (mem_filter.mp hx).2)
          z (mem_filter.mpr ⟨mem_univ _, hwz⟩)
          a (mem_filter.mpr ⟨mem_univ _, h.2.1⟩)
          b (mem_filter.mpr ⟨mem_univ _, h.2.2.2.1⟩)
          ⟨h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
    have hR2 :
        (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card * ((C a b).card - 1)) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ w : Fin m, ∑ z : Fin m,
          if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b)
          then 1 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : G.Adj a b
      · rw [if_pos hab]
        have hcc : (C a b).card * ((C a b).card - 1) =
            ∑ w ∈ C a b, ((C a b).erase w).card := by
          trans ∑ _w ∈ C a b, ((C a b).card - 1)
          · rw [Finset.sum_const, smul_eq_mul]
          · apply Finset.sum_congr rfl; intro w hw
            rw [card_erase_of_mem hw]
        rw [hcc, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro w _
        by_cases hw : G.Adj w a ∧ G.Adj w b
        · rw [if_pos hw]
          have her : ((C a b).erase w).card =
              ∑ z : Fin m, if (z ≠ w ∧ G.Adj z a ∧ G.Adj z b) then 1 else 0 := by
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext z; simp [C]
          rw [her]
          apply Finset.sum_congr rfl; intro z _
          by_cases hz : z ≠ w ∧ G.Adj z a ∧ G.Adj z b
          · rw [if_pos hz, if_pos ⟨hz.1, hw.1, hz.2.1, hw.2, hz.2.2, hab⟩]
          · rw [if_neg hz, if_neg]; intro h; exact hz ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
        · rw [if_neg hw]
          symm; apply Finset.sum_eq_zero; intro z _
          rw [if_neg]; intro h; exact hw ⟨h.2.1, h.2.2.2.1⟩
      · rw [if_neg hab]
        symm; apply Finset.sum_eq_zero; intro w _
        apply Finset.sum_eq_zero; intro z _
        rw [if_neg]; intro h; exact hab h.2.2.2.2.2
    rw [hL2, hR2]
    -- Swap (w, z, a, b) to (a, b, w, z)
    trans ∑ w : Fin m, ∑ a : Fin m, ∑ b : Fin m, ∑ z : Fin m,
        if (z ≠ w ∧ G.Adj w a ∧ G.Adj z a ∧ G.Adj w b ∧ G.Adj z b ∧ G.Adj a b) then 1 else 0
    · apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_comm]
  have hsum_c :
      (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card) = 6 * (G.cliqueFinset 3).card := by
    rw [← sum_link_ordered_edges_eq_six_tri G]
    have h1 : (∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), (C a b).card) =
        ∑ a : Fin m, ∑ b : Fin m, ∑ w : Fin m,
          if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro b _
      by_cases hab : G.Adj a b
      · rw [if_pos hab, Finset.card_filter]
        apply Finset.sum_congr rfl; intro w _
        simp [hab]
      · rw [if_neg hab]
        symm; apply Finset.sum_eq_zero; intro w _
        simp [hab]
    have h2 : (∑ w : Fin m, ∑ a ∈ univ.filter (G.Adj w),
          ((univ.filter (G.Adj w)).filter (G.Adj a)).card) =
        ∑ w : Fin m, ∑ a : Fin m, ∑ b : Fin m,
          if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0 := by
      apply Finset.sum_congr rfl; intro w _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro a _
      by_cases hwa : G.Adj w a
      · rw [if_pos hwa, Finset.card_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b _
        by_cases hwb : G.Adj w b
        · rw [if_pos hwb]
          by_cases hab : G.Adj a b
          · rw [if_pos hab, if_pos ⟨hwa, hwb, hab⟩]
          · rw [if_neg hab, if_neg]; intro h; exact hab h.2.2
        · rw [if_neg hwb, if_neg]; intro h; exact hwb h.2.1
      · rw [if_neg hwa]
        symm; apply Finset.sum_eq_zero; intro b _
        simp [hwa]
    rw [h1, h2]
    trans ∑ a : Fin m, ∑ w : Fin m, ∑ b : Fin m,
        if (G.Adj w a ∧ G.Adj w b ∧ G.Adj a b) then 1 else 0
    · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    · exact Finset.sum_comm
  have hpt : ∀ c : ℕ, 10 * c ≤ c * (c - 1) + 30 := by
    intro c
    rcases le_or_gt c 5 with h | h
    · interval_cases c <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 6 := ⟨c - 6, by omega⟩
      have hsub : k + 6 - 1 = k + 5 := by omega
      rw [hsub]
      nlinarith
  have hagg :
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), 10 * (C a b).card ≤
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), ((C a b).card * ((C a b).card - 1) + 30) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt (C a b).card
  simp_rw [← Finset.mul_sum] at hagg
  rw [hsum_c] at hagg
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 30] at hagg
  rw [← Finset.mul_sum, ← hsum_eq] at hagg
  omega


lemma local_peeling_setup_gen {m k : ℕ} {G : SimpleGraph (Fin m)}
    (hk1 : 1 ≤ k)
    (h4 : G.CliqueFree 4)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ k)
    (halpha : ∀ U : Finset (Fin m), U.card = k + 1 →
      ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)
    (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let R := (univ.erase w) \ N
    let twoT := ∑ a ∈ N, (N.filter (G.Adj a)).card
    let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
    let twoE : Fin m → ℕ := fun z =>
      ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card
    let A := R.filter (fun z => 0 < twoE z)
    (2 * twoT ≤ N.card * N.card) ∧
    (Even twoT) ∧
    (∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z) ∧
    (Even (∑ z ∈ R, twoE z)) ∧
    ((∑ z ∈ R, kz z) + twoT ≤ (k - 1) * N.card) ∧
    (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * twoE z ≤ kz z * kz z) ∧
    (∀ z ∈ R, twoE z ≤ twoT) ∧
    (∀ z ∈ R, Even (twoE z)) ∧
    (∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
        ∃ I ⊆ S, I.card = (k + 1) - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4) := by
  intro N R twoT kz twoE A
  have hN3 := no_tri_of_adj_cliqueFree4 h4 w (S := N) (fun x hx => (mem_filter.mp hx).2)
  have hMantelT : 2 * twoT ≤ N.card * N.card := by
    simpa [sq] using mantel_ordered_edges G N hN3
  have hEvenT : Even twoT := sum_filter_adj_even G N
  have htwoS_eq : ∑ z ∈ R, twoE z = ∑ z ∈ A, twoE z := by
    symm
    refine Finset.sum_subset (filter_subset _ _) ?_
    intro z hz hnotA
    have : ¬ 0 < twoE z := fun hpos => hnotA (mem_filter.mpr ⟨hz, hpos⟩)
    omega
  have hEvenE : ∀ z ∈ R, Even (twoE z) := fun z _ => sum_filter_adj_even G (N.filter (G.Adj z))
  have hEvenS : Even (∑ z ∈ R, twoE z) := by
    have : ∀ s : Finset (Fin m), (∀ z ∈ s, Even (twoE z)) → Even (∑ z ∈ s, twoE z) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, by simp⟩
      | @insert x s hx ih =>
        intro hs
        rw [Finset.sum_insert hx]
        exact (hs x (mem_insert_self x s)).add (ih fun y hy => hs y (mem_insert_of_mem hy))
    exact this R hEvenE
  have hsum_k : (∑ z ∈ R, kz z) + twoT ≤ (k - 1) * N.card := by
    have hcross : ∑ z ∈ R, kz z = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
      simp_rw [kz, Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro z _
      by_cases h : G.Adj z a
      · simp [h, h.symm]
      · have h' : ¬ G.Adj a z := fun hau => h hau.symm
        simp [h, h']
    rw [hcross, ← Finset.sum_add_distrib]
    calc ∑ a ∈ N, ((R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card)
        ≤ ∑ _a ∈ N, (k - 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hwa : G.Adj w a := (mem_filter.mp ha).2
          have hNR : Disjoint (R.filter (G.Adj a)) (N.filter (G.Adj a)) :=
            Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left
          have hw_not : w ∉ (R.filter (G.Adj a)) ∪ (N.filter (G.Adj a)) := by
            simp [R, N]
          have hsub : insert w ((R.filter (G.Adj a)) ∪ (N.filter (G.Adj a))) ⊆
              univ.filter (G.Adj a) := by
            intro x hx
            rcases mem_insert.mp hx with rfl | hx'
            · exact mem_filter.mpr ⟨mem_univ _, hwa.symm⟩
            · rcases mem_union.mp hx' with hxR | hxN
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxR).2⟩
              · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hxN).2⟩
          have hcard := Finset.card_le_card hsub
          rw [card_insert_of_notMem hw_not, card_union_of_disjoint hNR] at hcard
          have hd := hdeg a
          omega
      _ = (k - 1) * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hA2 : ∀ z ∈ A, 2 ≤ kz z := by
    intro z hz
    have hpos : 0 < twoE z := (mem_filter.mp hz).2
    have hex : ∃ a ∈ N.filter (G.Adj z), 0 < ((N.filter (G.Adj z)).filter (G.Adj a)).card := by
      by_contra hall
      push Not at hall
      have h0 : twoE z = 0 := Finset.sum_eq_zero fun a ha => Nat.eq_zero_of_le_zero (hall a ha)
      omega
    obtain ⟨a, ha, hpos2⟩ := hex
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos2
    have hab : G.Adj a b := (mem_filter.mp hb).2
    have hb' : b ∈ N.filter (G.Adj z) := (mem_filter.mp hb).1
    have hpair : ({a, b} : Finset (Fin m)) ⊆ N.filter (G.Adj z) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    calc 2 = ({a, b} : Finset (Fin m)).card := (card_pair hab.ne).symm
      _ ≤ kz z := Finset.card_le_card hpair
  have hMantelE : ∀ z ∈ R, 2 * twoE z ≤ kz z * kz z := fun z _ => by
    simpa [sq] using mantel_ordered_edges G (N.filter (G.Adj z))
      (fun a ha b hb c hc => hN3 a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1)
  have hEleT : ∀ z ∈ R, twoE z ≤ twoT := by
    intro z _
    calc twoE z
        ≤ ∑ a ∈ N.filter (G.Adj z), (N.filter (G.Adj a)).card :=
          Finset.sum_le_sum fun a _ => Finset.card_le_card (filter_subset_filter _ (filter_subset _ _))
      _ ≤ twoT := Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hRam : ∀ r4 : ℕ, (∀ S : Finset (Fin m), r4 ≤ S.card →
      ∃ I ⊆ S, I.card = (k + 1) - N.card ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
      m ≤ N.card + A.card + r4 := by
    intro r4 hram
    have hRcard : R.card + N.card + 1 = m := by
      have hsub : N ⊆ univ.erase w := fun x hx =>
        mem_erase.mpr ⟨(mem_filter.mp hx).2.ne.symm, mem_univ x⟩
      have h1 : R.card = (univ.erase w).card - N.card := card_sdiff_of_subset hsub
      have h2 : (univ.erase w).card = m - 1 := by simp [card_erase_of_mem]
      have h3 : 1 ≤ m := by have := w.isLt; omega
      have h4' : N.card ≤ m - 1 := by have := Finset.card_le_card hsub; omega
      omega
    have hRA : (R \ A).card < r4 := by
      by_contra hge
      push Not at hge
      obtain ⟨I, hIRA, hIcard, hIind⟩ := hram (R \ A) hge
      have hNI_disj : Disjoint N I :=
        Disjoint.mono_right (hIRA.trans sdiff_subset) disjoint_sdiff_self_right
      have hUcard : (N ∪ I).card = k + 1 := by
        rw [card_union_of_disjoint hNI_disj, hIcard]
        have hNw : N.card ≤ k := hdeg w
        omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := halpha (N ∪ I) hUcard
      have hcontra : ∀ u ∈ I, ∀ x ∈ N, ∀ y ∈ N, G.Adj x y → G.Adj u x → G.Adj u y → False := by
        intro u huI x hxN y hyN hxy hux huy
        have huR := (mem_sdiff.mp (hIRA huI)).1
        have hunotA := (mem_sdiff.mp (hIRA huI)).2
        apply hunotA
        refine mem_filter.mpr ⟨huR, ?_⟩
        have hpos1 : 1 ≤ ((N.filter (G.Adj u)).filter (G.Adj x)).card :=
          Finset.card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_filter.mpr ⟨hyN, huy⟩, hxy⟩⟩
        have hle := Finset.single_le_sum (f := fun a => ((N.filter (G.Adj u)).filter (G.Adj a)).card)
          (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hxN, hux⟩)
        change 0 < ∑ a ∈ N.filter (G.Adj u), ((N.filter (G.Adj u)).filter (G.Adj a)).card
        omega
      rcases mem_union.mp ha with haN | haI <;>
      rcases mem_union.mp hb with hbN | hbI <;>
      rcases mem_union.mp hc with hcN | hcI
      · exact hN3 a haN b hbN c hcN ⟨hab, hac, hbc⟩
      · exact hcontra c hcI a haN b hbN hab hac.symm hbc.symm
      · exact hcontra b hbI a haN c hcN hac hab.symm hbc
      · exact hIind b hbI c hcI hbc
      · exact hcontra a haI b hbN c hcN hbc hab hac
      · exact hIind a haI c hcI hac
      · exact hIind a haI b hbI hab
      · exact hIind a haI b hbI hab
    have hAs : A ⊆ R := filter_subset _ _
    have hsd : (R \ A).card = R.card - A.card := card_sdiff_of_subset hAs
    have hAle : A.card ≤ R.card := Finset.card_le_card hAs
    omega
  exact ⟨hMantelT, hEvenT, htwoS_eq, hEvenS, hsum_k, hA2, hMantelE, hEleT, hEvenE, hRam⟩


end Threshold17

end


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold17

private abbrev NoTriangle {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private abbrev AllHaveTriangle {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ U : Finset (Fin m), U.card = 17 →
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

private noncomputable abbrev twiceEdges {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : ℕ :=
  ∑ x ∈ S, (S.filter (G.Adj x)).card

private lemma ramsey_3_6 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : NoTriangle G S) (hS : 20 ≤ S.card) :
    ∃ I ⊆ S, I.card = 6 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN6 : 6 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN6
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase haN.1) b (mem_of_mem_erase hbN.1) ⟨haN.2, hbN.2, hab⟩
  · have hM14 : 14 ≤ M.card := by omega
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_5 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM14
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_4_6 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 52 ≤ S.card) :
    ∃ I ⊆ S, I.card = 6 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN20 : 20 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_6 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN20
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM32 : 32 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_5 h4 M hM32
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma card_triangle_free_le {m : ℕ} {G : SimpleGraph (Fin m)}
    {U : Finset (Fin m)} (halpha : AllHaveTriangle G) (hU : NoTriangle G U) : U.card ≤ 16 := by
  by_contra! h
  obtain ⟨V, hVU, hV⟩ := le_card_iff_exists_subset_card.mp (show 17 ≤ U.card by omega)
  obtain ⟨a, ha, b, hb, c, hc, ht⟩ := halpha V hV
  exact hU a (hVU ha) b (hVU hb) c (hVU hc) ht

private lemma equal_pair_of_card_two {α : Type*} [DecidableEq α]
    {S : Finset α} {a b : α} (hcard : S.card = 2) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    S = {a, b} := by
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact ha
    · simpa only [mem_singleton.mp hx] using hb
  · rw [hcard, card_pair hab]

private lemma two_neighbor_swap {m : ℕ} {G : SimpleGraph (Fin m)} (hG : G.CliqueFree 4)
    {N B : Finset (Fin m)} (hN : NoTriangle G N)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)))
    (p : Fin m) (hpN : p ∈ N) : NoTriangle G (N.erase p ∪ B.filter (G.Adj p)) := by
  let V := N.erase p
  let W := B.filter (G.Adj p)
  have hwB : ∀ z ∈ W, z ∈ B := fun z hz => (mem_filter.mp hz).1
  have hpW : ∀ z ∈ W, G.Adj p z := fun z hz => (mem_filter.mp hz).2
  have hvN : ∀ a ∈ V, a ∈ N := fun a ha => mem_of_mem_erase ha
  have hvp : ∀ a ∈ V, a ≠ p := fun a ha => (mem_erase.mp ha).1
  intro x hx y hy z hz ht
  have hOne : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ W,
      G.Adj a b → G.Adj a c → G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    have hpair := equal_pair_of_card_two (hB c (hwB c hc)).1
      (mem_filter.mpr ⟨hvN a ha, hac.symm⟩) (mem_filter.mpr ⟨hvN b hb, hbc.symm⟩) hab.ne
    have hmem : p ∈ N.filter (G.Adj c) := mem_filter.mpr ⟨hpN, (hpW c hc).symm⟩
    rw [hpair] at hmem
    simp [Ne.symm (hvp a ha), Ne.symm (hvp b hb)] at hmem
  have hTwo : ∀ a ∈ V, ∀ b ∈ W, ∀ c ∈ W,
      G.Adj a b → G.Adj a c → G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    have hpair := equal_pair_of_card_two (hB b (hwB b hb)).1
      (mem_filter.mpr ⟨hvN a ha, hab.symm⟩)
      (mem_filter.mpr ⟨hpN, (hpW b hb).symm⟩) (hvp a ha)
    have hap : G.Adj a p := by
      have hpos := (hB b (hwB b hb)).2
      rw [hpair] at hpos
      by_contra h
      have hzero : twiceEdges G ({a, p} : Finset (Fin m)) = 0 := by
        apply sum_eq_zero
        intro u hu
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨hv, huv⟩ := mem_filter.mp hv
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact G.irrefl huv
        · exact h huv
        · exact h huv.symm
        · exact G.irrefl huv
      omega
    exact no_tri_of_adj_cliqueFree4 hG p (S := insert a W)
      (fun v hv => by
        rcases mem_insert.mp hv with rfl | hv
        · exact hap.symm
        · exact hpW v hv)
      a (mem_insert_self _ _) b (mem_insert_of_mem hb) c (mem_insert_of_mem hc) ⟨hab, hac, hbc⟩
  change x ∈ V ∪ W at hx
  change y ∈ V ∪ W at hy
  change z ∈ V ∪ W at hz
  obtain ⟨hxy, hxz, hyz⟩ := ht
  rcases mem_union.mp hx with hx | hx <;>
    rcases mem_union.mp hy with hy | hy <;>
    rcases mem_union.mp hz with hz | hz
  · exact hN x (hvN x hx) y (hvN y hy) z (hvN z hz) ⟨hxy, hxz, hyz⟩
  · exact hOne x hx y hy z hz hxy hxz hyz
  · exact hOne x hx z hz y hy hxz hxy hyz.symm
  · exact hTwo x hx y hy z hz hxy hxz hyz
  · exact hOne y hy z hz x hx hyz hxy.symm hxz.symm
  · exact hTwo y hy x hx z hz hxy.symm hyz hxz
  · exact hTwo z hz x hx y hy hxz.symm hyz.symm hxy
  · exact no_tri_of_adj_cliqueFree4 hG p hpW x hx y hy z hz ⟨hxy, hxz, hyz⟩

private lemma count_two_neighbor_rows {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N B : Finset (Fin m)} (hN : NoTriangle G N) (hNB : Disjoint N B)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z))) :
    2 * B.card ≤ N.card * (17 - N.card) := by
  have hrow : ∀ p ∈ N, (B.filter (G.Adj p)).card ≤ 17 - N.card := by
    intro p hp
    have h := card_triangle_free_le halpha (two_neighbor_swap hG hN hB p hp)
    rw [card_union_of_disjoint (Disjoint.mono (erase_subset _ _) (filter_subset _ _) hNB),
      card_erase_of_mem hp] at h
    have hn : 0 < N.card := card_pos.mpr ⟨p, hp⟩
    omega
  calc
    2 * B.card = ∑ z ∈ B, (N.filter (G.Adj z)).card := by
      calc
        2 * B.card = ∑ _z ∈ B, 2 := by simp [mul_comm]
        _ = _ := sum_congr rfl (fun z hz => (hB z hz).1.symm)
    _ = ∑ p ∈ N, (B.filter (G.Adj p)).card := by
      simp_rw [card_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun p _ => sum_congr rfl (fun z _ => by
        by_cases h : G.Adj p z
        · simp [h, h.symm]
        · simp [h, show ¬ G.Adj z p from fun hzp => h hzp.symm]))
    _ ≤ N.card * (17 - N.card) := by
      simpa only [sum_const, smul_eq_mul] using sum_le_sum hrow

/-- Greedy maximal independent set: every vertex in `S \ I` has a neighbor in `I`. -/
private lemma exists_maximal_indep {m : ℕ} (G : SimpleGraph (Fin m)) :
    ∀ (k : ℕ) (S : Finset (Fin m)), S.card ≤ k →
      ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
        (∀ v ∈ S \ I, ∃ u ∈ I, G.Adj u v) := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have hE : S = ∅ := card_eq_zero.mp (by omega)
    subst hE
    exact ⟨∅, subset_rfl, by simp, by simp⟩
  | succ k ih =>
    intro S hS
    by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      let S' := (S.erase x).filter (fun y => ¬ G.Adj x y)
      have hS'sub : S' ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      have hS'card : S'.card ≤ k := by
        have h1 : S'.card ≤ (S.erase x).card := card_le_card (filter_subset _ _)
        rw [card_erase_of_mem hx] at h1
        omega
      obtain ⟨I', hI'sub, hI'ind, hI'dom⟩ := ih S' hS'card
      refine ⟨insert x I', insert_subset hx (hI'sub.trans hS'sub), ?_, ?_⟩
      · intro u hu v hv
        rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
        · exact G.loopless.irrefl _
        · exact (mem_filter.mp (hI'sub hv')).2
        · exact fun h => (mem_filter.mp (hI'sub hu')).2 h.symm
        · exact hI'ind u hu' v hv'
      · intro v hv
        obtain ⟨hvS, hvNotI⟩ := mem_sdiff.mp hv
        have hvx : v ≠ x := fun h => hvNotI (h ▸ mem_insert_self _ _)
        have hvNotI' : v ∉ I' := fun h => hvNotI (mem_insert_of_mem h)
        by_cases hadj : G.Adj x v
        · exact ⟨x, mem_insert_self _ _, hadj⟩
        · have hvS' : v ∈ S' \ I' := mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨hvx, hvS⟩, hadj⟩, hvNotI'⟩
          obtain ⟨u, hu, huv⟩ := hI'dom v hvS'
          exact ⟨u, mem_insert_of_mem hu, huv⟩
    · have hE : S = ∅ := not_nonempty_iff_eq_empty.mp hne
      subst hE
      exact ⟨∅, subset_rfl, by simp, by simp⟩

/-- Bipartite zero-neighbor outsider bound: `2 * |U₀| ≤ (17 - d)(16 - d)`.
Taking maximal independent sets `I₁ ⊆ U₀` and `I₂ ⊆ U₀ \ I₁` gives a bipartite (hence
triangle-free) set `I₁ ∪ I₂ ⊆ U₀` disjoint from `N` with no edges to `N`, forcing
`|I₁| + |I₂| ≤ 16 - d` while bounding `|U₀|` simultaneously by `r * |I₁|` and
`|I₁| + (r - 1) * |I₂|` (where `r = 17 - d`). -/
private lemma zero_nbr_bipartite_le {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N R : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R)
    (hd : N.card ≤ 16) :
    2 * (R.filter (fun z => (N.filter (G.Adj z)).card = 0)).card ≤
      (17 - N.card) * (16 - N.card) := by
  let U₀ := R.filter (fun z => (N.filter (G.Adj z)).card = 0)
  let r := 17 - N.card
  change 2 * U₀.card ≤ r * (16 - N.card)
  have hU₀_no_tri : ∀ T ⊆ U₀, NoTriangle G T → T.card ≤ r - 1 := by
    intro T hTsub hTtri
    have hNTdisj : Disjoint N T := Disjoint.mono_right (hTsub.trans (filter_subset _ _)) hNR
    have hnoEdge : ∀ a ∈ N, ∀ b ∈ T, ¬ G.Adj a b := by
      intro a ha b hb hab
      have h0 := (mem_filter.mp (hTsub hb)).2
      have hpos := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩⟩
      omega
    have hUnionTri : NoTriangle G (N ∪ T) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      rcases mem_union.mp ha with ha | ha <;>
        rcases mem_union.mp hb with hb | hb <;>
        rcases mem_union.mp hc with hc | hc
      · exact hN a ha b hb c hc ⟨hab, hac, hbc⟩
      · exact hnoEdge a ha c hc hac
      · exact hnoEdge a ha b hb hab
      · exact hnoEdge a ha b hb hab
      · exact hnoEdge b hb a ha hab.symm
      · exact hnoEdge b hb a ha hab.symm
      · exact hnoEdge c hc a ha hac.symm
      · exact hTtri a ha b hb c hc ⟨hab, hac, hbc⟩
    have hle := card_triangle_free_le halpha hUnionTri
    rw [card_union_of_disjoint hNTdisj] at hle
    omega
  have hdeg : ∀ x ∈ U₀, (U₀.filter (G.Adj x)).card ≤ r - 1 := by
    intro x _
    exact hU₀_no_tri (U₀.filter (G.Adj x)) (filter_subset _ _)
      (no_tri_of_adj_cliqueFree4 hG x (fun y hy => (mem_filter.mp hy).2))
  obtain ⟨I₁, hI₁sub, hI₁ind, hI₁dom⟩ := exists_maximal_indep G U₀.card U₀ le_rfl
  let U₁ := U₀ \ I₁
  have hU₁cov : U₁ ⊆ I₁.biUnion (fun u => U₀.filter (G.Adj u)) := by
    intro v hv
    obtain ⟨u, hu, huv⟩ := hI₁dom v hv
    exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨(mem_sdiff.mp hv).1, huv⟩⟩
  have hU₁le : U₁.card ≤ I₁.card * (r - 1) := by
    calc U₁.card
        ≤ (I₁.biUnion (fun u => U₀.filter (G.Adj u))).card := card_le_card hU₁cov
      _ ≤ ∑ u ∈ I₁, (U₀.filter (G.Adj u)).card := card_biUnion_le
      _ ≤ ∑ _u ∈ I₁, (r - 1) := sum_le_sum fun u hu => hdeg u (hI₁sub hu)
      _ = I₁.card * (r - 1) := by rw [sum_const, smul_eq_mul]
  have hU₀_eq : U₁.card + I₁.card = U₀.card := card_sdiff_add_card_eq_card hI₁sub
  have hB1 : U₀.card ≤ I₁.card * r := by
    have : I₁.card * r = I₁.card * (r - 1) + I₁.card := by
      have hr : 1 ≤ r := by omega
      calc I₁.card * r = I₁.card * ((r - 1) + 1) := by rw [Nat.sub_add_cancel hr]
        _ = I₁.card * (r - 1) + I₁.card := by ring
    omega
  by_cases hr1 : r = 1
  · have hI₁0 : I₁.card = 0 := by
      have := hU₀_no_tri I₁ hI₁sub (fun a ha b hb _ _ ⟨hab, _, _⟩ => hI₁ind a ha b hb hab)
      omega
    rw [hI₁0] at hB1; omega
  · have hdeg1 : ∀ v ∈ U₁, (U₁.filter (G.Adj v)).card ≤ r - 2 := by
      intro v hv
      obtain ⟨u, hu, huv⟩ := hI₁dom v hv
      have huNot : u ∉ U₁.filter (G.Adj v) := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hu
      have hsub : insert u (U₁.filter (G.Adj v)) ⊆ U₀.filter (G.Adj v) := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hI₁sub hu, huv.symm⟩
        · exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1, (mem_filter.mp hx).2⟩
      have hc := card_le_card hsub
      rw [card_insert_of_notMem huNot] at hc
      have hvdeg := hdeg v (mem_sdiff.mp hv).1
      omega
    obtain ⟨I₂, hI₂sub, hI₂ind, hI₂dom⟩ := exists_maximal_indep G U₁.card U₁ le_rfl
    have hU₂cov : U₁ \ I₂ ⊆ I₂.biUnion (fun u => U₁.filter (G.Adj u)) := by
      intro v hv
      obtain ⟨u, hu, huv⟩ := hI₂dom v hv
      exact mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨(mem_sdiff.mp hv).1, huv⟩⟩
    have hU₂le : (U₁ \ I₂).card ≤ I₂.card * (r - 2) := by
      calc (U₁ \ I₂).card
          ≤ (I₂.biUnion (fun u => U₁.filter (G.Adj u))).card := card_le_card hU₂cov
        _ ≤ ∑ u ∈ I₂, (U₁.filter (G.Adj u)).card := card_biUnion_le
        _ ≤ ∑ _u ∈ I₂, (r - 2) := sum_le_sum fun u hu => hdeg1 u (hI₂sub hu)
        _ = I₂.card * (r - 2) := by rw [sum_const, smul_eq_mul]
    have hU₁_eq : (U₁ \ I₂).card + I₂.card = U₁.card := card_sdiff_add_card_eq_card hI₂sub
    have hB2 : U₀.card ≤ I₁.card + I₂.card * (r - 1) := by
      have : I₂.card * (r - 1) = I₂.card * (r - 2) + I₂.card := by
        have hr2 : 2 ≤ r := by omega
        calc I₂.card * (r - 1) = I₂.card * ((r - 2) + 1) := by congr 1; omega
          _ = I₂.card * (r - 2) + I₂.card := by ring
      omega
    have hDisj12 : Disjoint I₁ I₂ :=
      Disjoint.mono_right hI₂sub disjoint_sdiff_self_right
    have hBipTri : NoTriangle G (I₁ ∪ I₂) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      rcases mem_union.mp ha with ha | ha <;>
        rcases mem_union.mp hb with hb | hb <;>
        rcases mem_union.mp hc with hc | hc
      · exact hI₁ind a ha b hb hab
      · exact hI₁ind a ha b hb hab
      · exact hI₁ind a ha c hc hac
      · exact hI₂ind b hb c hc hbc
      · exact hI₁ind b hb c hc hbc
      · exact hI₂ind a ha c hc hac
      · exact hI₂ind a ha b hb hab
      · exact hI₂ind a ha b hb hab
    have hSum12 : I₁.card + I₂.card ≤ r - 1 := by
      have h := hU₀_no_tri (I₁ ∪ I₂) (union_subset hI₁sub (hI₂sub.trans sdiff_subset)) hBipTri
      rw [card_union_of_disjoint hDisj12] at h
      exact h
    have hr16 : 16 - N.card = r - 1 := by omega
    rw [hr16]
    have hcomb : (2 * (r - 1)) * U₀.card ≤ r * (r - 1) * (r - 1) := by
      obtain ⟨s, hs⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      have hI₁le : I₁.card ≤ s + 1 := by omega
      have hI₂le : I₂.card ≤ s + 1 - I₁.card := by omega
      obtain ⟨t, ht⟩ : ∃ t, I₁.card + t = s + 1 := ⟨s + 1 - I₁.card, by omega⟩
      have h1 : s * U₀.card ≤ s * (I₁.card * (s + 2)) := Nat.mul_le_mul_left _ (by rwa [hs] at hB1)
      have h2 : (s + 2) * U₀.card ≤ (s + 2) * (I₁.card + t * (s + 1)) := by
        have hB2' : U₀.card ≤ I₁.card + t * (s + 1) := by
          have : r - 1 = s + 1 := by omega
          rw [this] at hB2
          have : I₂.card ≤ t := by omega
          nlinarith
        exact Nat.mul_le_mul_left _ hB2'
      have hsub1 : r - 1 = s + 1 := by omega
      have hsum : 2 * (s + 1) * U₀.card ≤ s * (I₁.card * (s + 2)) + (s + 2) * (I₁.card + t * (s + 1)) := by
        have : 2 * (s + 1) * U₀.card = s * U₀.card + (s + 2) * U₀.card := by ring
        omega
      have hfac : s * (I₁.card * (s + 2)) + (s + 2) * (I₁.card + t * (s + 1)) =
          (s + 2) * (I₁.card + t) * (s + 1) := by ring
      rw [hsub1, hs]
      rw [hfac, ht] at hsum
      exact hsum
    have hpos : 0 < r - 1 := by omega
    exact Nat.le_of_mul_le_mul_right (by linarith : (2 * U₀.card) * (r - 1) ≤ (r * (r - 1)) * (r - 1)) hpos

private lemma outsider_charge_A {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N R A : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R)
    (hAR : A ⊆ R)
    (hA : ∀ z ∈ A, 2 ≤ (N.filter (G.Adj z)).card ∧
      0 < twiceEdges G (N.filter (G.Adj z))) :
    2 * (3 * A.card) ≤ 2 * (∑ z ∈ A, (N.filter (G.Adj z)).card) +
      N.card * (17 - N.card) := by
  let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
  let B := A.filter (fun z => kz z = 2)
  have hB : ∀ z ∈ B, kz z = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)) := fun z hz =>
    ⟨(mem_filter.mp hz).2, (hA z (mem_filter.mp hz).1).2⟩
  have hcount := count_two_neighbor_rows hG halpha hN
    (Disjoint.mono_right ((filter_subset _ _).trans hAR) hNR) hB
  change 2 * B.card ≤ N.card * (17 - N.card) at hcount
  have hpoint : ∀ z ∈ A, 3 ≤ kz z + if kz z = 2 then 1 else 0 := by
    intro z hz
    have hmin := (hA z hz).1
    change 2 ≤ kz z at hmin
    split <;> omega
  have hsum : 3 * A.card ≤ (∑ z ∈ A, kz z) + B.card := by
    have h := sum_le_sum hpoint
    simp only [sum_const, smul_eq_mul, sum_add_distrib] at h
    rw [← card_filter] at h
    simpa [B, mul_comm] using h
  dsimp only [kz] at hsum
  omega

set_option maxHeartbeats 800000 in
private lemma local_count {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 92 ≤ m)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 16)
    (halpha : AllHaveTriangle G) (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let T := twiceEdges G N
    let S := ∑ z ∈ (univ.erase w) \ N, twiceEdges G (N.filter (G.Adj z))
    40 * T + S + 30 * N.card ≤ 2865 := by
  have hsetup := local_peeling_setup_gen (k := 16) (by omega) hG hdegree halpha w
  dsimp only at hsetup ⊢
  let N := univ.filter (G.Adj w)
  let R := (univ.erase w) \ N
  let T := twiceEdges G N
  let E : Fin m → ℕ := fun z => twiceEdges G (N.filter (G.Adj z))
  let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
  let S := ∑ z ∈ R, E z
  let A := R.filter (fun z => 0 < E z)
  let d := N.card
  change 40 * T + S + 30 * d ≤ 2865
  change (2 * T ≤ d * d) ∧ Even T ∧ (S = ∑ z ∈ A, E z) ∧ Even S ∧
    ((∑ z ∈ R, kz z) + T ≤ 15 * d) ∧ (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * E z ≤ kz z * kz z) ∧ (∀ z ∈ R, E z ≤ T) ∧
    (∀ z ∈ R, Even (E z)) ∧ _ at hsetup
  obtain ⟨hMantelT, hEvenT, hS, _, hcross, hmin, hMantelE, hEt, _, hRam⟩ := hsetup
  change ∀ r4 : ℕ, (∀ U : Finset (Fin m), r4 ≤ U.card →
    ∃ I ⊆ U, I.card = (17 : ℕ) - d ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
    m ≤ d + A.card + r4 at hRam
  have hd : d ≤ 16 := hdegree w
  have hkz : ∀ z, kz z ≤ d := fun z => card_le_card (filter_subset _ _)
  by_cases hd10 : d ≤ 10
  · have hd2 : d * d ≤ 100 := Nat.mul_le_mul hd10 hd10
    have hT : T ≤ 50 := by omega
    have hpoint : ∀ z ∈ R, 2 * E z ≤ 10 * kz z := fun z hz =>
      (hMantelE z hz).trans (Nat.mul_le_mul_right _ ((hkz z).trans hd10))
    have hSbound : 2 * S ≤ 10 * ∑ z ∈ R, kz z := by
      simp only [S, mul_sum]; exact sum_le_sum hpoint
    omega
  · have hA : (d = 11 → 29 ≤ A.card) ∧ (d = 12 → 48 ≤ A.card) ∧
        (d = 13 → 61 ≤ A.card) ∧ (d = 14 → 69 ≤ A.card) ∧
        (d = 15 → 73 ≤ A.card) ∧ (d = 16 → 75 ≤ A.card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro he; have h := hRam 52 (fun U hU => by rw [he]; exact ramsey_4_6 hG U hU); omega
      · intro he; have h := hRam 32 (fun U hU => by rw [he]; exact ramsey_4_5 hG U hU); omega
      · intro he; have h := hRam 18 (fun U hU => by rw [he]; exact ramsey_4_4 hG U hU); omega
      · intro he; have h := hRam 9 (fun U hU => by rw [he]; exact ramsey_4_3 hG U hU); omega
      · intro he; have h := hRam 4 (fun U hU => by rw [he]; exact ramsey_4_2 hG U hU); omega
      · intro he; have h := hRam 1 (fun U hU => by rw [he]; exact ramsey_4_1 G U hU); omega
    have hN : NoTriangle G N :=
      no_tri_of_adj_cliqueFree4 hG w (fun x hx => (mem_filter.mp hx).2)
    have hcharge := outsider_charge_A hG halpha hN disjoint_sdiff_self_right (filter_subset _ _)
      (fun z hz => ⟨hmin z hz, (mem_filter.mp hz).2⟩)
    change 2 * (3 * A.card) ≤ 2 * (∑ z ∈ A, kz z) + d * (17 - d) at hcharge
    let U₀ := R.filter (fun z => kz z = 0)
    have hU₀ : 2 * U₀.card ≤ (17 - d) * (16 - d) :=
      zero_nbr_bipartite_le hG halpha hN disjoint_sdiff_self_right hd
    have hDisjAU₀ : Disjoint A U₀ := by
      rw [Finset.disjoint_left]
      intro z hzA hzU
      have h2 := hmin z hzA
      have h0 := (mem_filter.mp hzU).2
      omega
    have hRcard : R.card = m - 1 - d := by
      have hwN : w ∉ N := fun h => G.loopless.irrefl w (mem_filter.mp h).2
      have hNsub : N ⊆ univ.erase w := fun x hx =>
        mem_erase.mpr ⟨fun h => hwN (h ▸ hx), mem_univ x⟩
      rw [card_sdiff, inter_eq_left.mpr hNsub, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
    have hAUsub : A ∪ U₀ ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
    have hPosCard : (R \ (A ∪ U₀)).card + A.card + U₀.card = m - 1 - d := by
      have h1 := card_sdiff_add_card_eq_card hAUsub
      rw [card_union_of_disjoint hDisjAU₀, hRcard] at h1
      omega
    have hPosSum : (R \ (A ∪ U₀)).card ≤ ∑ z ∈ R \ A, kz z := by
      calc (R \ (A ∪ U₀)).card
          = ∑ _z ∈ R \ (A ∪ U₀), 1 := by simp
        _ ≤ ∑ z ∈ R \ (A ∪ U₀), kz z := by
            refine sum_le_sum fun z hz => ?_
            have hzR : z ∈ R := (mem_sdiff.mp hz).1
            have hzNotU : z ∉ U₀ := fun hu => (mem_sdiff.mp hz).2 (mem_union_right _ hu)
            have hne0 : kz z ≠ 0 := fun h0 => hzNotU (mem_filter.mpr ⟨hzR, h0⟩)
            omega
        _ ≤ ∑ z ∈ R \ A, kz z := by
            refine sum_le_sum_of_subset ?_
            intro z hz
            exact mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, fun ha => (mem_sdiff.mp hz).2 (mem_union_left _ ha)⟩
    have hSplitSum : (∑ z ∈ R \ A, kz z) + (∑ z ∈ A, kz z) = ∑ z ∈ R, kz z :=
      Finset.sum_sdiff (filter_subset _ _)
    have hSumA : (∑ z ∈ A, kz z) + (R \ (A ∪ U₀)).card + T ≤ 15 * d := by omega
    obtain ⟨qT, hqT⟩ := hEvenT
    have hTmax : T ≤ 60 := by
      interval_cases d <;> simp_all <;> omega
    have hpt : ∀ z ∈ A, E z + 12 ≤ 7 * kz z := by
      intro z hz
      have hzR := (mem_filter.mp hz).1
      have hmantel := hMantelE z hzR
      have hlo := hmin z hz
      have hle := hEt z hzR
      have hkd := hkz z
      by_cases hsmall : kz z ≤ 11
      · interval_cases kz z <;> omega
      · omega
    have htotal : S + 12 * A.card ≤ 7 * ∑ z ∈ A, kz z := by
      calc S + 12 * A.card = ∑ z ∈ A, (E z + 12) := by
            rw [hS, sum_add_distrib, sum_const, smul_eq_mul, mul_comm A.card 12]
        _ ≤ 7 * ∑ z ∈ A, kz z := by rw [mul_sum]; exact sum_le_sum hpt
    interval_cases d <;> simp_all <;> omega

private lemma triangle_lower_bound {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 92 ≤ m) (hn : m ≤ 101)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 16 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) :
    2865 * m < 300 * (G.cliqueFinset 3).card := by
  have h := hcount 31 32 (by omega) (by omega) (fun t ht => by omega)
  have h31 : (31 : ℕ).choose 3 = 4495 := by decide
  have h92 : (92 : ℕ).choose 3 = 125580 := by decide
  have h93 : (93 : ℕ).choose 3 = 129766 := by decide
  have h94 : (94 : ℕ).choose 3 = 134044 := by decide
  have h95 : (95 : ℕ).choose 3 = 138415 := by decide
  have h96 : (96 : ℕ).choose 3 = 142880 := by decide
  have h97 : (97 : ℕ).choose 3 = 147440 := by decide
  have h98 : (98 : ℕ).choose 3 = 152096 := by decide
  have h99 : (99 : ℕ).choose 3 = 156849 := by decide
  have h100 : (100 : ℕ).choose 3 = 161700 := by decide
  have h101 : (101 : ℕ).choose 3 = 166650 := by decide
  interval_cases m
  · rw [h92, h31] at h; omega
  · rw [h93, h31] at h; omega
  · rw [h94, h31] at h; omega
  · rw [h95, h31] at h; omega
  · rw [h96, h31] at h; omega
  · rw [h97, h31] at h; omega
  · rw [h98, h31] at h; omega
  · rw [h99, h31] at h; omega
  · rw [h100, h31] at h; omega
  · rw [h101, h31] at h; omega

private lemma threshold_bound {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 92 ≤ m) (hn : m ≤ 101)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 16)
    (halpha : AllHaveTriangle G)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 16 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hLower := triangle_lower_bound hm hn hcount
  have hT := sum_link_ordered_edges_eq_six_tri G
  have hS := sum_twoS_lower_r5 hG
  have hUpper : (∑ w : Fin m, (40 * twiceEdges G (univ.filter (G.Adj w)) +
      (∑ z ∈ (univ.erase w) \ univ.filter (G.Adj w),
        twiceEdges G ((univ.filter (G.Adj w)).filter (G.Adj z))) +
      30 * (univ.filter (G.Adj w)).card)) ≤ 2865 * m := by
    calc _ ≤ ∑ _w : Fin m, (2865 : ℕ) := sum_le_sum fun w _ => local_count hm hG hdegree halpha w
      _ = 2865 * m := by simp [mul_comm]
  simp_rw [sum_add_distrib, ← mul_sum] at hUpper
  dsimp only [twiceEdges] at hUpper
  dsimp only at hT hS
  omega

end Threshold17

end

namespace R317Witness

open Finset SimpleGraph
open scoped Classical

/-- Connection set `S` on `ℤ/91ℤ` (16 elements, symmetric, triangle-free, `2, 5 ∈ S`). -/
private def S_mask : ℕ := 0x24020410220604408204024

private def rows1 : Array ℕ := #[
  0x24020410220604408204024, 0x48040820440c08810408048, 0x10081040881811020810091,
  0x20102081103022041020122, 0x40204102206044082040244, 0x40820440c088104080489,
  0x810408818110208100912, 0x1020811030220410201224, 0x2041022060440820402448,
  0x40820440c0881040804890, 0x8104088181102081009120, 0x10208110302204102012240,
  0x20410220604408204024480, 0x40820440c08810408048900, 0x1040881811020810091201,
  0x2081103022041020122402, 0x4102206044082040244804, 0x820440c088104080489008,
  0x10408818110208100912010, 0x20811030220410201224020, 0x41022060440820402448040,
  0x20440c0881040804890081, 0x4088181102081009120102, 0x8110302204102012240204,
  0x10220604408204024480408, 0x20440c08810408048900810, 0x40881811020810091201020,
  0x1103022041020122402041, 0x2206044082040244804082, 0x440c088104080489008104,
  0x8818110208100912010208, 0x11030220410201224020410, 0x22060440820402448040820,
  0x440c0881040804890081040, 0x8181102081009120102081, 0x10302204102012240204102,
  0x20604408204024480408204, 0x40c08810408048900810408, 0x1811020810091201020811,
  0x3022041020122402041022, 0x6044082040244804082044, 0xc088104080489008104088,
  0x18110208100912010208110, 0x30220410201224020410220, 0x60440820402448040820440,
  0x40881040804890081040881, 0x1102081009120102081103, 0x2204102012240204102206,
  0x440820402448040820440c, 0x8810408048900810408818, 0x11020810091201020811030,
  0x22041020122402041022060, 0x440820402448040820440c0, 0x8104080489008104088181,
  0x10208100912010208110302, 0x20410201224020410220604, 0x40820402448040820440c08,
  0x1040804890081040881811, 0x2081009120102081103022, 0x4102012240204102206044,
  0x820402448040820440c088, 0x10408048900810408818110, 0x20810091201020811030220,
  0x41020122402041022060440, 0x20402448040820440c0881, 0x4080489008104088181102,
  0x8100912010208110302204, 0x10201224020410220604408, 0x20402448040820440c08810,
  0x40804890081040881811020, 0x1009120102081103022041, 0x2012240204102206044082,
  0x402448040820440c088104, 0x8048900810408818110208, 0x10091201020811030220410,
  0x20122402041022060440820, 0x402448040820440c0881040, 0x489008104088181102081,
  0x912010208110302204102, 0x1224020410220604408204, 0x2448040820440c08810408,
  0x4890081040881811020810, 0x9120102081103022041020, 0x12240204102206044082040,
  0x2448040820440c088104080, 0x48900810408818110208100, 0x11201020811030220410201,
  0x22402041022060440820402, 0x448040820440c0881040804, 0x9008104088181102081009,
  0x12010208110302204102012
]

private def rows3 : Array ℕ := #[
  0x64020410220604408204026, 0x48040820440c0881040804d, 0x1008104088181102081009b,
  0x20102081103022041020136, 0x4020410220604408204026c, 0x40820440c0881040804d9,
  0x8104088181102081009b2, 0x1020811030220410201364, 0x20410220604408204026c8,
  0x40820440c0881040804d90, 0x8104088181102081009b20, 0x10208110302204102013640,
  0x20410220604408204026c80, 0x40820440c0881040804d900, 0x104088181102081009b201,
  0x2081103022041020136402, 0x410220604408204026c804, 0x820440c0881040804d9008,
  0x104088181102081009b2010, 0x20811030220410201364020, 0x410220604408204026c8040,
  0x20440c0881040804d90081, 0x4088181102081009b20102, 0x8110302204102013640204,
  0x10220604408204026c80408, 0x20440c0881040804d900810, 0x4088181102081009b201020,
  0x1103022041020136402041, 0x220604408204026c804082, 0x440c0881040804d9008104,
  0x88181102081009b2010208, 0x11030220410201364020410, 0x220604408204026c8040820,
  0x440c0881040804d90081040, 0x8181102081009b20102081, 0x10302204102013640204102,
  0x20604408204026c80408204, 0x40c0881040804d900810408, 0x181102081009b201020811,
  0x3022041020136402041022, 0x604408204026c804082044, 0xc0881040804d9008104088,
  0x181102081009b2010208110, 0x30220410201364020410220, 0x604408204026c8040820440,
  0x40881040804d90081040881, 0x1102081009b20102081103, 0x2204102013640204102206,
  0x4408204026c8040820440c, 0x881040804d900810408818, 0x1102081009b201020811030,
  0x22041020136402041022060, 0x4408204026c8040820440c0, 0x81040804d9008104088181,
  0x102081009b2010208110302, 0x20410201364020410220604, 0x408204026c8040820440c08,
  0x1040804d90081040881811, 0x2081009b20102081103022, 0x4102013640204102206044,
  0x8204026c8040820440c088, 0x1040804d900810408818110, 0x2081009b201020811030220,
  0x41020136402041022060440, 0x204026c8040820440c0881, 0x40804d9008104088181102,
  0x81009b2010208110302204, 0x10201364020410220604408, 0x204026c8040820440c08810,
  0x40804d90081040881811020, 0x1009b20102081103022041, 0x2013640204102206044082,
  0x4026c8040820440c088104, 0x804d900810408818110208, 0x1009b201020811030220410,
  0x20136402041022060440820, 0x4026c8040820440c0881040, 0x4d9008104088181102081,
  0x9b2010208110302204102, 0x1364020410220604408204, 0x26c8040820440c08810408,
  0x4d90081040881811020810, 0x9b20102081103022041020, 0x13640204102206044082040,
  0x26c8040820440c088104080, 0x4d900810408818110208100, 0x1b201020811030220410201,
  0x36402041022060440820402, 0x6c8040820440c0881040804, 0x59008104088181102081009,
  0x32010208110302204102013
]

private def rows4 : Array ℕ := #[
  0x7402041022060440820402e, 0x68040820440c0881040805d, 0x500810408818110208100bb,
  0x20102081103022041020177, 0x402041022060440820402ee, 0x40820440c0881040805dd,
  0x810408818110208100bba, 0x1020811030220410201774, 0x2041022060440820402ee8,
  0x40820440c0881040805dd0, 0x810408818110208100bba0, 0x10208110302204102017740,
  0x2041022060440820402ee80, 0x40820440c0881040805dd00, 0x10408818110208100bba01,
  0x2081103022041020177402, 0x41022060440820402ee804, 0x820440c0881040805dd008,
  0x10408818110208100bba010, 0x20811030220410201774020, 0x41022060440820402ee8040,
  0x20440c0881040805dd0081, 0x408818110208100bba0102, 0x8110302204102017740204,
  0x1022060440820402ee80408, 0x20440c0881040805dd00810, 0x408818110208100bba01020,
  0x1103022041020177402041, 0x22060440820402ee804082, 0x440c0881040805dd008104,
  0x8818110208100bba010208, 0x11030220410201774020410, 0x22060440820402ee8040820,
  0x440c0881040805dd0081040, 0x818110208100bba0102081, 0x10302204102017740204102,
  0x2060440820402ee80408204, 0x40c0881040805dd00810408, 0x18110208100bba01020811,
  0x3022041020177402041022, 0x60440820402ee804082044, 0xc0881040805dd008104088,
  0x18110208100bba010208110, 0x30220410201774020410220, 0x60440820402ee8040820440,
  0x40881040805dd0081040881, 0x110208100bba0102081103, 0x2204102017740204102206,
  0x440820402ee8040820440c, 0x881040805dd00810408818, 0x110208100bba01020811030,
  0x22041020177402041022060, 0x440820402ee8040820440c0, 0x81040805dd008104088181,
  0x10208100bba010208110302, 0x20410201774020410220604, 0x40820402ee8040820440c08,
  0x1040805dd0081040881811, 0x208100bba0102081103022, 0x4102017740204102206044,
  0x820402ee8040820440c088, 0x1040805dd00810408818110, 0x208100bba01020811030220,
  0x41020177402041022060440, 0x20402ee8040820440c0881, 0x40805dd008104088181102,
  0x8100bba010208110302204, 0x10201774020410220604408, 0x20402ee8040820440c08810,
  0x40805dd0081040881811020, 0x100bba0102081103022041, 0x2017740204102206044082,
  0x402ee8040820440c088104, 0x805dd00810408818110208, 0x100bba01020811030220410,
  0x20177402041022060440820, 0x402ee8040820440c0881040, 0x5dd008104088181102081,
  0xbba010208110302204102, 0x1774020410220604408204, 0x2ee8040820440c08810408,
  0x5dd0081040881811020810, 0xbba0102081103022041020, 0x17740204102206044082040,
  0x2ee8040820440c088104080, 0x5dd00810408818110208100, 0x3ba01020811030220410201,
  0x77402041022060440820402, 0x6e8040820440c0881040805, 0x5d00810408818110208100b,
  0x3a010208110302204102017
]

private def R1 (v : ℕ) : ℕ := rows1[v]?.getD 0
private def R3 (v : ℕ) : ℕ := rows3[v]?.getD 0
private def R4 (v : ℕ) : ℕ := rows4[v]?.getD 0

private def t1 (i j : Fin 91) : Bool := (R1 i.val).testBit j.val

private def sub91 (a b : ℕ) : ℕ := (a + 91 - b) % 91
private def add91 (a b : ℕ) : ℕ := (a + b) % 91

private lemma sub91_lt (a b : ℕ) : sub91 a b < 91 := Nat.mod_lt _ (by omega)

private lemma add91_sub91 (a d : ℕ) (ha : a < 91) (hd : d < 91) :
    add91 (sub91 a d) d = a := by
  unfold add91 sub91; omega

private lemma sub91_sub91 (a b d : ℕ) (ha : a < 91) (hb : b < 91) (hd : d < 91) :
    sub91 (sub91 a d) (sub91 b d) = sub91 a b := by
  unfold sub91
  by_cases had : d ≤ a <;> by_cases hbd : d ≤ b
  · have h1 : (a + 91 - d) % 91 = a - d := by omega
    have h2 : (b + 91 - d) % 91 = b - d := by omega
    rw [h1, h2]; congr 1; omega
  · have h1 : (a + 91 - d) % 91 = a - d := by omega
    have h2 : (b + 91 - d) % 91 = b + 91 - d := by omega
    rw [h1, h2]; omega
  · have h1 : (a + 91 - d) % 91 = a + 91 - d := by omega
    have h2 : (b + 91 - d) % 91 = b - d := by omega
    rw [h1, h2]; omega
  · have h1 : (a + 91 - d) % 91 = a + 91 - d := by omega
    have h2 : (b + 91 - d) % 91 = b + 91 - d := by omega
    rw [h1, h2]; congr 1; omega

private lemma sub91_self (a : ℕ) (_ha : a < 91) : sub91 a a = 0 := by
  unfold sub91; omega

private def cdist (a b : Fin 91) : ℕ := min (sub91 a.val b.val) (sub91 b.val a.val)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t1_eq_cayley : ∀ a b : Fin 91, t1 a b = S_mask.testBit (sub91 a.val b.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R1_symm : ∀ a b : Fin 91, (R1 a.val).testBit b.val = (R1 b.val).testBit a.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_symm : ∀ a b : Fin 91, (R3 a.val).testBit b.val = (R3 b.val).testBit a.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_symm : ∀ a b : Fin 91, (R4 a.val).testBit b.val = (R4 b.val).testBit a.val := by
  decide +kernel

private lemma R1_irrefl : ∀ a : Fin 91, (R1 a.val).testBit a.val = false := by decide +kernel
private lemma R3_irrefl : ∀ a : Fin 91, (R3 a.val).testBit a.val = false := by decide +kernel
private lemma R4_irrefl : ∀ a : Fin 91, (R4 a.val).testBit a.val = false := by decide +kernel

private def G : SimpleGraph (Fin 91) where
  Adj i j := t1 i j = true
  symm := ⟨fun i j h => by simpa [t1, R1_symm i j] using h⟩
  loopless := ⟨fun i h => by simp [t1, R1_irrefl i] at h⟩

private def shift (d x : Fin 91) : Fin 91 := ⟨sub91 x.val d.val, sub91_lt _ _⟩

private lemma shift_inj (d : Fin 91) : Function.Injective (shift d) := by
  intro x y h
  have hv : sub91 x.val d.val = sub91 y.val d.val := congrArg Fin.val h
  have := congrArg (fun z => add91 z d.val) hv
  rw [add91_sub91 x.val d.val x.isLt d.isLt, add91_sub91 y.val d.val y.isLt d.isLt] at this
  exact Fin.ext this

private lemma shift_adj (d a b : Fin 91) : t1 (shift d a) (shift d b) = t1 a b := by
  rw [t1_eq_cayley, t1_eq_cayley]
  simp only [shift, sub91_sub91 a.val b.val d.val a.isLt b.isLt d.isLt]

private lemma shift_cdist (d a b : Fin 91) : cdist (shift d a) (shift d b) = cdist a b := by
  simp only [cdist, shift, sub91_sub91 a.val b.val d.val a.isLt b.isLt d.isLt,
    sub91_sub91 b.val a.val d.val b.isLt a.isLt d.isLt]

private lemma edge_zero_disjoint : ∀ b : Fin 91, t1 0 b = true → (R1 0 &&& R1 b.val) = 0 := by
  decide +kernel

private lemma triangle_free : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  let b' := shift a b
  let c' := shift a c
  have h0b : t1 0 b' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub91_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hab
  have h0c : t1 0 c' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub91_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hac
  have hbc' : t1 b' c' = true := by rw [shift_adj]; exact hbc
  have hz := congrArg (fun m : ℕ => m.testBit c'.val) (edge_zero_disjoint b' h0b)
  change (R1 0).testBit c'.val = true at h0c
  change (R1 b'.val).testBit c'.val = true at hbc'
  simp [Nat.testBit_and, h0c, hbc'] at hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_imp : ∀ a b : Fin 91,
    (R3 a.val).testBit b.val = true → t1 a b = true ∨ (a ≠ b ∧ cdist a b < 3) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_imp : ∀ a b : Fin 91,
    (R4 a.val).testBit b.val = true → t1 a b = true ∨ (a ≠ b ∧ cdist a b < 4) := by
  decide +kernel

private def invG (g : ℕ) (x : Fin 91) : Fin 91 := ⟨sub91 g x.val, sub91_lt _ _⟩

private lemma invG_invol (g : ℕ) (hg : g < 91) (x : Fin 91) :
    invG g (invG g x) = x := by
  apply Fin.ext; simp only [invG, sub91]; omega

private lemma invG_inj (g : ℕ) (hg : g < 91) : Function.Injective (invG g) :=
  fun _ _ h => by have := congrArg (invG g) h; rwa [invG_invol g hg, invG_invol g hg] at this

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R1_inv1 : ∀ a b : Fin 91,
    (R1 (invG 1 a).val).testBit (invG 1 b).val = (R1 a.val).testBit b.val := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_inv3 : ∀ a b : Fin 91,
    (R3 (invG 3 a).val).testBit (invG 3 b).val = (R3 a.val).testBit b.val := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_inv4 : ∀ a b : Fin 91,
    (R4 (invG 4 a).val).testBit (invG 4 b).val = (R4 a.val).testBit b.val := by decide +kernel

private lemma adj_of_two : t1 0 ⟨2, by omega⟩ = true := by decide
private lemma adj_of_five : t1 0 ⟨5, by omega⟩ = true := by decide

/- Generic pure-kernel certificate verifier parameterized by a symmetric loopless row oracle `R`. -/

private def IndepR (R : ℕ → ℕ) (s : Finset (Fin 91)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (R x.val).testBit y.val = false

private def P (R : ℕ → ℕ) (m k : ℕ) : Prop :=
  ∀ s : Finset (Fin 91), (∀ x ∈ s, m.testBit x.val = true) → IndepR R s → s.card < k

private def clrBit (m v : ℕ) : ℕ := m ^^^ (m &&& 2 ^ v)

private def clrv (R : ℕ → ℕ) (m v : ℕ) : ℕ :=
  let m' := clrBit m v
  m' ^^^ (m' &&& R v)

private def rem2 (m a b : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b))
private def rem3 (m a b c : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c))
private def rem4 (m a b c d : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d))
private def rem5 (m a b c d e : ℕ) : ℕ :=
  m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d ||| 2 ^ e))

private lemma tb_clrBit {m v x : ℕ} (h : m.testBit x = true) (hx : x ≠ v) :
    (clrBit m v).testBit x = true := by
  simp [clrBit, Nat.testBit_xor, Nat.testBit_and, h, Nat.testBit_two_pow_of_ne hx.symm]

private lemma tb_clear {r q x : ℕ} (h : r.testBit x = true) (hq : q.testBit x = false) :
    (r ^^^ (r &&& q)).testBit x = true := by
  simp [Nat.testBit_xor, Nat.testBit_and, h, hq]

private lemma mem_clrv {R : ℕ → ℕ} {m v x : ℕ} (hm : m.testBit x = true) (hv : x ≠ v)
    (hn : (R v).testBit x = false) : (clrv R m v).testBit x = true :=
  tb_clear (tb_clrBit hm hv) hn

private lemma indepR_mono {R : ℕ → ℕ} {s s' : Finset (Fin 91)} (hsub : s' ⊆ s)
    (h : IndepR R s) : IndepR R s' :=
  fun x hx y hy hne => h x (hsub hx) y (hsub hy) hne

private lemma card_le_erase_add_one {s : Finset (Fin 91)} {a : Fin 91} :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]; omega

private lemma erase_val (s : Finset (Fin 91)) (v : ℕ) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ v := by
  by_cases hv : v < 91
  · refine ⟨s.erase ⟨v, hv⟩, Finset.erase_subset _ _, card_le_erase_add_one, fun x hx h => ?_⟩
    exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
  · exact ⟨s, subset_rfl, by omega, fun x _ h => hv (h ▸ x.isLt)⟩

private lemma pair_erase {R : ℕ → ℕ}
    (s : Finset (Fin 91)) (a b : ℕ) (hind : IndepR R s) (hab : (R a).testBit b = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b := by
  by_cases hvs : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := hvs
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    refine ⟨fun h => hyx (Fin.ext (h.trans hxa.symm)), fun hyb => ?_⟩
    have hfalse := hind x hx y hys hyx.symm
    rw [hxa, hyb] at hfalse
    simp [hab] at hfalse
  · push Not at hvs
    obtain ⟨s', hss, hc, hv⟩ := erase_val s b
    exact ⟨s', hss, hc, fun x hx => ⟨hvs x (hss hx), hv x hx⟩⟩

private lemma tri_erase {R : ℕ → ℕ}
    (s : Finset (Fin 91)) (a b c : ℕ) (hind : IndepR R s)
    (hab : (R a).testBit b = true) (hac : (R a).testBit c = true) (hbc : (R b).testBit c = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c := by
  by_cases ha : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := ha
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    refine ⟨fun h => hyx (Fin.ext (h.trans hxa.symm)), fun hyb => ?_, fun hyc => ?_⟩
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyb] at hf; simp [hab] at hf
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyc] at hf; simp [hac] at hf
  · push Not at ha
    obtain ⟨s', hss, hc, hv⟩ := pair_erase s b c hind hbc
    exact ⟨s', hss, hc, fun x hx => ⟨ha x (hss hx), (hv x hx).1, (hv x hx).2⟩⟩

private lemma quad_erase {R : ℕ → ℕ}
    (s : Finset (Fin 91)) (a b c d : ℕ) (hind : IndepR R s)
    (hab : (R a).testBit b = true) (hac : (R a).testBit c = true) (had : (R a).testBit d = true)
    (hbc : (R b).testBit c = true) (hbd : (R b).testBit d = true) (hcd : (R c).testBit d = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧
      ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c ∧ x.val ≠ d := by
  by_cases ha : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := ha
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    refine ⟨fun h => hyx (Fin.ext (h.trans hxa.symm)), fun hyb => ?_, fun hyc => ?_, fun hyd => ?_⟩
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyb] at hf; simp [hab] at hf
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyc] at hf; simp [hac] at hf
    · have hf := hind x hx y hys hyx.symm; rw [hxa, hyd] at hf; simp [had] at hf
  · push Not at ha
    obtain ⟨s', hss, hc, hv⟩ := tri_erase s b c d hind hbc hbd hcd
    exact ⟨s', hss, hc, fun x hx => ⟨ha x (hss hx), (hv x hx).1, (hv x hx).2.1, (hv x hx).2.2⟩⟩

private lemma c5_erase {R : ℕ → ℕ}
    (s : Finset (Fin 91)) (a b c d e : ℕ) (hind : IndepR R s)
    (hab : (R a).testBit b = true) (hbc : (R b).testBit c = true)
    (hcd : (R c).testBit d = true) (hde : (R d).testBit e = true)
    (hea : (R e).testBit a = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 2 ∧
      ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c ∧ x.val ≠ d ∧ x.val ≠ e := by
  by_cases ha : ∃ u ∈ s, u.val = a
  · obtain ⟨u, hu, hua⟩ := ha
    have hne_b : ∀ x ∈ s.erase u, x.val ≠ b := by
      intro x hx hxb
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hf := hind u hu x hxs hxu.symm; rw [hua, hxb] at hf; simp [hab] at hf
    have hne_e : ∀ x ∈ s.erase u, x.val ≠ e := by
      intro x hx hxe
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hf := hind x hxs u hu hxu; rw [hxe, hua] at hf; simp [hea] at hf
    obtain ⟨s', hs'sub, hs'card, hs'av⟩ :=
      pair_erase (s.erase u) c d (indepR_mono (erase_subset _ _) hind) hcd
    refine ⟨s', hs'sub.trans (erase_subset _ _), ?_, fun x hx => ?_⟩
    · have := card_le_erase_add_one (s := s) (a := u); omega
    · have hxu := hs'sub hx
      exact ⟨fun h => (mem_erase.mp hxu).1 (Fin.ext (h.trans hua.symm)),
        hne_b x hxu, (hs'av x hx).1, (hs'av x hx).2, hne_e x hxu⟩
  · push Not at ha
    obtain ⟨s1, hs1sub, hs1card, hs1av⟩ := pair_erase s b c hind hbc
    obtain ⟨s2, hs2sub, hs2card, hs2av⟩ :=
      pair_erase s1 d e (indepR_mono hs1sub hind) hde
    refine ⟨s2, hs2sub.trans hs1sub, by omega, fun x hx => ?_⟩
    have hx1 := hs2sub hx
    exact ⟨ha x (hs1sub hx1), (hs1av x hx1).1, (hs1av x hx1).2, (hs2av x hx).1, (hs2av x hx).2⟩

private lemma P_branch {R : ℕ → ℕ} (m v k : ℕ)
    (h1 : P R (clrv R m v) k) (h2 : P R (clrBit m v) (k + 1)) : P R m (k + 1) := by
  intro s hs hind
  by_cases hvs : ∃ a ∈ s, a.val = v
  · obtain ⟨a, ha, hav⟩ := hvs
    have hsub : ∀ x ∈ s.erase a, (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxa, hxs⟩ := mem_erase.mp hx
      have hne : x.val ≠ v := fun h => hxa (Fin.ext (h.trans hav.symm))
      exact mem_clrv (hs x hxs) hne (hav ▸ hind a ha x hxs hxa.symm)
    have := h1 _ hsub (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one ha; omega
  · push Not at hvs
    exact h2 s (fun x hx => tb_clrBit (hs x hx) (hvs x hx)) hind

private def neighborsWithinB (R : ℕ → ℕ) (m v a b : ℕ) : Bool :=
  let row := m &&& R v
  row == (row &&& (2 ^ a ||| 2 ^ b))

private lemma neighbor_mem {R : ℕ → ℕ} {m v a b x : ℕ} (h : neighborsWithinB R m v a b = true)
    (hm : m.testBit x = true) (hx : (R v).testBit x = true) : x = a ∨ x = b := by
  simp only [neighborsWithinB, beq_iff_eq] at h
  have hb := congrArg (fun y : ℕ => y.testBit x) h
  by_contra! hn
  simp [Nat.testBit_and, Nat.testBit_or, hm, hx,
    Nat.testBit_two_pow_of_ne hn.1.symm, Nat.testBit_two_pow_of_ne hn.2.symm] at hb

private lemma P_simp1 {R : ℕ → ℕ} (m v a k : ℕ) (hn : neighborsWithinB R m v a a = true)
    (hi : P R (clrv R m v) k) : P R m (k + 1) := by
  intro s hs hind
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans huv.symm)))
        (huv ▸ hind u hu x hxs hxu.symm)
    have := hi _ hmem (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv R m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      all_goals exact hav x hx h
    have := hi _ hmem (indepR_mono hsub hind); omega

private lemma P_simp2 {R : ℕ → ℕ}
    (m v a b k : ℕ) (hn : neighborsWithinB R m v a b = true)
    (hab : (R a).testBit b = true) (hi : P R (clrv R m v) k) : P R m (k + 1) := by
  intro s hs hind
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans huv.symm)))
        (huv ▸ hind u hu x hxs hxu.symm)
    have := hi _ hmem (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := pair_erase s a b hind hab
    have hmem : ∀ x ∈ s', (clrv R m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      · exact (hav x hx).1 h
      · exact (hav x hx).2 h
    have := hi _ hmem (indepR_mono hsub hind); omega

private def domB (R : ℕ → ℕ) (m u v : ℕ) : Bool :=
  (decide (u < 91)) && m.testBit u && (R u).testBit v &&
    (let nu := m &&& R u
     nu == (nu &&& (R v ||| 2 ^ v)))

private lemma P_dom {R : ℕ → ℕ} (hsym : ∀ a b : Fin 91, (R a.val).testBit b.val = (R b.val).testBit a.val)
    (hirr : ∀ a : Fin 91, (R a.val).testBit a.val = false)
    (m u v k : ℕ) (hd : domB R m u v = true) (hch : P R (clrBit m v) k) : P R m k := by
  simp only [domB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨⟨⟨hu91, hmu⟩, huv⟩, hsub_nu⟩ := hd
  intro s hs hind
  by_cases hv : ∃ w ∈ s, w.val = v
  · obtain ⟨w, hw, hwv⟩ := hv
    let u' : Fin 91 := ⟨u, hu91⟩
    have huw : u' ≠ w := by
      intro h; have h1 := hirr u'
      have : u' = w := h
      have huv' : (R u'.val).testBit u'.val = true := by
        simpa [u', ← hwv, ← congrArg Fin.val this] using huv
      simp [h1] at huv'
    have hu_not_s : u' ∉ s := by
      intro hus
      have hf := hind u' hus w hw huw
      change (R u).testBit w.val = false at hf
      rw [hwv] at hf; simp [huv] at hf
    let s' := insert u' (s.erase w)
    have hs'_card : s'.card = s.card := by
      rw [card_insert_of_notMem (fun h => hu_not_s (mem_of_mem_erase h)), card_erase_add_one hw]
    have hs'_mem : ∀ x ∈ s', (clrBit m v).testBit x.val = true := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact tb_clrBit hmu (fun h => huw (Fin.ext (h.trans hwv.symm)))
      · obtain ⟨hxw, hxs⟩ := mem_erase.mp hx
        exact tb_clrBit (hs x hxs) (fun h => hxw (Fin.ext (h.trans hwv.symm)))
    have hs'_ind : IndepR R s' := by
      have hnu_imp : ∀ x ∈ s.erase w, (R u).testBit x.val = false := by
        intro x hx
        obtain ⟨hxw, hxs⟩ := mem_erase.mp hx
        have hxv : x.val ≠ v := fun h => hxw (Fin.ext (h.trans hwv.symm))
        by_contra! htrue
        have htr : (R u).testBit x.val = true := by simpa using htrue
        have hb := congrArg (fun y : ℕ => y.testBit x.val) hsub_nu
        have hmx := hs x hxs
        have hwf := hind w hw x hxs hxw.symm
        rw [hwv] at hwf
        simp [Nat.testBit_and, Nat.testBit_or, hmx, htr, hwf,
          Nat.testBit_two_pow_of_ne hxv.symm] at hb
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact absurd rfl hne
      · exact hnu_imp y hy
      · rw [hsym x u']; exact hnu_imp x hx
      · exact hind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hne
    rw [← hs'_card]
    exact hch s' hs'_mem hs'_ind
  · push Not at hv
    exact hch s (fun x hx => tb_clrBit (hs x hx) (hv x hx)) hind

private lemma P_fold_single {R : ℕ → ℕ} (m v a b k : ℕ) (hn : neighborsWithinB R m v a b = true)
    (hi : P R (clrv R m v) (k + 1)) (s : Finset (Fin 91))
    (hs : ∀ x ∈ s, m.testBit x.val = true) (hind : IndepR R s)
    (hkeep : ∀ x ∈ s, x.val ≠ b) : s.card < k + 2 := by
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans huv.symm)))
        (huv ▸ hind u hu x hxs hxu.symm)
    have := hi _ hmem (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv R m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      · exact hav x hx h
      · exact hkeep x (hsub hx) h
    have := hi _ hmem (indepR_mono hsub hind); omega

private lemma P_fold {R : ℕ → ℕ} (m v a b k : ℕ) (hn : neighborsWithinB R m v a b = true)
    (hi : P R (clrv R m v) (k + 1)) (hb : P R (clrv R (clrv R m a) b) k) : P R m (k + 2) := by
  intro s hs hind
  by_cases ha : ∃ u ∈ s, u.val = a
  · by_cases hb' : ∃ w ∈ s, w.val = b
    · obtain ⟨u, hu, hua⟩ := ha
      obtain ⟨w, hw, hwb⟩ := hb'
      let rem := (s.erase u).erase w
      have hmem : ∀ x ∈ rem, (clrv R (clrv R m a) b).testBit x.val = true := by
        intro x hx
        obtain ⟨hxw, hx'⟩ := mem_erase.mp hx
        obtain ⟨hxu, hxs⟩ := mem_erase.mp hx'
        have hxa : x.val ≠ a := fun he => hxu (Fin.ext (he.trans hua.symm))
        have hxb : x.val ≠ b := fun he => hxw (Fin.ext (he.trans hwb.symm))
        exact mem_clrv (mem_clrv (hs x hxs) hxa (hua ▸ hind u hu x hxs hxu.symm))
          hxb (hwb ▸ hind w hw x hxs hxw.symm)
      have hsmall := hb _ hmem (indepR_mono ((erase_subset _ _).trans (erase_subset _ _)) hind)
      have hcu := card_le_erase_add_one (s := s) (a := u)
      have hcw : (s.erase u).card ≤ rem.card + 1 := card_le_erase_add_one (s := s.erase u) (a := w)
      omega
    · exact P_fold_single m v a b k hn hi s hs hind (by simpa using hb')
  · have hsym : neighborsWithinB R m v b a = true := by
      simpa [neighborsWithinB, Nat.or_comm] using hn
    exact P_fold_single m v b a k hsym hi s hs hind (by simpa using ha)

private def top (m : ℕ) : ℕ :=
  let (a, m) := if m >>> 64 = 0 then (0, m) else (64, m >>> 64)
  let (b, m) := if m >>> 32 = 0 then (a, m) else (a + 32, m >>> 32)
  let (c, m) := if m >>> 16 = 0 then (b, m) else (b + 16, m >>> 16)
  let (d, m) := if m >>> 8 = 0 then (c, m) else (c + 8, m >>> 8)
  let (e, m) := if m >>> 4 = 0 then (d, m) else (d + 4, m >>> 4)
  let (f, m) := if m >>> 2 = 0 then (e, m) else (e + 2, m >>> 2)
  if m >>> 1 = 0 then f else f + 1

private def smallMask : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, m => if m = 0 then true else smallMask k (clrBit m (top m))

private lemma smallMask_sound {R : ℕ → ℕ} (k m : ℕ) (h : smallMask k m = true) : P R m k := by
  induction k generalizing m with
  | zero => simp [smallMask] at h
  | succ k ih =>
    intro s hs hind
    by_cases hzero : m = 0
    · have he : s = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa [hzero] using hs x hx)
      simp [he]
    · have ht : smallMask k (clrBit m (top m)) = true := by simpa [smallMask, hzero] using h
      obtain ⟨s', hsub, hcard, hav⟩ := erase_val s (top m)
      have hm : ∀ x ∈ s', (clrBit m (top m)).testBit x.val = true := fun x hx =>
        tb_clrBit (hs x (hsub hx)) (hav x hx)
      have := ih _ ht s' hm (indepR_mono hsub hind); omega

private def checkEdges (R : ℕ → ℕ) : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], m, k => smallMask k m
  | (a, b) :: rest, m, k =>
    match k with
    | 0 => false
    | k' + 1 => (R a).testBit b && checkEdges R rest (rem2 m a b) k'

private lemma checkEdges_sound {R : ℕ → ℕ}
    (es : List (ℕ × ℕ)) : ∀ m k, checkEdges R es m k = true → P R m k := by
  induction es with
  | nil => intro m k h; exact smallMask_sound k m h
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro m k h
    cases k with
    | zero => simp [checkEdges] at h
    | succ k' =>
      simp only [checkEdges, Bool.and_eq_true] at h
      obtain ⟨hab, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := pair_erase s a b hind hab
      have hm : ∀ x ∈ s', (rem2 m a b).testBit x.val = true := by
        intro x hx; obtain ⟨ha, hb⟩ := hav x hx
        simp [rem2, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm]
      have := ih _ _ hrest s' hm (indepR_mono hsub hind); omega

private def checkC5s (R : ℕ → ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], es, m, k => checkEdges R es m k
  | (a, b, c, d, e) :: rest, es, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      (R a).testBit b && (R b).testBit c && (R c).testBit d &&
      (R d).testBit e && (R e).testBit a &&
      checkC5s R rest es (rem5 m a b c d e) k'

private lemma checkC5s_sound {R : ℕ → ℕ}
    (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkC5s R cs es m k = true → P R m k := by
  induction cs with
  | nil => intro m k h; exact checkEdges_sound es m k h
  | cons t rest ih =>
    rcases t with ⟨a, b, c, d, e⟩
    intro m k h
    match k with
    | 0 => simp [checkC5s] at h
    | 1 => simp [checkC5s] at h
    | k' + 2 =>
      simp only [checkC5s, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hea⟩, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := c5_erase s a b c d e hind hab hbc hcd hde hea
      have hm : ∀ x ∈ s', (rem5 m a b c d e).testBit x.val = true := by
        intro x hx; obtain ⟨ha, hb, hc, hd, he⟩ := hav x hx
        simp [rem5, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm, hc.symm, hd.symm, he.symm]
      have := ih _ _ hrest s' hm (indepR_mono hsub hind); omega

private def checkTris (R : ℕ → ℕ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], cs, es, m, k => checkC5s R cs es m k
  | (a, b, c) :: rest, cs, es, m, k =>
    match k with
    | 0 => false
    | k' + 1 =>
      (R a).testBit b && (R a).testBit c && (R b).testBit c &&
      checkTris R rest cs es (rem3 m a b c) k'

private lemma checkTris_sound {R : ℕ → ℕ}
    (ts : List (ℕ × ℕ × ℕ)) (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkTris R ts cs es m k = true → P R m k := by
  induction ts with
  | nil => intro m k h; exact checkC5s_sound cs es m k h
  | cons t rest ih =>
    rcases t with ⟨a, b, c⟩
    intro m k h
    cases k with
    | zero => simp [checkTris] at h
    | succ k' =>
      simp only [checkTris, Bool.and_eq_true] at h
      obtain ⟨⟨⟨hab, hac⟩, hbc⟩, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := tri_erase s a b c hind hab hac hbc
      have hm : ∀ x ∈ s', (rem3 m a b c).testBit x.val = true := by
        intro x hx; obtain ⟨ha, hb, hc⟩ := hav x hx
        simp [rem3, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm, hc.symm]
      have := ih _ _ hrest s' hm (indepR_mono hsub hind); omega

private def checkQuads (R : ℕ → ℕ) :
    List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], ts, cs, es, m, k => checkTris R ts cs es m k
  | (a, b, c, d) :: rest, ts, cs, es, m, k =>
    match k with
    | 0 => false
    | k' + 1 =>
      (R a).testBit b && (R a).testBit c && (R a).testBit d &&
      (R b).testBit c && (R b).testBit d && (R c).testBit d &&
      checkQuads R rest ts cs es (rem4 m a b c d) k'

private lemma checkQuads_sound {R : ℕ → ℕ}
    (qs : List (ℕ × ℕ × ℕ × ℕ)) (ts : List (ℕ × ℕ × ℕ))
    (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkQuads R qs ts cs es m k = true → P R m k := by
  induction qs with
  | nil => intro m k h; exact checkTris_sound ts cs es m k h
  | cons q rest ih =>
    rcases q with ⟨a, b, c, d⟩
    intro m k h
    cases k with
    | zero => simp [checkQuads] at h
    | succ k' =>
      simp only [checkQuads, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨hab, hac⟩, had⟩, hbc⟩, hbd⟩, hcd⟩, hrest⟩ := h
      intro s hs hind
      obtain ⟨s', hsub, hcard, hav⟩ := quad_erase s a b c d hind hab hac had hbc hbd hcd
      have hm : ∀ x ∈ s', (rem4 m a b c d).testBit x.val = true := by
        intro x hx; obtain ⟨ha, hb, hc, hd⟩ := hav x hx
        simp [rem4, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x (hsub hx), ha.symm, hb.symm, hc.symm, hd.symm]
      have := ih _ _ hrest s' hm (indepR_mono hsub hind); omega

private inductive Cert
  | E : Cert
  | M : List (ℕ × ℕ) → Cert
  | C : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Cert
  | K : List (ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Cert
  | S1 : ℕ → ℕ → Cert → Cert
  | S2 : ℕ → ℕ → ℕ → Cert → Cert
  | D : ℕ → ℕ → Cert → Cert
  | F : ℕ → ℕ → ℕ → Cert → Cert → Cert
  | B : ℕ → Cert → Cert → Cert

private def verify (R : ℕ → ℕ) : Cert → ℕ → ℕ → Bool
  | .E, m, k => smallMask k m
  | .M es, m, k => checkEdges R es m k
  | .C cs es, m, k => checkC5s R cs es m k
  | .K qs ts cs es, m, k => checkQuads R qs ts cs es m k
  | .S1 v a c, m, k =>
    match k with
    | 0 => false
    | k' + 1 => neighborsWithinB R m v a a && verify R c (clrv R m v) k'
  | .S2 v a b c, m, k =>
    match k with
    | 0 => false
    | k' + 1 => neighborsWithinB R m v a b && (R a).testBit b && verify R c (clrv R m v) k'
  | .D u v c, m, k => domB R m u v && verify R c (clrBit m v) k
  | .F v a b ci cab, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      neighborsWithinB R m v a b &&
      verify R ci (clrv R m v) (k' + 1) &&
      verify R cab (clrv R (clrv R m a) b) k'
  | .B v ci co, m, k =>
    match k with
    | 0 => false
    | k' + 1 => verify R ci (clrv R m v) k' && verify R co (clrBit m v) (k' + 1)

private lemma verify_sound {R : ℕ → ℕ}
    (hsym : ∀ a b : Fin 91, (R a.val).testBit b.val = (R b.val).testBit a.val)
    (hirr : ∀ a : Fin 91, (R a.val).testBit a.val = false)
    (c : Cert) : ∀ m k, verify R c m k = true → P R m k := by
  induction c with
  | E => intro m k h; exact smallMask_sound k m h
  | M es => intro m k h; exact checkEdges_sound es m k h
  | C cs es => intro m k h; exact checkC5s_sound cs es m k h
  | K qs ts cs es => intro m k h; exact checkQuads_sound qs ts cs es m k h
  | S1 v a c ih =>
    intro m k h
    cases k with
    | zero => simp [verify] at h
    | succ k' =>
      simp only [verify, Bool.and_eq_true] at h
      exact P_simp1 m v a k' h.1 (ih _ _ h.2)
  | S2 v a b c ih =>
    intro m k h
    cases k with
    | zero => simp [verify] at h
    | succ k' =>
      simp only [verify, Bool.and_eq_true] at h
      exact P_simp2 m v a b k' h.1.1 h.1.2 (ih _ _ h.2)
  | D u v c ih =>
    intro m k h
    simp only [verify, Bool.and_eq_true] at h
    exact P_dom hsym hirr m u v k h.1 (ih _ _ h.2)
  | F v a b ci cab ihi ihab =>
    intro m k h
    match k with
    | 0 => simp [verify] at h
    | 1 => simp [verify] at h
    | k' + 2 =>
      simp only [verify, Bool.and_eq_true] at h
      exact P_fold m v a b k' h.1.1 (ihi _ _ h.1.2) (ihab _ _ h.2)
  | B v ci co ihi iho =>
    intro m k h
    cases k with
    | zero => simp [verify] at h
    | succ k' =>
      simp only [verify, Bool.and_eq_true] at h
      exact P_branch m v k' (ihi _ _ h.1) (iho _ _ h.2)

/-- Involution symmetry reduction step for a mask invariant under `invG g`. -/
private lemma P_sym_step {R : ℕ → ℕ} {g : ℕ} (hg : g < 91)
    (hinvR : ∀ a b : Fin 91, (R (invG g a).val).testBit (invG g b).val = (R a.val).testBit b.val)
    (m v k : ℕ) (hv : v < 91)
    (hinvM : ∀ x : Fin 91, m.testBit (invG g x).val = m.testBit x.val)
    (hin : P R (clrv R m v) k)
    (hout : P R (rem2 m v (invG g ⟨v, hv⟩).val) (k + 1)) : P R m (k + 1) := by
  intro s hs hind
  let v' : Fin 91 := ⟨v, hv⟩
  let iv' : Fin 91 := invG g v'
  by_cases h1 : v' ∈ s
  · have hsub : ∀ x ∈ s.erase v', (clrv R m v).testBit x.val = true := by
      intro x hx
      obtain ⟨hxv, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun h => hxv (Fin.ext h)) (hind v' h1 x hxs hxv.symm)
    have := hin _ hsub (indepR_mono (erase_subset _ _) hind)
    have := card_erase_add_one h1; omega
  · by_cases h2 : iv' ∈ s
    · let s' := s.image (invG g)
      have hs'_card : s'.card = s.card := card_image_of_injective s (invG_inj g hg)
      have hv_in : v' ∈ s' := by
        rw [mem_image]; exact ⟨iv', h2, invG_invol g hg v'⟩
      have hs'_mem : ∀ x ∈ s', m.testBit x.val = true := by
        intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
        rw [hinvM y]; exact hs y hy
      have hs'_ind : IndepR R s' := by
        intro x hx y hy hne
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
        obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        rw [hinvR a b]; exact hind a ha b hb (fun h => hne (congrArg _ h))
      have hsub : ∀ x ∈ s'.erase v', (clrv R m v).testBit x.val = true := by
        intro x hx
        obtain ⟨hxv, hxs⟩ := mem_erase.mp hx
        exact mem_clrv (hs'_mem x hxs) (fun h => hxv (Fin.ext h)) (hs'_ind v' hv_in x hxs hxv.symm)
      have := hin _ hsub (indepR_mono (erase_subset _ _) hs'_ind)
      have := card_erase_add_one hv_in; omega
    · have hsub : ∀ x ∈ s, (rem2 m v iv'.val).testBit x.val = true := by
        intro x hx
        have hxv : x.val ≠ v := fun h => h1 (by convert hx using 1; exact Fin.ext h.symm)
        have hxiv : x.val ≠ iv'.val := fun h => h2 (by convert hx using 1; exact Fin.ext h.symm)
        simp [rem2, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or,
          hs x hx, hxv.symm, hxiv.symm]
      exact hout s hsub hind


/- Certificates for minimum cyclic gap `g = 1` (`cap = 14`, 10 spine steps). -/

private def cert_g1_0 : Cert :=
  .B 9 (.F 33 19 60 (.F 17 51 81 (.D 72 26 (.S1 72 0 (.F 49 76 83 (.F 68 41 82 (.F 29 50 75 (.D 84 20 (.S1
  84 0 (.F 25 52 59 (.F 13 18 40 (.S1 32 85 (.C [(88,42,69,16,61)] [])) (.E)) (.S1 16 69 (.D 85 40 (.S1 42
  88 (.E))))))) (.S1 20 25 (.D 69 42 (.S1 69 0 (.M [(13,40),(32,59)]))))) (.D 52 50 (.S1 16 69 (.D 88 42
  (.S1 52 0 (.S1 88 0 (.M [(13,40),(32,59)]))))))) (.S1 40 61 (.C [(16,18,20,84,50),(29,75,41,68,82)]
  [(25,52),(32,59)]))))) (.S1 26 40 (.C [(32,18,16,61,59),(52,25,20,84,50),(29,75,41,68,82)] [(42,69)])))
  (.S1 49 51 (.D 85 32 (.S1 85 0 (.C [(13,18,16,61,59),(52,25,20,84,50),(29,75,41,68,82)] [(42,69)])))))
  (.B 18 (.F 29 43 50 (.F 36 41 81 (.F 7 60 84 (.F 33 19 79 (.F 17 51 62 (.D 72 26 (.S1 72 0 (.C
  [(85,40,42,69,83),(49,11,25,30,76),(59,61,66,68,73)] []))) (.S1 26 40 (.S1 42 69 (.M
  [(11,25),(59,61),(66,68)])))) (.S1 42 69 (.D 85 51 (.D 49 11 (.S1 49 0 (.S1 62 0 (.S1 85 0 (.C
  [(73,59,25,30,68)] [(61,66)])))))))) (.F 17 19 51 (.S1 72 0 (.C
  [(85,40,42,69,83),(49,11,25,30,76),(59,61,66,68,73)] [])) (.S1 42 69 (.M [(11,25),(59,61),(66,68)]))))
  (.D 33 19 (.S1 33 0 (.D 69 42 (.S1 49 51 (.D 30 25 (.D 72 26 (.S1 30 0 (.D 85 40 (.D 73 59 (.S1 61 66
  (.E)))))))))))) (.S1 7 60 (.F 33 19 79 (.F 17 51 62 (.D 72 26 (.S1 72 0 (.C
  [(85,40,42,69,83),(49,11,25,30,76),(59,61,66,68,73)] []))) (.S1 26 40 (.S1 42 69 (.M
  [(11,25),(59,61),(66,68)])))) (.S1 42 69 (.D 85 51 (.D 49 11 (.S1 49 0 (.S1 62 0 (.S1 85 0 (.C
  [(73,59,25,30,68)] [(61,66)])))))))))) (.B 83 (.S1 17 51 (.S1 72 0 (.F 33 60 79 (.F 40 42 61 (.D 76 23
  (.S1 76 0 (.B 68 (.D 75 29 (.D 43 16 (.S1 32 59 (.S1 36 50 (.S1 43 0 (.S1 75 0 (.C [(84,7,52,25,20)]
  []))))))) (.F 4 25 50 (.F 36 41 82 (.F 7 52 84 (.C [(20,66,32,59,73),(11,16,43,29,75)] []) (.D 59 32 (.S1
  59 0 (.C [(75,11,16,43,29)] [])))) (.M [(11,16),(32,59),(52,66)])) (.S1 7 41 (.S1 32 66 (.E))))))) (.D 32
  11 (.S1 32 0 (.M [(7,84),(41,68),(20,25),(29,43),(36,50),(52,73)])))) (.F 36 50 82 (.F 29 43 75 (.F 40 42
  61 (.D 76 23 (.S1 76 0 (.C [(4,25,20,66,68),(11,16,73,59,32)] []))) (.D 32 11 (.D 25 20 (.E)))) (.S1 40
  42 (.D 76 23 (.S1 76 0 (.C [(68,4,25,20,66)] [(32,59)]))))) (.S1 40 42 (.S1 43 0 (.S1 76 0 (.C
  [(75,11,32,59,73)] [(20,66)])))))))) (.B 11 (.F 30 51 76 (.D 85 40 (.S1 85 0 (.F 17 19 62 (.D 72 26 (.S1
  72 0 (.F 33 60 79 (.F 42 4 69 (.F 23 50 61 (.S1 59 73 (.C [(29,43,41,36,82),(7,52,66,20,84)] [])) (.S1 7
  41 (.E))) (.S1 59 73 (.C [(29,43,41,36,82),(7,52,66,20,84)] []))) (.D 43 29 (.S1 43 0 (.C
  [(20,66,61,59,73),(4,42,69,23,50)] [(36,82)])))))) (.S1 26 79 (.D 43 29 (.S1 43 0 (.F 7 52 84 (.C
  [(20,66,61,59,73),(4,42,69,23,50)] [(36,82)]) (.S1 36 0 (.S1 59 61 (.S1 4 42 (.S1 23 69 (.E))))))))))))
  (.S1 69 0 (.F 4 50 61 (.D 40 26 (.S1 40 0 (.S1 59 73 (.C [(84,7,41,36,82)]
  [(20,66),(29,43),(33,60),(52,79)])))) (.D 73 20 (.D 43 41 (.E)))))) (.B 61 (.S1 13 51 (.D 85 32 (.D 69 42
  (.S1 49 76 (.S1 69 0 (.S1 85 0 (.F 29 43 50 (.F 30 25 68 (.F 36 41 81 (.F 17 19 62 (.D 72 26 (.S1 72 0
  (.F 20 73 84 (.C [(79,33,60,7,52)] []) (.S1 33 60 (.E))))) (.S1 26 79 (.C [(84,7,52,73,20)] []))) (.D 33
  19 (.S1 26 72 (.S1 33 0 (.S1 52 73 (.E)))))) (.S1 36 81 (.F 7 60 84 (.D 62 17 (.S1 62 0 (.C
  [(79,26,72,19,33)] []))) (.S1 17 19 (.E))))) (.S1 7 60 (.D 62 17 (.S1 62 0 (.C
  [(73,20,25,30,68),(79,26,72,19,33)] []))))))))))) (.B 41 (.F 29 50 82 (.D 88 42 (.S1 84 0 (.S1 88 0 (.F
  33 19 60 (.F 17 51 81 (.D 72 26 (.S1 72 0 (.F 4 25 49 (.F 23 69 76 (.F 16 30 73 (.S1 52 66 (.C
  [(85,32,59,13,40)] [])) (.D 66 13 (.S1 40 85 (.E)))) (.F 40 13 85 (.C [(73,52,66,32,59)] []) (.S1 52 73
  (.E)))) (.D 69 16 (.S1 69 0 (.S1 73 0 (.C [(85,32,66,13,40)] []))))))) (.S1 26 40 (.M
  [(16,69),(23,25),(32,59),(52,66)]))) (.C [(85,32,59,13,51)] [(4,49),(25,30),(16,73),(23,69),(52,66)])))))
  (.D 69 42 (.D 73 59 (.S1 69 0 (.S1 73 0 (.M
  [(13,66),(40,85),(17,19),(26,72),(30,32),(49,51),(76,81),(33,60)])))))) (.B 50 (.S1 7 60 (.D 69 42 (.S1
  43 81 (.S1 69 0 (.F 33 19 79 (.F 17 51 62 (.D 72 26 (.S1 49 76 (.S1 72 0 (.F 40 13 85 (.F 75 30 73 (.C
  [(82,25,20,66,68)] [(32,59)]) (.E)) (.C [(82,25,20,73,68)] [(30,75)]))))) (.S1 26 40 (.D 75 73 (.S1 75 0
  (.M [(20,25),(32,59),(66,68)]))))) (.S1 49 51 (.D 85 32 (.S1 62 0 (.S1 85 0 (.F 13 59 66 (.C
  [(82,25,20,73,68)] [(30,75)]) (.S1 30 75 (.E)))))))))))) (.F 36 81 82 (.F 29 43 75 (.D 88 42 (.S1 88 0
  (.F 69 16 23 (.B 51 (.F 4 25 68 (.C [(32,59,73,20,66),(40,19,33,60,26)] [(7,52),(62,76),(79,84)]) (.S1 32
  0 (.M [(7,60),(19,33),(26,40),(62,76),(79,84)]))) (.F 17 19 62 (.D 72 26 (.S1 72 0 (.F 33 60 79 (.F 7 52
  84 (.F 40 13 85 (.F 49 4 76 (.B 20 (.D 68 30 (.S1 32 59 (.E))) (.C [(73,59,25,30,68)] [(32,66)])) (.C
  [(73,20,66,32,59)] [])) (.F 20 25 73 (.C [(76,30,68,4,49)] []) (.S1 49 76 (.E)))) (.C
  [(4,49,76,30,68),(13,40,85,32,59)] [])) (.F 40 13 85 (.F 49 4 76 (.B 20 (.D 68 30 (.S1 32 59 (.E))) (.C
  [(73,59,25,30,68)] [(32,66)])) (.C [(73,20,66,32,59)] [])) (.F 20 25 73 (.C [(76,30,68,4,49)] []) (.S1 49
  76 (.E))))))) (.D 49 4 (.S1 26 79 (.D 85 32 (.S1 49 0 (.S1 85 0 (.F 7 52 84 (.F 13 59 66 (.C
  [(73,20,25,30,68)] []) (.E)) (.S1 13 59 (.S1 30 68 (.E))))))))))) (.S1 4 49 (.F 17 19 51 (.D 72 26 (.S1
  72 0 (.F 20 66 84 (.C [(79,33,60,7,52),(85,32,59,13,40)] []) (.S1 33 60 (.S1 40 85 (.E)))))) (.D 59 32
  (.S1 59 0 (.M [(7,52),(20,66),(26,60),(79,84)])))))))) (.F 69 23 42 (.F 68 4 66 (.F 20 25 84 (.F 7 52 60
  (.C [(85,32,59,13,40),(26,72,19,33,79),(17,51,49,76,62)] []) (.C [(85,32,59,13,40)]
  [(17,19),(49,76),(51,72)])) (.S1 32 85 (.F 13 40 51 (.S1 49 76 (.C [(72,19,33,60,26)] [(17,62)])) (.S1 33
  60 (.E))))) (.S1 59 0 (.F 7 60 84 (.C [(85,40,19,17,51)] [(26,72),(33,79),(62,76)]) (.D 76 19 (.S1 17 51
  (.S1 40 85 (.E))))))) (.S1 49 51 (.D 85 32 (.D 59 13 (.S1 59 0 (.S1 85 0 (.F 17 19 62 (.D 72 26 (.S1 72 0
  (.F 20 66 84 (.C [(79,33,60,7,52)] []) (.S1 33 60 (.E))))) (.S1 26 79 (.C [(84,7,52,66,20)] []))))))))))
  (.S1 7 52 (.D 62 16 (.D 33 19 (.S1 23 69 (.S1 33 0 (.D 88 42 (.S1 49 51 (.D 72 26 (.S1 62 0 (.S1 72 0
  (.S1 88 0 (.F 20 66 73 (.D 75 30 (.S1 75 0 (.C [(85,32,59,13,40)] []))) (.S1 30 0 (.S1 40 85
  (.E))))))))))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_0 : verify R1 cert_g1_0 0x13e9b34781e0f13669f2a90 14 = true := by decide +kernel

private def cert_g1_1 : Cert :=
  .F 68 41 63 (.B 83 (.F 24 29 51 (.F 32 18 59 (.F 20 25 84 (.F 44 17 42 (.C
  [(80,16,50,48,75),(8,61,40,67,72),(12,33,60,74,76)] [(31,52)]) (.D 60 33 (.D 52 50 (.S1 16 61 (.S1 48 75
  (.E)))))) (.S1 48 75 (.F 16 61 80 (.F 8 42 72 (.D 44 17 (.S1 44 0 (.C [(76,12,33,60,74)] [(40,67)]))) (.D
  17 12 (.E))) (.D 44 17 (.S1 44 0 (.C [(76,12,33,60,74)] [(67,72)])))))) (.S1 48 50 (.D 84 31 (.S1 84 0
  (.M [(8,42),(12,76),(17,44),(33,60),(40,67),(72,74)]))))) (.D 84 20 (.D 60 33 (.S1 12 76 (.D 44 42 (.S1
  40 61 (.S1 44 0 (.S1 48 0 (.S1 60 0 (.S1 84 0 (.C [(80,16,18,32,59)] [(25,52)]))))))))))) (.B 31 (.S1 12
  50 (.S1 48 75 (.F 20 18 25 (.F 44 42 49 (.F 56 51 61 (.F 16 37 80 (.F 24 19 81 (.S1 60 74 (.F 32 59 85
  (.C [(72,8,13,40,67)] []) (.S1 67 72 (.E)))) (.S1 74 0 (.C [(85,8,13,59,32)] []))) (.F 8 13 72 (.C
  [(81,24,19,40,67)] [(60,74)]) (.S1 24 81 (.E)))) (.S1 19 0 (.S1 32 0 (.D 74 60 (.S1 67 81 (.E)))))) (.S1
  13 59 (.S1 16 61 (.S1 32 85 (.C [(81,24,19,72,67)] [(60,74)]))))) (.F 37 42 51 (.S1 44 49 (.S1 80 85 (.F
  8 61 72 (.C [(81,24,19,40,67)] [(60,74)]) (.S1 24 81 (.E))))) (.S1 19 0 (.D 74 60 (.E))))))) (.F 84 20 50
  (.F 25 52 59 (.F 48 69 75 (.B 40 (.D 80 16 (.S1 80 0 (.F 8 29 72 (.F 32 18 37 (.D 88 24 (.D 56 51 (.S1 56
  0 (.S1 88 0 (.F 33 12 60 (.C [(81,17,44,49,76)] []) (.S1 44 49 (.E))))))) (.S1 24 81 (.D 60 33 (.S1 60 0
  (.C [(76,12,17,44,49)] []))))) (.D 88 18 (.S1 32 37 (.S1 88 0 (.F 33 12 60 (.C [(81,17,44,49,76)] [])
  (.S1 44 49 (.E))))))))) (.B 51 (.D 32 18 (.S1 32 0 (.D 44 42 (.D 80 16 (.S1 44 0 (.S1 80 0 (.F 8 29 61
  (.F 19 33 76 (.S1 12 26 (.C [(88,67,81,60,74)] [])) (.E)) (.C [(76,12,26,60,81)] [(19,33)])))))))) (.F 13
  8 18 (.F 32 37 85 (.F 16 61 80 (.F 49 44 76 (.F 42 56 88 (.B 19 (.S1 12 26 (.C [(81,60,74,29,67)] []))
  (.B 60 (.S1 12 17 (.S1 24 29 (.S1 67 72 (.E)))) (.C [(33,12,17,81,67),(24,26,72,74,29)] []))) (.F 72 19
  26 (.C [(81,17,12,33,60)] []) (.E))) (.D 56 29 (.S1 56 0 (.C [(88,24,26,72,67)] [(33,60)])))) (.F 44 17
  49 (.B 19 (.S1 12 26 (.C [(81,60,74,29,67)] [])) (.B 60 (.S1 12 76 (.S1 24 29 (.S1 67 72 (.E)))) (.C
  [(33,12,26,72,67),(24,29,74,76,81)] []))) (.C [(72,26,24,29,67)] [(33,60)]))) (.F 44 17 49 (.F 56 29 61
  (.B 19 (.S1 12 26 (.C [(88,67,81,60,74)] [])) (.B 60 (.S1 12 76 (.S1 24 88 (.S1 67 72 (.E)))) (.C
  [(33,12,26,72,67),(24,81,76,74,88)] []))) (.F 72 19 26 (.C [(76,12,33,60,81)] []) (.E))) (.C
  [(33,60,26,72,67),(24,29,56,61,88)] []))) (.S1 37 0 (.S1 80 0 (.F 44 17 49 (.F 67 33 81 (.C
  [(76,12,26,24,19)] [(60,74)]) (.E)) (.S1 24 26 (.D 60 33 (.E))))))))) (.S1 32 85 (.D 56 51 (.S1 56 0 (.S1
  88 0 (.F 8 13 72 (.C [(26,40,19,33,60),(17,44,49,76,81)] []) (.S1 33 60 (.C [(81,17,44,49,76)] []))))))))
  (.F 16 37 69 (.S1 48 75 (.B 74 (.C [(8,42,56,51,85),(12,26,24,19,33)] [(44,49),(67,81)]) (.B 19 (.S1 12
  26 (.S1 60 81 (.F 44 42 49 (.D 88 67 (.S1 88 0 (.C [(85,8,29,56,51)] []))) (.S1 29 67 (.E))))) (.B 67 (.D
  60 26 (.S1 24 51 (.D 85 8 (.D 56 42 (.S1 56 0 (.S1 60 0 (.S1 85 0 (.C [(76,12,17,44,49)] [])))))))) (.F
  33 12 60 (.F 88 24 42 (.F 26 40 72 (.C [(8,29,56,51,85),(17,44,49,76,81)] []) (.S1 29 56 (.C
  [(81,17,44,49,76)] []))) (.E)) (.F 40 42 85 (.D 88 24 (.S1 44 49 (.S1 88 0 (.C [(72,8,29,56,51)] []))))
  (.S1 24 29 (.E)))))))) (.D 56 29 (.S1 56 0 (.S1 88 0 (.F 8 72 85 (.C [(26,40,19,33,60),(17,44,49,76,81)]
  []) (.S1 33 60 (.C [(81,17,44,49,76)] [])))))))) (.B 40 (.S1 8 72 (.D 69 24 (.S1 33 60 (.D 56 51 (.S1 56
  0 (.S1 69 0 (.C [(75,37,32,59,80)] [(17,44),(49,76)]))))))) (.B 51 (.S1 26 60 (.S1 32 59 (.D 44 42 (.S1 8
  61 (.S1 44 0 (.S1 75 80 (.M [(19,33),(67,69),(74,76)]))))))) (.F 13 8 59 (.F 32 37 85 (.C
  [(81,17,19,33,60),(24,26,72,67,69),(56,42,80,75,61)] [(44,49),(74,76)]) (.S1 56 61 (.C
  [(44,17,19,76,49),(33,60,26,72,67)] [(24,81),(69,74)]))) (.S1 37 75 (.S1 56 0 (.C [(81,17,19,33,60)]
  [(24,26),(44,49),(67,69),(74,76)]))))))))) (.S1 44 0 (.F 48 50 69 (.D 52 31 (.S1 52 0 (.F 16 37 80 (.F 32
  59 85 (.F 8 13 72 (.F 51 24 56 (.B 19 (.S1 12 26 (.C [(88,67,81,60,74)] [])) (.B 60 (.S1 12 76 (.S1 40 67
  (.S1 83 88 (.E)))) (.C [(33,12,26,40,67),(74,76,81,83,88)] []))) (.C [(76,12,33,60,74)] [(40,67)])) (.D
  88 24 (.S1 56 0 (.S1 88 0 (.C [(76,12,33,60,81)] []))))) (.S1 56 0 (.B 19 (.S1 12 26 (.C
  [(88,67,81,60,74)] [])) (.B 60 (.S1 12 76 (.S1 24 88 (.S1 67 72 (.E)))) (.C
  [(33,12,26,72,67),(24,81,76,74,88)] []))))) (.S1 56 0 (.F 8 13 72 (.B 19 (.S1 12 26 (.C
  [(88,67,81,60,74)] [])) (.B 60 (.S1 12 76 (.S1 24 88 (.S1 40 67 (.E)))) (.C
  [(33,12,26,40,67),(24,81,76,74,88)] []))) (.D 88 24 (.S1 88 0 (.C [(76,12,33,60,81)] [])))))))) (.D 56 51
  (.D 37 32 (.S1 37 0 (.S1 56 0 (.C [(76,19,33,60,81)] [(8,13),(26,72),(40,85),(59,80)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_1 : verify R1 cert_g1_1 0x13b1d38b91f1723a71f3100 14 = true := by decide +kernel

private def cert_g1_2 : Cert :=
  .S1 48 75 (.B 74 (.D 55 41 (.S1 55 0 (.F 19 24 33 (.S1 67 81 (.F 12 7 26 (.F 31 52 84 (.F 20 25 66 (.F
  23 44 68 (.C [(32,59,13,8,85),(42,56,51,49,63)] []) (.D 56 51 (.S1 56 0 (.C [(85,8,13,59,32)] [])))) (.M
  [(8,42),(44,49),(51,56)])) (.D 68 23 (.S1 68 0 (.C [(32,59,13,8,85),(42,44,49,51,56)] [])))) (.F 20 25 66
  (.F 23 44 68 (.C [(32,59,13,8,85),(42,56,51,49,63)] []) (.D 56 51 (.S1 56 0 (.C [(85,8,13,59,32)] []))))
  (.M [(8,42),(44,49),(51,56)])))) (.D 56 42 (.S1 56 0 (.C [(7,52,25,20,84),(8,13,59,32,85)]
  [(23,44),(49,63),(66,68)])))))) (.B 31 (.D 12 7 (.S1 12 0 (.F 55 41 60 (.S1 79 81 (.F 20 25 66 (.F 23 44
  68 (.F 24 19 51 (.D 56 42 (.S1 49 63 (.S1 56 0 (.F 32 59 85 (.C [(72,8,13,40,67)] []) (.S1 67 72
  (.E)))))) (.S1 8 42 (.S1 32 59 (.E)))) (.D 56 51 (.D 24 19 (.S1 24 0 (.S1 56 0 (.F 32 59 85 (.C
  [(72,8,13,40,67)] []) (.S1 67 72 (.E)))))))) (.M [(8,42),(19,24),(40,85),(67,72),(44,49),(51,56)]))) (.F
  23 25 44 (.F 24 19 51 (.D 56 42 (.S1 49 63 (.S1 56 0 (.F 59 13 32 (.S1 66 0 (.C [(85,8,72,67,40)] []))
  (.E))))) (.S1 8 42 (.D 59 32 (.E)))) (.D 56 51 (.D 24 19 (.S1 24 0 (.S1 56 0 (.M
  [(8,13),(32,66),(40,85),(67,72)]))))))))) (.B 81 (.D 55 41 (.D 88 42 (.S1 55 0 (.S1 88 0 (.F 33 12 19 (.F
  7 52 84 (.F 20 25 66 (.F 23 44 68 (.F 26 40 72 (.C [(32,59,13,8,85),(29,56,51,49,63)] []) (.D 56 29 (.S1
  32 59 (.S1 49 63 (.E))))) (.F 26 40 72 (.F 29 8 56 (.C [(85,32,59,13,51)] []) (.S1 32 59 (.E))) (.S1 29
  56 (.S1 32 59 (.E))))) (.S1 44 49 (.M [(8,29),(26,72),(40,85),(51,56)]))) (.D 68 23 (.S1 44 49 (.S1 68 0
  (.F 26 40 72 (.F 29 8 56 (.C [(85,32,59,13,51)] []) (.S1 32 59 (.E))) (.S1 29 56 (.S1 32 59 (.E))))))))
  (.F 44 23 49 (.F 52 25 66 (.S1 20 84 (.D 68 63 (.S1 68 0 (.F 29 8 56 (.C [(85,32,59,13,51)] []) (.S1 32
  59 (.E)))))) (.S1 84 0 (.M [(8,29),(51,56)]))) (.D 84 20 (.D 56 29 (.S1 52 66 (.S1 56 0 (.S1 84 0 (.C
  [(85,8,13,59,32)] [])))))))))))) (.F 36 41 63 (.B 42 (.S1 49 51 (.D 85 32 (.S1 85 0 (.F 13 59 66 (.D 68
  23 (.S1 68 0 (.F 20 25 84 (.F 29 24 67 (.F 52 7 79 (.F 55 17 60 (.C [(72,19,33,12,26)] []) (.E)) (.D 55
  17 (.S1 19 72 (.E)))) (.D 79 52 (.S1 79 0 (.C [(60,7,12,17,55)] [])))) (.F 29 24 67 (.F 55 17 60 (.C
  [(72,19,33,12,26)] []) (.E)) (.S1 12 17 (.S1 55 60 (.E))))))) (.S1 23 0 (.F 29 24 67 (.F 55 17 60 (.F 7
  12 84 (.C [(79,26,72,19,33)] []) (.S1 19 72 (.E))) (.S1 72 0 (.S1 79 84 (.E)))) (.S1 79 84 (.C
  [(60,7,12,17,55)] [])))))))) (.F 56 29 51 (.F 88 24 67 (.B 12 (.S1 55 60 (.F 19 40 72 (.F 8 13 85 (.F 32
  59 66 (.C [(20,25,52,79,84),(4,49,44,23,68)] []) (.S1 4 49 (.S1 23 44 (.S1 79 84 (.E))))) (.C
  [(20,25,52,79,84),(4,49,44,23,68)] [])) (.F 32 59 66 (.C [(20,25,52,79,84),(4,49,44,23,68)] []) (.S1 4 49
  (.S1 23 44 (.S1 79 84 (.E))))))) (.B 19 (.S1 55 60 (.S1 26 79 (.F 7 52 84 (.F 8 13 85 (.F 20 25 66 (.S1
  32 59 (.C [(68,4,49,44,23)] [])) (.E)) (.S1 20 25 (.C [(68,4,49,44,23)] []))) (.C
  [(68,4,49,44,23),(85,8,13,59,32)] [])))) (.F 17 44 55 (.F 33 60 79 (.F 7 52 84 (.F 20 25 66 (.F 4 49 68
  (.S1 23 76 (.F 26 40 72 (.C [(85,8,13,59,32)] []) (.S1 32 59 (.E)))) (.F 26 40 72 (.C [(85,8,13,59,32)]
  []) (.S1 32 59 (.E)))) (.S1 49 76 (.M [(8,72),(26,40)]))) (.F 4 49 68 (.S1 23 76 (.F 26 40 72 (.C
  [(85,8,13,59,32)] []) (.S1 32 59 (.E)))) (.F 26 40 72 (.C [(85,8,13,59,32)] []) (.S1 32 59 (.E))))) (.D
  72 8 (.S1 72 0 (.F 20 25 66 (.C [(76,23,68,4,49),(85,32,59,13,40)] []) (.S1 40 85 (.E)))))) (.S1 33 79
  (.F 4 25 68 (.F 7 52 84 (.S1 20 66 (.F 26 40 72 (.C [(85,8,13,59,32)] []) (.S1 32 59 (.E)))) (.F 26 40 72
  (.C [(85,8,13,59,32)] []) (.S1 32 59 (.E)))) (.S1 7 84 (.S1 32 85 (.C [(72,8,13,40,26)] [])))))))) (.F 8
  13 85 (.F 32 59 66 (.F 20 25 84 (.D 79 52 (.S1 79 0 (.F 4 49 68 (.F 7 12 60 (.C [(55,17,44,23,76)] [])
  (.S1 23 44 (.E))) (.C [(60,7,12,17,55)] [])))) (.D 60 55 (.S1 60 0 (.S1 68 0 (.C [(76,12,17,44,49)]
  []))))) (.S1 4 49 (.S1 79 84 (.F 7 12 60 (.C [(55,17,44,23,76)] []) (.S1 23 44 (.E)))))) (.F 20 25 84 (.D
  79 52 (.S1 79 0 (.F 4 49 68 (.F 7 12 60 (.C [(55,17,44,23,76)] []) (.S1 23 44 (.E))) (.C
  [(60,7,12,17,55)] [])))) (.D 60 55 (.S1 60 0 (.S1 68 0 (.C [(76,12,17,44,49)] []))))))) (.D 44 23 (.S1 44
  0 (.S1 88 0 (.F 4 25 68 (.D 59 32 (.S1 59 0 (.F 20 66 84 (.F 40 19 26 (.F 52 7 79 (.C [(76,12,33,60,55)]
  []) (.S1 55 76 (.E))) (.S1 7 52 (.E))) (.F 40 19 26 (.C [(76,12,33,60,55)] []) (.E))))) (.S1 32 0 (.F 40
  19 26 (.F 55 60 76 (.C [(84,7,12,33,79)] []) (.S1 79 84 (.E))) (.S1 7 84 (.E)))))))))) (.S1 4 0 (.D 44 23
  (.S1 44 0 (.D 56 51 (.S1 52 66 (.S1 56 0 (.F 32 59 85 (.F 8 13 72 (.F 60 26 33 (.S1 12 76 (.C
  [(88,24,19,40,67)] [])) (.E)) (.D 76 12 (.S1 24 88 (.S1 33 60 (.E))))) (.F 60 26 33 (.S1 12 76 (.C
  [(88,24,19,72,67)] [])) (.E)))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_2 : verify R1 cert_g1_2 0x1329d1c999b1713a79a3190 14 = true := by decide +kernel

private def cert_g1_3 : Cert :=
  .F 36 41 63 (.B 51 (.S1 8 29 (.D 44 23 (.S1 44 0 (.F 19 33 40 (.F 43 48 88 (.F 11 32 75 (.F 55 60 69
  (.S1 62 67 (.F 12 7 26 (.F 59 73 80 (.C [(84,20,66,52,79)] []) (.S1 79 84 (.E))) (.C [(80,59,73,20,66)]
  []))) (.M [(20,66),(52,73),(59,80),(79,84)])) (.S1 20 84 (.C [(52,7,12,26,79),(55,60,62,67,69)] [])))
  (.S1 55 60 (.F 12 7 26 (.F 32 59 66 (.S1 80 0 (.C [(84,20,73,52,79)] [])) (.E)) (.M
  [(20,73),(66,80),(32,59)])))) (.D 62 48 (.S1 43 88 (.S1 55 69 (.S1 62 0 (.F 7 52 84 (.F 11 32 75 (.C
  [(80,59,73,20,66)] []) (.E)) (.C [(75,11,32,59,80)] [])))))))))) (.F 56 11 29 (.F 43 48 88 (.B 26 (.F 7
  52 84 (.F 8 13 85 (.F 19 17 33 (.S1 55 69 (.S1 62 67 (.F 20 66 73 (.F 44 23 30 (.C [(75,37,32,59,80)] [])
  (.E)) (.D 37 23 (.S1 30 44 (.E)))))) (.D 69 23 (.S1 69 0 (.F 20 66 73 (.M [(30,32),(37,75),(59,80)])
  (.E))))) (.S1 20 73 (.C [(19,17,62,67,33),(30,44,23,37,75)] [(55,69)]))) (.F 8 13 85 (.F 19 17 33 (.S1 55
  69 (.S1 62 67 (.F 44 23 30 (.C [(75,37,32,59,80)] []) (.E)))) (.D 69 23 (.S1 69 0 (.M
  [(30,32),(37,75),(59,80)])))) (.C [(19,17,62,67,33),(30,44,23,37,75)] [(55,69)]))) (.B 33 (.D 72 8 (.S1
  72 0 (.F 7 52 84 (.F 20 66 73 (.F 13 40 59 (.F 24 62 69 (.D 55 17 (.S1 55 0 (.F 44 23 30 (.C
  [(85,32,37,75,80)] []) (.E)))) (.D 44 30 (.S1 44 0 (.C [(85,32,37,75,80)] [])))) (.C
  [(24,62,17,55,69),(23,37,75,30,44)] [])) (.D 37 23 (.S1 30 44 (.S1 37 0 (.S1 40 85 (.C [(69,24,62,17,55)]
  [])))))) (.F 13 40 59 (.F 24 62 69 (.D 55 17 (.S1 55 0 (.F 44 23 30 (.C [(85,32,37,75,80)] []) (.E))))
  (.D 44 30 (.S1 44 0 (.C [(85,32,37,75,80)] [])))) (.C [(24,62,17,55,69),(23,37,75,30,44)] []))))) (.F 79
  52 84 (.F 7 12 60 (.F 20 66 73 (.F 55 17 69 (.F 24 19 62 (.F 44 23 30 (.F 37 32 75 (.F 59 13 80 (.C
  [(85,8,72,67,40)] []) (.S1 67 72 (.E))) (.C [(72,8,13,40,67)] [])) (.D 59 13 (.S1 59 0 (.C
  [(85,8,72,67,40)] [])))) (.F 8 13 85 (.F 44 23 30 (.C [(75,37,32,59,80)] []) (.E)) (.C [(75,30,44,23,37)]
  []))) (.D 72 8 (.S1 72 0 (.F 13 40 59 (.M [(30,32),(37,75),(80,85)]) (.S1 30 75 (.E)))))) (.D 37 23 (.S1
  30 44 (.S1 37 0 (.F 8 72 85 (.F 40 19 67 (.C [(69,24,62,17,55)] []) (.E)) (.C [(69,24,62,17,55)] []))))))
  (.D 24 19 (.S1 24 0 (.F 20 66 73 (.F 44 23 30 (.F 37 32 75 (.F 59 13 80 (.C [(85,8,72,67,40)] []) (.S1 67
  72 (.E))) (.C [(72,8,13,40,67)] [])) (.D 59 13 (.S1 59 0 (.C [(85,8,72,67,40)] [])))) (.D 37 23 (.S1 30
  44 (.S1 37 0 (.C [(85,8,72,67,40)] [])))))))) (.F 12 17 69 (.S1 55 60 (.F 24 19 62 (.F 44 23 30 (.F 37 32
  75 (.F 59 13 80 (.C [(85,8,72,67,40)] []) (.S1 67 72 (.E))) (.C [(72,8,13,40,67)] [])) (.D 59 13 (.S1 59
  0 (.C [(85,8,72,67,40)] [])))) (.F 8 13 85 (.F 44 23 30 (.C [(75,37,32,59,80)] []) (.E)) (.C
  [(75,30,44,23,37)] [])))) (.D 72 8 (.S1 60 0 (.S1 72 0 (.F 13 40 59 (.M [(30,32),(37,75),(80,85)]) (.S1
  30 75 (.E)))))))))) (.F 30 32 44 (.D 37 23 (.S1 37 0 (.F 55 17 60 (.B 13 (.S1 80 85 (.F 19 33 72 (.F 12 7
  26 (.C [(84,20,73,52,79)] []) (.S1 20 73 (.E))) (.C [(84,7,52,73,20)] []))) (.F 8 72 85 (.F 19 33 40 (.F
  12 7 26 (.F 59 73 80 (.C [(84,20,66,52,79)] []) (.S1 79 84 (.E))) (.C [(80,59,73,20,66)] [])) (.F 7 52 84
  (.C [(80,59,73,20,66)] []) (.S1 59 80 (.E)))) (.S1 59 73 (.F 12 7 33 (.C [(84,20,66,52,79)] []) (.S1 20
  66 (.E)))))) (.D 72 8 (.S1 72 0 (.F 40 13 85 (.F 59 73 80 (.C [(84,20,66,52,79)] []) (.S1 79 84 (.E)))
  (.C [(84,20,73,52,79)] []))))))) (.S1 55 60 (.S1 80 0 (.F 8 13 72 (.F 19 33 40 (.F 12 7 26 (.C
  [(84,20,73,52,79)] []) (.S1 20 73 (.E))) (.C [(84,7,52,73,20)] [])) (.F 12 7 33 (.C [(84,20,73,52,79)]
  []) (.S1 20 73 (.E)))))))) (.D 37 23 (.S1 30 44 (.S1 37 0 (.F 48 62 69 (.F 55 17 60 (.F 59 73 80 (.D 85
  40 (.S1 85 0 (.F 19 33 72 (.F 12 7 26 (.C [(84,20,66,52,79)] []) (.S1 20 66 (.E))) (.C [(84,7,52,66,20)]
  [])))) (.F 7 12 84 (.M [(19,72),(33,79),(26,40)]) (.D 40 19 (.E)))) (.S1 40 85 (.S1 72 0 (.F 59 73 80 (.C
  [(84,20,66,52,79)] []) (.S1 79 84 (.E)))))) (.F 7 52 84 (.F 20 66 73 (.S1 59 80 (.D 85 40 (.S1 85 0 (.C
  [(79,26,72,19,33)] [])))) (.D 85 40 (.S1 85 0 (.C [(79,26,72,19,33)] [])))) (.D 33 19 (.D 72 26 (.S1 33 0
  (.S1 40 85 (.S1 59 80 (.E))))))))))))) (.S1 48 69 (.F 12 26 33 (.S1 60 0 (.F 44 23 30 (.F 37 32 51 (.D 56
  11 (.S1 56 0 (.F 24 19 88 (.F 52 66 73 (.F 59 13 80 (.C [(85,8,72,67,40)] []) (.S1 67 72 (.E))) (.C
  [(85,8,72,67,40)] [])) (.F 8 13 85 (.C [(80,59,73,52,66)] []) (.S1 52 73 (.E)))))) (.S1 8 0 (.S1 19 40
  (.S1 52 73 (.S1 67 88 (.E)))))) (.D 56 11 (.S1 56 0 (.F 24 19 88 (.C [(52,66,13,59,73),(8,72,67,40,85)]
  []) (.D 85 8 (.S1 85 0 (.C [(73,52,66,13,59)] [])))))))) (.D 88 11 (.D 56 51 (.S1 56 0 (.S1 88 0 (.C
  [(44,23,37,32,30)] [(8,13),(52,66),(59,73),(80,85)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_3 : verify R1 cert_g1_3 0x1318b2cd9991b33659a3980 14 = true := by decide +kernel

private def cert_g1_4 : Cert :=
  .D 49 11 (.S1 49 0 (.F 36 41 50 (.F 43 29 48 (.F 24 26 69 (.F 60 7 33 (.F 67 40 72 (.F 79 52 84 (.B 61
  (.S1 13 18 (.C [(20,25,30,68,73),(32,37,42,80,85)] [])) (.F 56 18 42 (.F 8 13 85 (.B 30 (.D 37 23 (.S1 37
  0 (.C [(80,59,73,20,66)] []))) (.B 80 (.D 25 20 (.S1 25 0 (.S1 32 37 (.S1 68 73 (.E))))) (.C
  [(75,37,23,68,73),(20,25,59,32,66)] []))) (.F 20 25 73 (.C [(75,30,68,23,37)] []) (.E))) (.S1 66 68 (.D
  30 25 (.S1 30 0 (.S1 59 73 (.E))))))) (.F 13 8 59 (.F 56 42 61 (.F 68 23 30 (.C [(85,32,37,75,80)] [])
  (.E)) (.D 68 30 (.S1 32 85 (.E)))) (.S1 56 0 (.C [(75,30,68,23,37)] [])))) (.D 56 18 (.S1 56 0 (.F 79 52
  84 (.B 30 (.D 37 23 (.S1 37 0 (.C [(80,59,73,20,66)] []))) (.B 80 (.D 25 20 (.S1 25 0 (.S1 32 37 (.S1 68
  73 (.E))))) (.C [(75,37,23,68,73),(20,25,59,32,66)] []))) (.F 59 32 80 (.C [(75,30,68,23,37)] [])
  (.E)))))) (.D 72 8 (.S1 72 0 (.B 61 (.S1 13 18 (.C [(20,25,30,68,73),(32,37,42,80,85)] [])) (.F 56 18 42
  (.F 40 13 85 (.B 30 (.D 37 23 (.S1 37 0 (.C [(80,59,73,20,66)] []))) (.B 80 (.D 25 20 (.S1 25 0 (.S1 32
  37 (.S1 68 73 (.E))))) (.C [(75,37,23,68,73),(20,25,59,32,66)] []))) (.F 20 25 73 (.C [(75,30,68,23,37)]
  []) (.E))) (.S1 66 68 (.D 30 25 (.S1 30 0 (.S1 59 73 (.E)))))))))) (.S1 33 0 (.F 7 52 84 (.F 37 32 75 (.F
  30 25 68 (.F 56 18 61 (.F 8 13 85 (.C [(80,59,73,20,66)] []) (.S1 20 73 (.E))) (.S1 73 0 (.S1 80 85
  (.E)))) (.S1 80 85 (.C [(61,8,13,18,56)] []))) (.S1 8 13 (.S1 20 25 (.E)))) (.D 68 30 (.S1 56 61 (.S1 68
  0 (.F 8 13 85 (.C [(75,37,32,59,80)] []) (.S1 37 75 (.E))))))))) (.D 72 26 (.S1 72 0 (.F 33 60 79 (.F 7
  52 84 (.B 66 (.S1 18 23 (.D 30 25 (.S1 30 0 (.S1 37 42 (.S1 40 85 (.S1 59 73 (.E))))))) (.B 59 (.D 20 18
  (.S1 20 0 (.S1 30 68 (.S1 23 37 (.D 42 40 (.E)))))) (.C
  [(61,23,18,13,40),(20,25,30,68,73),(32,37,42,80,85)] []))) (.F 13 40 59 (.D 61 23 (.D 68 30 (.S1 61 0
  (.S1 68 0 (.C [(85,32,37,42,80)] []))))) (.D 37 23 (.E)))) (.B 66 (.S1 18 23 (.D 30 25 (.S1 30 0 (.S1 37
  42 (.S1 40 85 (.S1 59 73 (.E))))))) (.B 59 (.D 20 18 (.S1 20 0 (.S1 30 68 (.S1 23 37 (.D 42 40 (.E))))))
  (.C [(61,23,18,13,40),(20,25,30,68,73),(32,37,42,80,85)] []))))))) (.D 73 59 (.S1 25 30 (.S1 73 0 (.F 24
  26 69 (.D 60 33 (.S1 60 0 (.C [(37,32,18,56,42),(67,40,13,8,72)] [(61,66),(80,85)]))) (.D 37 32 (.S1 33 0
  (.S1 37 0 (.M [(8,13),(18,56),(61,66),(80,85)]))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_4 : verify R1 cert_g1_4 0x318b3c39170f3367942980 14 = true := by decide +kernel

private def cert_g1_5 : Cert :=
  .F 30 32 51 (.F 48 43 62 (.F 49 11 63 (.F 55 41 60 (.F 56 29 42 (.F 59 13 73 (.F 8 72 85 (.F 20 66 84
  (.F 7 12 52 (.B 79 (.D 24 19 (.S1 24 0 (.S1 31 36 (.S1 40 67 (.E))))) (.C
  [(74,36,31,26,40),(19,24,81,67,33)] [])) (.C [(81,24,19,40,67)] [(36,74)])) (.C
  [(12,26,24,19,33),(36,74,40,67,81)] [])) (.S1 24 81 (.D 36 31 (.S1 36 0 (.F 12 7 33 (.C
  [(84,20,66,52,79)] []) (.S1 20 66 (.E))))))) (.S1 85 0 (.F 7 12 84 (.B 79 (.D 24 19 (.S1 24 0 (.S1 31 36
  (.S1 67 72 (.E))))) (.C [(74,36,31,26,72),(19,24,81,67,33)] [])) (.C [(81,24,19,72,67)] [(36,74)]))))
  (.S1 36 81 (.S1 85 0 (.F 13 59 66 (.F 19 33 72 (.F 12 7 26 (.C [(84,20,73,52,79)] []) (.S1 20 73 (.E)))
  (.C [(84,7,52,73,20)] [])) (.F 7 12 84 (.C [(79,26,72,19,33)] []) (.S1 19 72 (.E))))))) (.S1 12 0 (.D 84
  31 (.S1 84 0 (.F 24 19 29 (.D 56 42 (.S1 56 0 (.C [(52,66,13,59,73),(8,72,67,40,85)] []))) (.S1 42 0 (.S1
  85 0 (.C [(73,52,66,13,59)] [])))))))) (.S1 59 73 (.F 8 72 85 (.F 20 41 66 (.S1 55 60 (.C
  [(7,12,26,31,52),(67,33,79,74,40)] [(19,24)])) (.M [(12,26),(19,24),(31,33),(40,67),(60,74)])) (.S1 24 0
  (.C [(79,33,12,7,41)] [(20,66),(31,52),(55,60)]))))) (.S1 55 0 (.F 49 11 63 (.D 56 42 (.S1 56 0 (.F 36 31
  74 (.F 59 13 73 (.F 8 72 85 (.F 19 33 40 (.F 12 7 26 (.C [(84,20,66,52,79)] []) (.S1 20 66 (.E))) (.C
  [(84,7,52,66,20)] [])) (.F 12 7 33 (.C [(84,20,66,52,79)] []) (.S1 20 66 (.E)))) (.S1 85 0 (.F 7 12 84
  (.C [(79,26,72,19,33)] []) (.S1 19 72 (.E))))) (.S1 7 12 (.D 85 8 (.S1 19 0 (.S1 85 0 (.C
  [(73,20,66,13,59)] [])))))))) (.S1 59 73 (.S1 20 66 (.F 7 12 52 (.F 8 72 85 (.F 19 33 40 (.D 31 26 (.S1
  31 0 (.S1 74 79 (.E)))) (.E)) (.S1 31 33 (.E))) (.M [(8,85),(72,74),(19,40)]))))))) (.F 8 29 42 (.F 19 33
  40 (.F 12 7 26 (.C [(81,36,31,52,79)] [(20,73),(41,55),(43,48),(60,74),(62,67),(63,84)]) (.S1 20 73 (.D
  63 36 (.S1 55 0 (.S1 63 0 (.S1 74 0 (.M [(43,48),(62,67)]))))))) (.D 55 41 (.D 62 48 (.S1 43 81 (.S1 36
  63 (.S1 55 0 (.S1 62 0 (.M [(7,52),(20,73)])))))))) (.S1 19 33 (.S1 48 62 (.M
  [(7,12),(20,41),(26,60),(36,81),(52,73),(79,84)]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_5 : verify R1 cert_g1_5 0x32870cd99b0f13e5183980 14 = true := by decide +kernel

private def cert_g1_6 : Cert :=
  .S1 48 62 (.F 36 41 81 (.S1 55 60 (.B 66 (.S1 18 0 (.D 73 59 (.S1 73 0 (.F 7 12 84 (.F 11 25 49 (.F 30
  44 51 (.S1 37 42 (.D 85 40 (.S1 85 0 (.C [(79,26,72,19,33)] [])))) (.M [(19,33),(26,40)])) (.S1 37 42 (.D
  85 40 (.S1 85 0 (.C [(79,26,72,19,33)] []))))) (.C [(11,25,30,44,49),(19,40,85,51,72)] [(37,42)]))))) (.F
  61 40 59 (.F 19 33 72 (.F 12 7 26 (.F 79 52 84 (.F 73 20 68 (.F 18 13 32 (.C
  [(11,25,30,44,49),(37,42,80,85,51)] []) (.S1 25 0 (.D 80 42 (.S1 44 49 (.E))))) (.S1 13 51 (.D 49 44 (.S1
  49 0 (.C [(85,32,37,42,80)] []))))) (.F 13 11 51 (.D 68 30 (.D 49 44 (.S1 49 0 (.S1 68 0 (.C
  [(85,32,37,42,80)] []))))) (.E))) (.F 73 20 68 (.F 18 13 32 (.C [(11,25,30,44,49),(37,42,80,85,51)] [])
  (.S1 25 0 (.D 80 42 (.S1 44 49 (.E))))) (.S1 13 51 (.D 49 44 (.S1 49 0 (.C [(85,32,37,42,80)] []))))))
  (.F 7 52 84 (.F 13 11 18 (.D 49 44 (.S1 49 0 (.C [(20,25,30,68,73),(32,37,42,80,85)] []))) (.S1 30 44
  (.S1 37 42 (.S1 73 0 (.S1 80 85 (.E)))))) (.D 13 11 (.S1 13 0 (.D 68 30 (.D 49 44 (.S1 49 0 (.S1 68 0 (.C
  [(85,32,37,42,80)] []))))))))) (.S1 37 51 (.S1 72 0 (.C [(68,11,49,44,30)]
  [(7,12),(18,52),(20,84),(33,79)])))))) (.S1 84 0 (.F 12 26 33 (.F 19 40 72 (.F 49 44 51 (.F 30 25 32 (.S1
  37 42 (.D 85 80 (.S1 85 0 (.C [(73,52,18,13,59)] [(61,66)])))) (.S1 13 0 (.S1 42 80 (.E)))) (.M
  [(18,32),(25,52),(59,61),(66,80)])) (.D 37 32 (.S1 18 52 (.S1 37 0 (.D 49 44 (.D 30 25 (.S1 30 0 (.S1 49
  0 (.D 73 59 (.S1 66 80 (.E))))))))))) (.F 49 44 51 (.F 30 25 32 (.S1 37 42 (.D 85 80 (.S1 85 0 (.C
  [(73,52,18,13,59)] [(61,66)])))) (.S1 13 0 (.S1 42 80 (.E)))) (.M [(18,32),(25,52),(59,61),(66,80)])))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_6 : verify R1 cert_g1_6 0x338314789b1733461c3880 14 = true := by decide +kernel

private def cert_g1_7 : Cert :=
  .S1 8 72 (.F 37 32 51 (.F 24 62 81 (.F 43 41 48 (.F 36 31 50 (.S1 55 60 (.F 12 7 33 (.F 44 30 49 (.F 56
  11 18 (.C [(68,66,80,59,73),(20,25,52,79,84)] []) (.D 73 59 (.S1 66 80 (.S1 73 0 (.S1 79 84 (.E)))))) (.D
  56 18 (.S1 56 0 (.F 59 73 80 (.C [(84,20,66,52,79)] []) (.S1 79 84 (.E)))))) (.F 18 20 56 (.C
  [(44,30,25,11,49),(59,73,68,66,80)] []) (.D 68 30 (.S1 44 49 (.S1 59 80 (.E))))))) (.S1 7 60 (.S1 79 0
  (.F 18 20 56 (.C [(44,30,25,11,49),(59,73,68,66,80)] []) (.D 68 30 (.S1 44 49 (.S1 59 80 (.E)))))))) (.S1
  12 33 (.D 84 31 (.S1 60 0 (.S1 84 0 (.F 18 52 56 (.D 73 59 (.S1 66 80 (.S1 73 0 (.C [(49,11,25,30,44)]
  [])))) (.S1 30 44 (.S1 49 0 (.S1 59 80 (.E)))))))))) (.D 56 18 (.D 49 44 (.S1 49 0 (.D 55 50 (.S1 55 0
  (.S1 56 0 (.F 12 7 33 (.C [(84,20,25,52,31)] [(30,68),(59,73),(66,80)]) (.M
  [(20,25),(30,68),(59,73),(66,80)]))))))))) (.S1 44 0 (.S1 80 0 (.F 25 20 52 (.D 73 68 (.S1 73 0 (.B 41
  (.S1 48 50 (.S1 12 33 (.S1 31 84 (.E)))) (.F 43 48 81 (.D 62 60 (.D 55 50 (.D 36 31 (.S1 36 0 (.S1 55 0
  (.S1 62 0 (.C [(84,7,12,33,79)] []))))))) (.S1 55 0 (.M [(7,12),(31,33)])))))) (.S1 12 33 (.S1 36 81 (.S1
  43 48 (.S1 55 60 (.E)))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_7 : verify R1 cert_g1_7 0x138314599f1a33c3141980 14 = true := by decide +kernel

private def cert_g1_8 : Cert :=
  .S1 48 50 (.D 84 31 (.D 73 59 (.S1 73 0 (.S1 84 0 (.F 12 26 33 (.F 19 24 72 (.D 74 60 (.S1 67 81 (.S1 74
  0 (.F 25 11 30 (.F 44 42 49 (.F 37 32 51 (.F 18 13 56 (.C [(85,8,61,66,80)] []) (.S1 80 85 (.E))) (.S1 8
  61 (.E))) (.D 85 32 (.D 18 13 (.S1 18 0 (.S1 61 66 (.E)))))) (.S1 18 0 (.S1 37 42 (.C [(85,8,61,66,80)]
  []))))))) (.S1 60 0 (.C [(85,32,37,42,80),(18,13,66,61,56),(11,25,30,44,49)] []))) (.D 81 11 (.S1 25 30
  (.S1 74 0 (.S1 81 0 (.F 44 42 49 (.F 37 32 51 (.F 18 13 56 (.C [(85,8,61,66,80)] []) (.S1 80 85 (.E)))
  (.S1 8 61 (.E))) (.D 85 32 (.D 18 13 (.S1 18 0 (.S1 61 66 (.E)))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_8 : verify R1 cert_g1_8 0x33070c390f1423c70c3900 14 = true := by decide +kernel

private def cert_g1_9 : Cert :=
  .S1 18 20 (.S1 30 44 (.S1 37 42 (.S1 43 48 (.D 73 59 (.S1 73 0 (.F 55 50 60 (.F 7 12 84 (.F 36 31 74 (.F
  61 8 66 (.S1 80 85 (.F 62 24 67 (.C [(79,26,72,19,33)] []) (.E))) (.C [(62,24,19,33,67)] [(26,79)])) (.S1
  19 24 (.S1 62 67 (.C [(85,8,61,66,80)] [])))) (.S1 36 74 (.C [(19,24,62,67,72),(8,61,66,80,85)] []))) (.D
  24 19 (.S1 24 0 (.S1 31 0 (.S1 67 72 (.S1 79 0 (.C [(85,8,61,66,80)] []))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_9 : verify R1 cert_g1_9 0x31870c78851c32c51c1180 14 = true := by decide +kernel

private def cert_g1_tail : Cert :=
  .S1 43 48 (.D 49 44 (.S1 49 0 (.F 37 32 42 (.F 30 25 68 (.F 55 50 60 (.F 7 12 84 (.F 36 31 74 (.F 56 18
  61 (.F 20 66 73 (.F 13 8 59 (.S1 80 85 (.F 62 24 67 (.C [(79,26,72,19,33)] []) (.E))) (.C
  [(62,24,19,33,67)] [(26,79)])) (.D 85 8 (.S1 85 0 (.F 62 24 67 (.C [(79,26,72,19,33)] []) (.E))))) (.S1
  73 0 (.S1 80 85 (.F 62 24 67 (.C [(79,26,72,19,33)] []) (.E))))) (.S1 19 24 (.S1 62 67 (.F 56 18 61 (.F 8
  13 85 (.C [(80,59,73,20,66)] []) (.S1 20 73 (.E))) (.S1 73 0 (.S1 80 85 (.E))))))) (.S1 36 74 (.D 73 59
  (.S1 73 0 (.F 18 13 56 (.C [(19,24,62,67,72),(8,61,66,80,85)] []) (.S1 80 85 (.C [(72,19,24,62,67)]
  []))))))) (.D 24 19 (.S1 24 0 (.S1 31 0 (.S1 67 72 (.S1 79 0 (.F 56 18 61 (.F 8 13 85 (.C
  [(80,59,73,20,66)] []) (.S1 20 73 (.E))) (.S1 73 0 (.S1 80 85 (.E)))))))))) (.S1 80 85 (.F 13 8 18 (.S1
  56 61 (.F 55 50 60 (.F 7 12 84 (.F 36 31 74 (.F 62 24 67 (.C [(79,26,72,19,33)] []) (.E)) (.S1 19 24 (.S1
  62 67 (.E)))) (.S1 36 74 (.C [(72,19,24,62,67)] []))) (.D 24 19 (.S1 24 0 (.S1 31 0 (.S1 67 72 (.E)))))))
  (.F 19 24 33 (.D 67 62 (.S1 67 0 (.F 55 50 60 (.F 7 12 84 (.C [(79,26,31,36,74)] []) (.S1 36 74 (.E)))
  (.E)))) (.S1 7 84 (.D 74 36 (.E))))))) (.S1 13 0 (.D 25 20 (.S1 25 0 (.S1 61 0 (.S1 68 73 (.F 55 50 60
  (.F 7 12 84 (.F 36 31 74 (.F 62 24 67 (.C [(79,26,72,19,33)] []) (.E)) (.S1 19 24 (.S1 62 67 (.E)))) (.S1
  36 74 (.C [(72,19,24,62,67)] []))) (.D 24 19 (.S1 24 0 (.S1 31 0 (.S1 67 72 (.E))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g1_tail : verify R1 cert_g1_tail 0x31871c79871c33c71c3180 15 = true := by decide +kernel

private lemma P_g1 : P R1 0x13f9f3cf99f1f33e79f3f90 15 := by
  have hinv_0 : ∀ x : Fin 91, (0x13f9f3cf99f1f33e79f3f90 : ℕ).testBit (invG 1 x).val = (0x13f9f3cf99f1f33e79f3f90 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R1 (clrv R1 0x13f9f3cf99f1f33e79f3f90 10) 14 := by
    have heq : clrv R1 0x13f9f3cf99f1f33e79f3f90 10 = 0x13e9b34781e0f13669f2a90 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_0
  have hrem_0 : rem2 0x13f9f3cf99f1f33e79f3f90 10 (invG 1 ⟨10, by omega⟩).val = 0x13b9f3cf99f1f33e79f3b90 := by decide +kernel
  have hinv_1 : ∀ x : Fin 91, (0x13b9f3cf99f1f33e79f3b90 : ℕ).testBit (invG 1 x).val = (0x13b9f3cf99f1f33e79f3b90 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R1 (clrv R1 0x13b9f3cf99f1f33e79f3b90 9) 14 := by
    have heq : clrv R1 0x13b9f3cf99f1f33e79f3b90 9 = 0x13b1d38b91f1723a71f3100 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_1
  have hrem_1 : rem2 0x13b9f3cf99f1f33e79f3b90 9 (invG 1 ⟨9, by omega⟩).val = 0x1339f3cf99f1f33e79f3990 := by decide +kernel
  have hinv_2 : ∀ x : Fin 91, (0x1339f3cf99f1f33e79f3990 : ℕ).testBit (invG 1 x).val = (0x1339f3cf99f1f33e79f3990 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R1 (clrv R1 0x1339f3cf99f1f33e79f3990 16) 14 := by
    have heq : clrv R1 0x1339f3cf99f1f33e79f3990 16 = 0x1329d1c999b1713a79a3190 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_2
  have hrem_2 : rem2 0x1339f3cf99f1f33e79f3990 16 (invG 1 ⟨16, by omega⟩).val = 0x1338f3cf99f1f33e79e3990 := by decide +kernel
  have hinv_3 : ∀ x : Fin 91, (0x1338f3cf99f1f33e79e3990 : ℕ).testBit (invG 1 x).val = (0x1338f3cf99f1f33e79e3990 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R1 (clrv R1 0x1338f3cf99f1f33e79e3990 4) 14 := by
    have heq : clrv R1 0x1338f3cf99f1f33e79e3990 4 = 0x1318b2cd9991b33659a3980 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_3
  have hrem_3 : rem2 0x1338f3cf99f1f33e79e3990 4 (invG 1 ⟨4, by omega⟩).val = 0x338f3cf99f1f33e79e3980 := by decide +kernel
  have hinv_4 : ∀ x : Fin 91, (0x338f3cf99f1f33e79e3980 : ℕ).testBit (invG 1 x).val = (0x338f3cf99f1f33e79e3980 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R1 (clrv R1 0x338f3cf99f1f33e79e3980 17) 14 := by
    have heq : clrv R1 0x338f3cf99f1f33e79e3980 17 = 0x318b3c39170f3367942980 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_4
  have hrem_4 : rem2 0x338f3cf99f1f33e79e3980 17 (invG 1 ⟨17, by omega⟩).val = 0x33873cf99f1f33e79c3980 := by decide +kernel
  have hinv_5 : ∀ x : Fin 91, (0x33873cf99f1f33e79c3980 : ℕ).testBit (invG 1 x).val = (0x33873cf99f1f33e79c3980 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R1 (clrv R1 0x33873cf99f1f33e79c3980 23) 14 := by
    have heq : clrv R1 0x33873cf99f1f33e79c3980 23 = 0x32870cd99b0f13e5183980 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_5
  have hrem_5 : rem2 0x33873cf99f1f33e79c3980 23 (invG 1 ⟨23, by omega⟩).val = 0x33871cf99f1f33e71c3980 := by decide +kernel
  have hinv_6 : ∀ x : Fin 91, (0x33871cf99f1f33e71c3980 : ℕ).testBit (invG 1 x).val = (0x33871cf99f1f33e71c3980 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R1 (clrv R1 0x33871cf99f1f33e71c3980 29) 14 := by
    have heq : clrv R1 0x33871cf99f1f33e71c3980 29 = 0x338314789b1733461c3880 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_6
  have hrem_6 : rem2 0x33871cf99f1f33e71c3980 29 (invG 1 ⟨29, by omega⟩).val = 0x33871c799f1f33c71c3980 := by decide +kernel
  have hinv_7 : ∀ x : Fin 91, (0x33871c799f1f33c71c3980 : ℕ).testBit (invG 1 x).val = (0x33871c799f1f33c71c3980 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R1 (clrv R1 0x33871c799f1f33c71c3980 40) 14 := by
    have heq : clrv R1 0x33871c799f1f33c71c3980 40 = 0x138314599f1a33c3141980 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_7
  have hrem_7 : rem2 0x33871c799f1f33c71c3980 40 (invG 1 ⟨40, by omega⟩).val = 0x33871c798f1e33c71c3980 := by decide +kernel
  have hinv_8 : ∀ x : Fin 91, (0x33871c798f1e33c71c3980 : ℕ).testBit (invG 1 x).val = (0x33871c798f1e33c71c3980 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R1 (clrv R1 0x33871c798f1e33c71c3980 41) 14 := by
    have heq : clrv R1 0x33871c798f1e33c71c3980 41 = 0x33070c390f1423c70c3900 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_8
  have hrem_8 : rem2 0x33871c798f1e33c71c3980 41 (invG 1 ⟨41, by omega⟩).val = 0x33871c79871c33c71c3980 := by decide +kernel
  have hinv_9 : ∀ x : Fin 91, (0x33871c79871c33c71c3980 : ℕ).testBit (invG 1 x).val = (0x33871c79871c33c71c3980 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R1 (clrv R1 0x33871c79871c33c71c3980 11) 14 := by
    have heq : clrv R1 0x33871c79871c33c71c3980 11 = 0x31870c78851c32c51c1180 := by decide +kernel
    rw [heq]; exact verify_sound R1_symm R1_irrefl _ _ _ ok_g1_9
  have hrem_9 : rem2 0x33871c79871c33c71c3980 11 (invG 1 ⟨11, by omega⟩).val = 0x31871c79871c33c71c3180 := by decide +kernel
  have htail : P R1 0x31871c79871c33c71c3180 15 := verify_sound R1_symm R1_irrefl _ _ _ ok_g1_tail
  have hp_9 : P R1 0x33871c79871c33c71c3980 15 := P_sym_step (by omega) R1_inv1 _ 11 14 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact htail)
  have hp_8 : P R1 0x33871c798f1e33c71c3980 15 := P_sym_step (by omega) R1_inv1 _ 41 14 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R1 0x33871c799f1f33c71c3980 15 := P_sym_step (by omega) R1_inv1 _ 40 14 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R1 0x33871cf99f1f33e71c3980 15 := P_sym_step (by omega) R1_inv1 _ 29 14 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R1 0x33873cf99f1f33e79c3980 15 := P_sym_step (by omega) R1_inv1 _ 23 14 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R1 0x338f3cf99f1f33e79e3980 15 := P_sym_step (by omega) R1_inv1 _ 17 14 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R1 0x1338f3cf99f1f33e79e3990 15 := P_sym_step (by omega) R1_inv1 _ 4 14 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R1 0x1339f3cf99f1f33e79f3990 15 := P_sym_step (by omega) R1_inv1 _ 16 14 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R1 0x13b9f3cf99f1f33e79f3b90 15 := P_sym_step (by omega) R1_inv1 _ 9 14 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R1 0x13f9f3cf99f1f33e79f3f90 15 := P_sym_step (by omega) R1_inv1 _ 10 14 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Certificates for minimum cyclic gap `g = 3` (`cap = 14`, 12 spine steps). -/

private def cert_g3_0 : Cert :=
  .B 61 (.S2 35 36 81 (.F 68 22 54 (.F 55 9 28 (.F 87 42 85 (.F 43 29 44 (.K [] [(6,51,52),(18,19,20)] []
  [(25,71),(31,32),(72,74),(78,79),(83,84)]) (.D 32 18 (.S1 32 0 (.M [(19,20),(25,52),(51,72),(79,84)]))))
  (.K [] [(18,19,20)] [] [(6,52),(25,78),(29,31),(72,74)])) (.S1 87 0 (.K [] [(6,51,52),(18,19,20)] []
  [(25,71),(31,32),(44,78),(83,84)]))) (.K [] [(28,29,74),(83,84,85)] []
  [(6,44),(18,19),(25,71),(31,32),(42,87),(51,72)]))) (.B 54 (.F 35 36 62 (.B 85 (.D 31 29 (.S1 31 0 (.S1
  66 0 (.K [] [(42,43,44)] [] [(6,63),(18,19),(22,23),(25,78),(72,74)])))) (.F 47 42 74 (.F 87 23 66 (.S1
  28 29 (.F 15 72 79 (.S1 22 43 (.F 19 18 83 (.M [(6,44),(25,71),(63,84),(31,32),(51,78)]) (.E))) (.D 83 6
  (.S1 25 63 (.S1 18 32 (.E)))))) (.D 43 29 (.S1 31 84 (.D 63 6 (.S1 43 0 (.S1 63 0 (.M
  [(15,72),(19,83),(51,78)]))))))) (.S1 22 23 (.M [(6,51),(18,19),(25,71),(31,84),(32,66),(78,83)])))) (.S1
  29 43 (.M [(6,44),(18,19),(23,87),(25,78),(32,66),(42,47),(51,72),(71,85),(79,84)]))) (.F 55 9 28 (.B 18
  (.F 25 59 78 (.F 62 35 83 (.K [] [(42,43,44)] [(6,40,74,72,51),(29,15,79,84,31)]
  [(22,68),(36,81),(47,85),(66,87)]) (.D 31 29 (.S1 31 0 (.D 44 42 (.D 44 43 (.S1 44 0 (.S1 51 72 (.D 87 66
  (.S1 87 0 (.M [(15,68),(22,79),(47,74)])))))))))) (.D 62 35 (.S1 62 0 (.M
  [(15,29),(22,68),(36,81),(31,84),(42,43),(47,85),(66,87),(72,74)])))) (.B 15 (.F 19 40 83 (.F 62 35 63
  (.D 84 31 (.S1 84 0 (.K [] [(6,51,52)] [(47,74,88,43,81),(59,25,71,66,32)] [(22,75),(23,87),(44,78)])))
  (.D 59 32 (.S1 31 52 (.S1 47 74 (.D 75 22 (.S1 43 44 (.S1 23 87 (.S1 51 78 (.S1 59 0 (.S1 66 71
  (.E))))))))))) (.D 75 22 (.D 63 25 (.D 59 32 (.S1 31 52 (.S1 43 44 (.S1 23 87 (.S1 47 0 (.S1 51 0 (.S1 59
  0 (.S1 63 0 (.S1 66 71 (.E))))))))))))) (.F 16 43 62 (.B 6 (.S1 19 72 (.K []
  [(22,23,68),(29,74,75),(35,36,81),(42,87,88)] [] [(25,71),(31,84),(32,66),(47,85),(78,79)])) (.F 59 25 32
  (.B 74 (.S1 35 81 (.K [] [(22,23,68),(83,84,85)] [] [(19,20),(31,52),(42,63),(44,71),(51,78),(66,87)]))
  (.F 75 22 29 (.B 85 (.D 72 19 (.S1 20 66 (.S1 72 0 (.K [] [(35,36,81)] []
  [(23,44),(31,52),(42,88),(63,68),(78,79)])))) (.B 42 (.S1 23 68 (.S2 35 36 81 (.M
  [(19,20),(31,52),(51,72),(66,71),(78,79),(83,84)]))) (.B 83 (.D 40 35 (.S1 40 0 (.D 79 52 (.S1 31 36 (.S1
  51 72 (.S1 63 68 (.D 47 20 (.S1 47 0 (.S1 79 0 (.C [(87,23,44,71,66)] [])))))))))) (.B 52 (.D 81 35 (.D
  81 36 (.S1 81 0 (.D 88 87 (.S1 88 0 (.M [(19,20),(23,44),(40,78),(63,68),(71,72)])))))) (.F 51 72 78 (.F
  19 20 40 (.F 44 23 71 (.K [] [(35,36,81)] [] [(31,88),(47,68),(66,87),(63,84)]) (.S1 47 81 (.S1 79 84 (.D
  63 36 (.S1 31 88 (.E)))))) (.D 71 44 (.S1 71 0 (.S1 79 81 (.M [(23,68),(31,36),(87,88)]))))) (.K []
  [(35,36,81)] [] [(20,47),(23,68),(31,88),(66,87),(63,84)])))))) (.D 84 83 (.S1 84 85 (.K [] [(42,87,88)]
  [] [(19,40),(35,81),(44,78),(47,52),(51,72),(66,71)]))))) (.S2 29 74 75 (.D 44 42 (.S1 44 0 (.S1 51 72
  (.S1 87 88 (.K [] [(35,36,81)] [] [(19,40),(22,79),(83,84),(47,68)])))))))) (.D 75 74 (.D 36 31 (.S1 36 0
  (.S1 75 0 (.B 85 (.D 72 19 (.S1 72 0 (.M [(6,20),(23,68),(25,59),(52,66),(78,79)]))) (.F 84 20 79 (.K []
  [(6,51,52)] [(87,23,25,71,66)] [(19,72),(40,78),(32,59),(47,68)]) (.D 68 23 (.S1 32 59 (.S1 40 0 (.S1 51
  72 (.E)))))))))))))) (.S1 87 88 (.S1 35 40 (.F 16 15 18 (.D 75 22 (.D 68 63 (.S1 68 0 (.S1 75 0 (.B 6
  (.S1 19 72 (.D 71 25 (.D 84 31 (.E)))) (.C [(44,71,72,51,78),(32,31,52,25,59)] [(19,20),(83,84)]))))))
  (.S1 22 0 (.S1 31 84 (.M [(6,44),(25,59),(51,78)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_0 : verify R3 cert_g3_0 0x1bacd94e8d89d19b2dd8240 14 = true := by decide +kernel

private def cert_g3_1 : Cert :=
  .B 40 (.D 59 25 (.S1 59 0 (.F 51 50 72 (.F 55 9 28 (.S1 7 71 (.F 44 23 43 (.D 87 66 (.S1 87 0 (.C
  [(83,62,16,11,81),(47,20,18,63,68)] [(15,79),(22,75)]))) (.S1 11 75 (.D 79 15 (.D 47 20 (.S1 47 0 (.D 63
  62 (.E)))))))) (.S1 44 71 (.S1 83 0 (.S1 87 0 (.M [(15,16),(18,20),(22,75),(63,68)]))))) (.D 44 43 (.S1
  44 0 (.D 87 66 (.S1 87 0 (.C [(83,62,9,11,81)] [(7,28),(18,75),(20,47),(22,79),(63,68)])))))))) (.F 35 62
  81 (.B 23 (.D 55 54 (.S1 55 0 (.F 7 6 71 (.D 59 13 (.D 63 42 (.D 43 16 (.S1 11 75 (.S1 43 0 (.S1 59 0
  (.S1 63 0 (.F 39 66 85 (.F 47 20 74 (.C [(79,15,72,51,78)] [(19,83)]) (.S1 51 78 (.E))) (.S1 19 72 (.S1
  74 79 (.E))))))))))) (.S1 19 0 (.S1 39 0 (.D 75 74 (.S1 75 0 (.S1 78 79 (.M
  [(13,15),(16,43),(42,47)]))))))))) (.B 20 (.F 39 44 85 (.D 87 42 (.S1 87 0 (.F 43 9 16 (.C
  [(7,28,55,50,71),(59,13,11,75,61)] [(51,72),(63,68),(74,79),(78,83)]) (.D 59 13 (.S1 28 74 (.S1 59 0 (.S1
  63 68 (.S1 71 72 (.S1 51 78 (.E)))))))))) (.S1 7 9 (.D 55 50 (.S1 55 0 (.S1 72 74 (.S1 79 0 (.M
  [(11,75),(13,59),(16,61),(63,68)]))))))) (.B 15 (.D 87 66 (.S1 87 0 (.F 19 18 83 (.F 22 43 75 (.F 39 25
  44 (.D 63 6 (.D 11 9 (.S1 11 0 (.S1 47 74 (.D 78 51 (.D 59 54 (.S1 59 0 (.S1 63 0 (.S1 78 0 (.C
  [(71,7,28,55,50)] [])))))))))) (.D 54 9 (.S1 7 28 (.S1 47 74 (.E))))) (.D 39 25 (.D 59 6 (.S1 39 0 (.S1
  47 0 (.D 78 51 (.S1 59 0 (.S1 63 0 (.S1 78 0 (.C [(71,7,28,55,50)] [])))))))))) (.S1 22 43 (.S1 44 0 (.D
  51 50 (.S1 51 0 (.K [] [(9,54,55)] [] [(7,28),(11,25),(47,74)])))))))) (.B 66 (.D 7 6 (.S1 7 0 (.K []
  [(42,43,44)] [(47,74,72,51,85),(59,25,11,16,54)] [(18,63),(19,83),(22,75),(50,55),(78,79)]))) (.F 87 42
  85 (.B 11 (.C [(7,28,55,50,71),(22,43,44,78,79)] [(18,39),(19,83),(47,74),(61,63),(51,72),(54,59)]) (.B
  18 (.K [] [(9,54,55)] [] [(6,83),(7,28),(22,68),(43,44),(25,59),(78,79),(47,61),(50,51),(72,74)]) (.F 19
  72 83 (.F 39 25 44 (.F 71 7 50 (.F 28 55 74 (.C [(6,59,54,68,63),(16,43,9,47,61)]
  [(13,51),(22,75),(78,79)]) (.D 78 51 (.S1 13 59 (.S1 6 63 (.D 61 16 (.D 43 22 (.E))))))) (.D 43 22 (.S1
  43 0 (.S1 78 79 (.M [(13,47),(54,59),(61,63),(74,75)]))))) (.K [] [(9,54,55)] []
  [(7,28),(13,47),(16,50),(22,68),(61,75),(74,79)])) (.F 7 9 28 (.D 79 22 (.S1 79 0 (.M
  [(16,43),(25,59),(39,44),(47,61),(50,55),(54,75),(63,68)]))) (.D 50 16 (.D 44 39 (.S1 44 0 (.S1 50 0 (.M
  [(22,68),(25,59),(61,63)]))))))))) (.K [] [(9,54,55)] []
  [(6,7),(11,13),(16,50),(18,19),(72,74),(22,68),(25,59),(61,75),(78,79)])))))) (.D 55 50 (.S1 55 0 (.K []
  [(18,19,20),(22,23,68)] [(7,6,51,72,71),(59,13,66,39,25)] [(15,42),(44,78),(74,75),(85,87)]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_1 : verify R3 cert_g3_1 0xaacd94e8cc9d8812ddaac0 14 = true := by decide +kernel

private def cert_g3_2 : Cert :=
  .B 40 (.S1 87 88 (.B 71 (.D 16 15 (.S1 16 0 (.D 68 22 (.D 75 29 (.S1 28 81 (.S1 32 59 (.D 58 20 (.D 52
  51 (.E))))))))) (.K [] [(50,51,52)] [(25,20,18,32,59),(22,68,15,29,75)]
  [(16,69),(28,33),(44,65),(58,72),(76,81),(83,84)]))) (.B 71 (.D 52 6 (.D 16 15 (.S1 16 61 (.D 68 22 (.D
  75 29 (.S1 39 84 (.D 87 42 (.D 52 51 (.D 65 19 (.D 65 20 (.D 58 13 (.S1 52 0 (.S1 58 59 (.S1 32 78 (.S1
  65 0 (.S1 68 0 (.D 75 74 (.S1 28 81 (.S1 35 88 (.E)))))))))))))))))))) (.B 83 (.D 35 33 (.S1 35 0 (.D 87
  42 (.S2 28 29 74 (.D 76 75 (.S1 76 0 (.S1 87 0 (.K [] [(15,16,61),(50,51,52)] []
  [(18,20),(22,68),(25,39),(32,59),(44,65),(58,72)])))))))) (.B 20 (.D 52 50 (.D 52 51 (.S1 13 59 (.S1 52 0
  (.S1 68 69 (.S1 16 61 (.D 29 74 (.D 72 26 (.S1 72 0 (.K [] [(32,33,78),(42,87,88)] []
  [(28,29),(35,81),(39,44),(75,76)])))))))))) (.F 22 68 75 (.B 51 (.D 84 39 (.D 87 42 (.S1 44 58 (.S1 84 0
  (.S1 87 88 (.K [] [(15,16,61),(28,29,74)] [] [(18,19),(25,26),(32,33),(35,69),(76,81)])))))) (.F 65 19 44
  (.B 15 (.S1 58 59 (.S1 87 88 (.K [] [(32,33,78)] []
  [(6,52),(18,39),(25,26),(28,74),(35,69),(50,84),(76,81)]))) (.B 88 (.S2 13 58 59 (.S1 16 69 (.D 72 26 (.D
  29 28 (.S1 29 0 (.D 84 39 (.S1 72 0 (.D 81 76 (.S1 81 0 (.S1 84 85 (.S2 32 33 78 (.E)))))))))))) (.F 61
  16 59 (.F 13 18 58 (.F 72 26 74 (.K [] [(32,33,78),(39,84,85)] []
  [(6,76),(28,81),(29,50),(35,69),(42,87),(25,52)]) (.D 78 32 (.D 78 33 (.S1 6 52 (.S1 35 81 (.S2 39 84 85
  (.E))))))) (.D 87 42 (.D 84 50 (.D 29 28 (.D 26 25 (.S1 26 0 (.S1 29 74 (.D 69 35 (.S1 69 0 (.D 81 76
  (.S1 6 33 (.E)))))))))))) (.D 29 28 (.S1 26 72 (.S1 29 74 (.S2 39 84 85 (.D 87 42 (.S1 52 0 (.S1 87 0 (.M
  [(33,35),(76,78)]))))))))))) (.K [] [(15,16,61),(28,29,74)] []
  [(13,59),(25,26),(32,85),(35,69),(50,52),(87,88)]))) (.S1 16 50 (.D 84 39 (.S1 84 85 (.D 87 42 (.S1 87 88
  (.K [] [(6,51,52),(13,58,59),(32,33,78)] [] [(19,72),(25,26),(28,81),(44,65)]))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_2 : verify R3 cert_g3_2 0x1ba5db22c1c158b365da040 14 = true := by decide +kernel

private def cert_g3_3 : Cert :=
  .F 39 40 44 (.B 74 (.D 55 50 (.S1 55 0 (.K [] [(16,61,62),(32,33,78)] []
  [(7,71),(11,68),(13,59),(23,87),(26,83),(35,81),(42,43),(51,52)]))) (.B 28 (.F 10 11 87 (.S1 68 69 (.K []
  [(50,51,52)] [] [(13,83),(16,43),(32,59),(78,79),(35,36),(61,88),(75,76),(71,72)])) (.S1 43 0 (.S1 59 61
  (.K [] [(50,51,52)] [] [(35,36),(69,83),(71,72),(76,78)])))) (.F 7 52 71 (.F 72 26 51 (.B 88 (.S1 10 55
  (.S1 13 59 (.D 68 23 (.S1 29 75 (.S2 32 33 78 (.S1 36 81 (.D 76 62 (.S1 16 69 (.E))))))))) (.B 76 (.D 87
  10 (.D 79 33 (.S1 79 0 (.S1 87 0 (.M [(11,32),(13,83),(16,43),(29,50),(59,61),(35,36),(68,69)]))))) (.B
  69 (.D 87 10 (.D 78 33 (.D 62 61 (.S1 62 0 (.S1 87 0 (.M
  [(11,13),(29,75),(43,81),(32,59),(36,50),(78,79)])))))) (.F 42 43 87 (.F 10 11 55 (.D 68 23 (.S1 68 0 (.F
  13 59 83 (.S2 32 33 78 (.S1 79 81 (.K [] [(16,61,62)] [] [(29,50),(35,36)]))) (.S1 16 50 (.S1 29 75 (.D
  79 33 (.E))))))) (.S1 23 61 (.S1 29 0 (.D 79 33 (.D 36 35 (.S1 36 0 (.S1 59 0 (.S1 62 83 (.E))))))))) (.D
  68 11 (.D 79 33 (.D 55 50 (.D 36 35 (.S1 36 0 (.S1 55 0 (.D 75 61 (.S1 62 83 (.S1 13 59 (.S1 32 78
  (.E))))))))))))))) (.D 36 35 (.D 33 32 (.S1 33 0 (.S1 36 81 (.S1 59 61 (.F 29 43 75 (.K []
  [(23,68,69),(42,87,88)] [] [(10,11),(16,62),(55,76)]) (.D 68 23 (.D 87 10 (.S1 55 69 (.E))))))))))) (.D
  55 10 (.D 36 35 (.S1 36 81 (.S1 55 0 (.D 42 88 (.K [] [(16,61,62)] []
  [(11,13),(23,68),(29,43),(32,59),(42,87),(78,83)]))))))))) (.D 59 32 (.D 72 51 (.S1 59 0 (.S1 72 0 (.S1
  87 88 (.F 7 28 52 (.S1 33 79 (.C [(83,62,16,11,81)] [(29,75),(55,76),(68,69),(36,50)])) (.S1 36 0 (.D 83
  69 (.D 16 11 (.E))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_3 : verify R3 cert_g3_3 0x18addb0689c1d9b34812c80 14 = true := by decide +kernel

private def cert_g3_4 : Cert :=
  .F 55 10 54 (.F 75 11 29 (.B 79 (.D 36 35 (.S1 36 0 (.K [] [(42,43,88)] []
  [(6,40),(7,71),(13,47),(16,62),(19,83),(32,59),(39,66),(51,72)]))) (.B 83 (.M
  [(7,52),(15,16),(32,59),(33,47),(35,36),(39,40),(42,43),(51,65),(58,72),(66,71)]) (.F 62 16 35 (.D 88 42
  (.D 88 43 (.S1 88 0 (.F 36 15 81 (.F 84 7 39 (.K [] [(6,51,52),(13,58,59),(26,71,72),(32,33,78)] []
  [(19,40),(65,66)]) (.K [] [(13,58,59),(32,33,78)] [] [(19,65),(26,47),(51,72)])) (.S1 58 59 (.F 26 40 71
  (.F 19 33 65 (.D 6 52 (.M [(6,7),(32,66),(39,84),(51,78)])) (.D 52 7 (.E))) (.S1 32 0 (.D 52 51
  (.E))))))))) (.S1 42 47 (.S2 26 71 72 (.D 58 13 (.S1 19 65 (.S1 58 59 (.D 6 52 (.M
  [(6,7),(32,66),(39,84),(51,78)])))))))))) (.D 36 35 (.S1 36 0 (.D 59 58 (.S1 59 0 (.S1 62 83 (.K []
  [(26,71,72),(33,78,79)] [(84,7,52,66,39)] [(19,40),(42,47),(51,65)]))))))) (.S1 29 43 (.D 36 35 (.S1 36 0
  (.S1 42 47 (.S1 62 83 (.K [] [(26,71,72)] [(78,32,66,13,51)] [(6,7),(19,65),(39,84),(58,79)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_4 : verify R3 cert_g3_4 0x11ac9864cd88d9b2409acc0 14 = true := by decide +kernel

private def cert_g3_5 : Cert :=
  .B 15 (.S1 58 0 (.C [(19,18,32,66,65),(22,43,81,54,75)]
  [(25,78),(26,47),(28,62),(35,69),(39,84),(50,55),(87,88)])) (.F 10 55 87 (.B 81 (.D 62 16 (.D 62 61 (.S1
  62 0 (.F 22 68 75 (.S1 29 50 (.D 84 39 (.D 69 42 (.D 88 18 (.S1 69 0 (.S1 84 0 (.S1 88 0 (.M
  [(13,58),(19,65),(25,78),(26,72),(32,66)])))))))) (.S1 13 58 (.D 65 19 (.D 72 26 (.S1 32 78 (.S1 25 39
  (.S1 42 88 (.E))))))))))) (.B 88 (.D 36 22 (.D 75 29 (.S1 36 0 (.S1 75 0 (.C [(79,26,25,39,84)]
  [(13,47),(16,62),(19,65),(28,66),(32,78),(58,72),(68,69)]))))) (.B 16 (.S1 35 36 (.M
  [(13,47),(19,65),(22,68),(25,26),(28,42),(29,75),(32,66),(39,84),(58,72),(78,79)])) (.F 54 68 75 (.C
  [(69,35,62,28,42),(29,43,22,36,50),(84,39,25,26,79),(58,13,18,19,72)] [(32,78),(47,61),(65,66)]) (.S1 13
  58 (.S1 32 78 (.D 43 42 (.S1 43 0 (.M [(19,65),(25,39),(26,72),(28,62),(35,36),(50,84)]))))))))) (.F 29
  43 75 (.K [] [(16,61,62),(35,36,81)] []
  [(13,18),(19,65),(22,79),(25,26),(32,78),(39,84),(58,72),(47,68)]) (.S1 32 78 (.D 36 35 (.S1 36 0 (.D 68
  47 (.S1 13 58 (.S1 62 0 (.S1 68 0 (.M [(19,72),(65,79),(25,26),(39,84)]))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_5 : verify R3 cert_g3_5 0x192c93664c48c99364da400 14 = true := by decide +kernel

private def cert_g3_6 : Cert :=
  .S2 32 33 78 (.F 72 19 26 (.F 25 39 52 (.F 7 28 84 (.F 65 44 79 (.K [] [(16,61,62),(35,36,81)]
  [(87,10,55,69,42)] [(22,43),(29,50),(54,68),(75,76)]) (.S1 87 0 (.K [] [(16,61,62)] []
  [(29,50),(35,36),(54,55),(68,69),(75,76)]))) (.D 87 10 (.D 65 44 (.S1 65 0 (.D 76 75 (.D 61 16 (.D 43 22
  (.D 36 35 (.S1 36 0 (.S1 43 0 (.S1 54 68 (.E)))))))))))) (.S1 65 0 (.K [] [(16,61,62),(35,36,81)] []
  [(10,55),(22,43),(28,29),(42,87),(75,76),(68,69)]))) (.K [] [(16,61,62),(35,36,81),(42,43,44)] []
  [(7,52),(10,87),(55,69),(22,68),(29,50),(39,84),(54,75)]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_6 : verify R3 cert_g3_6 0x92d93260d41c9b36490480 14 = true := by decide +kernel

private def cert_g3_7 : Cert :=
  .D 87 66 (.S1 87 0 (.F 22 43 75 (.F 11 25 32 (.F 58 44 59 (.F 65 19 51 (.F 18 39 52 (.F 7 28 84 (.S1 50
  55 (.C [(78,33,35,62,76)] [(26,47),(40,54),(69,83)])) (.D 69 35 (.D 54 40 (.E)))) (.M
  [(26,28),(33,35),(55,69),(62,76),(78,83)])) (.D 47 26 (.S1 39 84 (.S1 7 28 (.D 62 35 (.E)))))) (.D 51 50
  (.S1 51 52 (.S1 18 19 (.C [(47,26,40,35,33)] [(7,28),(55,69),(62,76),(83,84)]))))) (.D 58 44 (.S1 47 0
  (.S1 58 0 (.C [(76,19,40,35,62)] [(7,28),(50,84),(51,65),(54,55),(69,83)]))))) (.S1 58 59 (.S2 32 33 78
  (.F 47 26 52 (.S1 25 39 (.C [(7,28,55,50,84)] [(19,40),(35,62),(51,65),(69,83)])) (.S1 19 65 (.D 62 35
  (.E))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_7 : verify R3 cert_g3_7 0x9858264cdc998b164c0880 14 = true := by decide +kernel

private def cert_g3_8 : Cert :=
  .F 29 28 75 (.F 7 52 84 (.F 22 36 68 (.K [] [(32,33,78)] [(51,65,44,58,72),(10,55,76,42,87)]
  [(19,83),(25,59),(26,47),(39,66),(35,40)]) (.K [] [(32,33,78)] [(51,65,44,58,72)]
  [(10,55),(19,76),(25,59),(26,83),(42,87),(39,40)])) (.D 68 22 (.D 36 35 (.S1 36 0 (.S1 68 0 (.K []
  [(32,33,78)] [] [(10,55),(44,65),(19,40),(26,72),(42,76),(58,59)])))))) (.D 87 10 (.D 36 35 (.S1 36 0 (.D
  68 47 (.S1 68 0 (.S1 87 0 (.M [(19,40),(25,39),(32,59),(44,65),(58,72),(51,52),(78,83)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_8 : verify R3 cert_g3_8 0x9859160c98959b36480480 14 = true := by decide +kernel

private def cert_g3_9 : Cert :=
  .D 87 10 (.S1 87 0 (.F 43 22 44 (.F 36 35 50 (.F 58 59 72 (.C [(84,39,18,19,83)]
  [(11,32),(25,52),(40,54),(47,61),(51,65),(75,76),(68,69)]) (.D 40 39 (.S1 40 0 (.S1 65 0 (.D 76 75 (.S1
  11 68 (.S1 18 52 (.S1 47 0 (.S1 69 83 (.E)))))))))) (.D 65 19 (.D 72 58 (.S1 65 0 (.S1 72 0 (.D 76 75
  (.S1 76 0 (.S1 83 0 (.M [(11,68),(25,39),(18,32),(47,61),(54,59)]))))))))) (.D 76 19 (.D 72 51 (.S1 72 0
  (.S1 76 0 (.M [(11,25),(18,32),(35,40),(47,52),(50,84),(54,59),(69,83)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_9 : verify R3 cert_g3_9 0x9819322c5c9999024c0c00 14 = true := by decide +kernel

private def cert_g3_10 : Cert :=
  .D 51 50 (.S1 51 52 (.S1 7 84 (.F 26 25 47 (.S1 39 44 (.S1 58 59 (.D 32 11 (.S1 32 0 (.C
  [(87,10,55,69,42)] [(22,36),(29,43),(35,62),(54,68),(61,75)]))))) (.D 87 10 (.S1 32 0 (.D 62 35 (.D 36 22
  (.S1 36 0 (.D 58 44 (.D 43 29 (.S1 43 0 (.D 75 54 (.E)))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_10 : verify R3 cert_g3_10 0x9008306cdc9c9926400c80 14 = true := by decide +kernel

private def cert_g3_11 : Cert :=
  .S1 29 50 (.D 65 51 (.S1 65 0 (.C [(83,26,25,39,84)]
  [(7,52),(10,55),(11,68),(18,32),(22,36),(33,35),(54,59),(58,72),(61,62)])))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_11 : verify R3 cert_g3_11 0x1801126cdc009b26440c80 14 = true := by decide +kernel

private def cert_g3_tail : Cert :=
  .S1 7 84 (.D 87 10 (.S1 87 0 (.C
  [(83,26,40,35,62),(18,32,11,25,39),(29,43,22,36,50),(33,47,61,59,54),(44,58,72,51,65)]
  [(55,76),(68,69)])))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_tail : verify R3 cert_g3_tail 0x9811326ccc999b26440c80 15 = true := by decide +kernel

private lemma P_g3 : P R3 0x1beddb6ecdc9d9bb6ddbec0 15 := by
  have hinv_0 : ∀ x : Fin 91, (0x1beddb6ecdc9d9bb6ddbec0 : ℕ).testBit (invG 3 x).val = (0x1beddb6ecdc9d9bb6ddbec0 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R3 (clrv R3 0x1beddb6ecdc9d9bb6ddbec0 12) 14 := by
    have heq : clrv R3 0x1beddb6ecdc9d9bb6ddbec0 12 = 0x1bacd94e8d89d19b2dd8240 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_0
  have hrem_0 : rem2 0x1beddb6ecdc9d9bb6ddbec0 12 (invG 3 ⟨12, by omega⟩).val = 0x1baddb6ecdc9d9bb6ddaec0 := by decide +kernel
  have hinv_1 : ∀ x : Fin 91, (0x1baddb6ecdc9d9bb6ddaec0 : ℕ).testBit (invG 3 x).val = (0x1baddb6ecdc9d9bb6ddaec0 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R3 (clrv R3 0x1baddb6ecdc9d9bb6ddaec0 31) 14 := by
    have heq : clrv R3 0x1baddb6ecdc9d9bb6ddaec0 31 = 0xaacd94e8cc9d8812ddaac0 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_1
  have hrem_1 : rem2 0x1baddb6ecdc9d9bb6ddaec0 31 (invG 3 ⟨31, by omega⟩).val = 0x1baddb66cdc9d9b36ddaec0 := by decide +kernel
  have hinv_2 : ∀ x : Fin 91, (0x1baddb66cdc9d9b36ddaec0 : ℕ).testBit (invG 3 x).val = (0x1baddb66cdc9d9b36ddaec0 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R3 (clrv R3 0x1baddb66cdc9d9b36ddaec0 9) 14 := by
    have heq : clrv R3 0x1baddb66cdc9d9b36ddaec0 9 = 0x1ba5db22c1c158b365da040 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_2
  have hrem_2 : rem2 0x1baddb66cdc9d9b36ddaec0 9 (invG 3 ⟨9, by omega⟩).val = 0x19addb66cdc9d9b36ddacc0 := by decide +kernel
  have hinv_3 : ∀ x : Fin 91, (0x19addb66cdc9d9b36ddacc0 : ℕ).testBit (invG 3 x).val = (0x19addb66cdc9d9b36ddacc0 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R3 (clrv R3 0x19addb66cdc9d9b36ddacc0 20) 14 := by
    have heq : clrv R3 0x19addb66cdc9d9b36ddacc0 20 = 0x18addb0689c1d9b34812c80 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_3
  have hrem_3 : rem2 0x19addb66cdc9d9b36ddacc0 20 (invG 3 ⟨20, by omega⟩).val = 0x19ad9b66cdc9d9b36cdacc0 := by decide +kernel
  have hinv_4 : ∀ x : Fin 91, (0x19ad9b66cdc9d9b36cdacc0 : ℕ).testBit (invG 3 x).val = (0x19ad9b66cdc9d9b36cdacc0 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R3 (clrv R3 0x19ad9b66cdc9d9b36cdacc0 23) 14 := by
    have heq : clrv R3 0x19ad9b66cdc9d9b36cdacc0 23 = 0x11ac9864cd88d9b2409acc0 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_4
  have hrem_4 : rem2 0x19ad9b66cdc9d9b36cdacc0 23 (invG 3 ⟨23, by omega⟩).val = 0x19ad9366cdc9d9b364dacc0 := by decide +kernel
  have hinv_5 : ∀ x : Fin 91, (0x19ad9366cdc9d9b364dacc0 : ℕ).testBit (invG 3 x).val = (0x19ad9366cdc9d9b364dacc0 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R3 (clrv R3 0x19ad9366cdc9d9b364dacc0 6) 14 := by
    have heq : clrv R3 0x19ad9366cdc9d9b364dacc0 6 = 0x192c93664c48c99364da400 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_5
  have hrem_5 : rem2 0x19ad9366cdc9d9b364dacc0 6 (invG 3 ⟨6, by omega⟩).val = 0x9ad9366cdc9d9b364dac80 := by decide +kernel
  have hinv_6 : ∀ x : Fin 91, (0x9ad9366cdc9d9b364dac80 : ℕ).testBit (invG 3 x).val = (0x9ad9366cdc9d9b364dac80 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R3 (clrv R3 0x9ad9366cdc9d9b364dac80 13) 14 := by
    have heq : clrv R3 0x9ad9366cdc9d9b364dac80 13 = 0x92d93260d41c9b36490480 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_6
  have hrem_6 : rem2 0x9ad9366cdc9d9b364dac80 13 (invG 3 ⟨13, by omega⟩).val = 0x98d9366cdc9d9b364d8c80 := by decide +kernel
  have hinv_7 : ∀ x : Fin 91, (0x98d9366cdc9d9b364d8c80 : ℕ).testBit (invG 3 x).val = (0x98d9366cdc9d9b364d8c80 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R3 (clrv R3 0x98d9366cdc9d9b364d8c80 15) 14 := by
    have heq : clrv R3 0x98d9366cdc9d9b364d8c80 15 = 0x9858264cdc998b164c0880 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_7
  have hrem_7 : rem2 0x98d9366cdc9d9b364d8c80 15 (invG 3 ⟨15, by omega⟩).val = 0x9859366cdc9d9b364d0c80 := by decide +kernel
  have hinv_8 : ∀ x : Fin 91, (0x9859366cdc9d9b364d0c80 : ℕ).testBit (invG 3 x).val = (0x9859366cdc9d9b364d0c80 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R3 (clrv R3 0x9859366cdc9d9b364d0c80 16) 14 := by
    have heq : clrv R3 0x9859366cdc9d9b364d0c80 16 = 0x9859160c98959b36480480 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_8
  have hrem_8 : rem2 0x9859366cdc9d9b364d0c80 16 (invG 3 ⟨16, by omega⟩).val = 0x9819366cdc9d9b364c0c80 := by decide +kernel
  have hinv_9 : ∀ x : Fin 91, (0x9819366cdc9d9b364c0c80 : ℕ).testBit (invG 3 x).val = (0x9819366cdc9d9b364c0c80 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R3 (clrv R3 0x9819366cdc9d9b364c0c80 28) 14 := by
    have heq : clrv R3 0x9819366cdc9d9b364c0c80 28 = 0x9819322c5c9999024c0c00 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_9
  have hrem_9 : rem2 0x9819366cdc9d9b364c0c80 28 (invG 3 ⟨28, by omega⟩).val = 0x9819326cdc9d9b264c0c80 := by decide +kernel
  have hinv_10 : ∀ x : Fin 91, (0x9819326cdc9d9b264c0c80 : ℕ).testBit (invG 3 x).val = (0x9819326cdc9d9b264c0c80 : ℕ).testBit x.val := by decide +kernel
  have hin_10 : P R3 (clrv R3 0x9819326cdc9d9b264c0c80 19) 14 := by
    have heq : clrv R3 0x9819326cdc9d9b264c0c80 19 = 0x9008306cdc9c9926400c80 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_10
  have hrem_10 : rem2 0x9819326cdc9d9b264c0c80 19 (invG 3 ⟨19, by omega⟩).val = 0x9811326cdc9d9b26440c80 := by decide +kernel
  have hinv_11 : ∀ x : Fin 91, (0x9811326cdc9d9b26440c80 : ℕ).testBit (invG 3 x).val = (0x9811326cdc9d9b26440c80 : ℕ).testBit x.val := by decide +kernel
  have hin_11 : P R3 (clrv R3 0x9811326cdc9d9b26440c80 42) 14 := by
    have heq : clrv R3 0x9811326cdc9d9b26440c80 42 = 0x1801126cdc009b26440c80 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_11
  have hrem_11 : rem2 0x9811326cdc9d9b26440c80 42 (invG 3 ⟨42, by omega⟩).val = 0x9811326ccc999b26440c80 := by decide +kernel
  have htail : P R3 0x9811326ccc999b26440c80 15 := verify_sound R3_symm R3_irrefl _ _ _ ok_g3_tail
  have hp_11 : P R3 0x9811326cdc9d9b26440c80 15 := P_sym_step (by omega) R3_inv3 _ 42 14 (by omega) hinv_11 hin_11 (by rw [hrem_11]; exact htail)
  have hp_10 : P R3 0x9819326cdc9d9b264c0c80 15 := P_sym_step (by omega) R3_inv3 _ 19 14 (by omega) hinv_10 hin_10 (by rw [hrem_10]; exact hp_11)
  have hp_9 : P R3 0x9819366cdc9d9b364c0c80 15 := P_sym_step (by omega) R3_inv3 _ 28 14 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact hp_10)
  have hp_8 : P R3 0x9859366cdc9d9b364d0c80 15 := P_sym_step (by omega) R3_inv3 _ 16 14 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R3 0x98d9366cdc9d9b364d8c80 15 := P_sym_step (by omega) R3_inv3 _ 15 14 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R3 0x9ad9366cdc9d9b364dac80 15 := P_sym_step (by omega) R3_inv3 _ 13 14 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R3 0x19ad9366cdc9d9b364dacc0 15 := P_sym_step (by omega) R3_inv3 _ 6 14 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R3 0x19ad9b66cdc9d9b36cdacc0 15 := P_sym_step (by omega) R3_inv3 _ 23 14 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R3 0x19addb66cdc9d9b36ddacc0 15 := P_sym_step (by omega) R3_inv3 _ 20 14 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R3 0x1baddb66cdc9d9b36ddaec0 15 := P_sym_step (by omega) R3_inv3 _ 9 14 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R3 0x1baddb6ecdc9d9bb6ddaec0 15 := P_sym_step (by omega) R3_inv3 _ 31 14 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R3 0x1beddb6ecdc9d9bb6ddbec0 15 := P_sym_step (by omega) R3_inv3 _ 12 14 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Certificates for minimum cyclic gap `g = 4` (`cap = 14`, 11 spine steps). -/

private def cert_g4_0 : Cert :=
  .B 33 (.K [(82,83,84,85)] [(16,17,62),(20,22,23),(39,40,41),(72,73,75)] []
  [(26,29),(51,52),(58,59),(65,66)]) (.B 73 (.D 84 82 (.K []
  [(17,19,22),(29,30,32),(40,41,43),(60,62,65),(83,84,85)] [] [(23,26),(51,54),(58,79),(66,69)])) (.B 20
  (.K [] [(26,28,29),(30,32,35),(39,40,85),(59,60,62),(69,71,72),(75,76,78)] [] [(16,43),(36,82),(51,52)])
  (.B 85 (.D 78 76 (.K [] [(16,17,19),(29,30,75),(59,60,62)] []
  [(22,23),(26,72),(35,36),(41,43),(52,54),(65,66),(78,79)])) (.F 47 26 52 (.B 62 (.D 71 69 (.D 23 22 (.S1
  23 0 (.K [] [(29,30,32),(79,82,84)] [] [(19,40),(36,39),(51,54),(58,72),(66,71),(75,78)])))) (.B 30 (.S2
  17 19 22 (.S1 23 69 (.D 43 40 (.D 43 41 (.S1 43 0 (.S1 54 59 (.S1 78 79 (.M
  [(36,39),(58,60),(65,66),(71,72),(82,84)])))))))) (.B 19 (.D 71 66 (.D 71 69 (.S1 23 28 (.S1 71 0 (.K []
  [(36,39,41),(58,59,60),(79,82,84)] [] [(29,43),(32,35),(51,54),(75,78)]))))) (.B 79 (.D 71 69 (.S1 23 28
  (.S1 83 0 (.M [(16,17),(29,32),(35,36),(39,40),(51,54),(59,60),(66,71),(72,75)])))) (.K []
  [(36,39,41),(58,59,60),(66,69,71),(75,76,78),(82,83,84)] [(23,22,43,29,28)]
  [(16,17),(32,35),(40,54),(51,65)]))))) (.S1 58 59 (.K [] [(16,17,19),(30,32,35),(36,39,41),(75,76,78)] []
  [(22,43),(62,65),(82,84)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_0 : verify R4 cert_g4_0 0x3cdba65c588b9b74db0000 14 = true := by decide +kernel

private def cert_g4_1 : Cert :=
  .B 20 (.D 87 82 (.S1 87 0 (.F 44 39 43 (.F 52 51 55 (.F 63 29 62 (.D 76 75 (.S1 48 69 (.S1 24 26 (.D 72
  8 (.S1 72 0 (.S1 76 0 (.K [] [(11,13,16)] [] [(37,40),(56,59),(80,83)]))))))) (.E)) (.D 40 26 (.S1 40 0
  (.M [(8,11),(16,62),(29,63),(59,80)])))) (.D 63 62 (.S1 63 0 (.K [] [(8,11,13)] []
  [(24,26),(51,52),(55,56),(59,80),(69,72),(75,76)])))))) (.B 16 (.D 59 56 (.D 59 58 (.S1 59 0 (.K []
  [(22,23,24),(39,40,41),(63,65,66),(82,83,84)] [] [(8,29),(26,72),(48,51),(52,55),(75,76)])))) (.B 75 (.K
  [] [(13,58,59),(17,62,63),(23,24,26),(82,83,84)] [] [(8,65),(39,40),(43,44),(51,52),(55,56),(66,69)]) (.B
  58 (.D 11 8 (.S1 11 0 (.K [] [(39,40,41),(80,82,83)] []
  [(15,17),(22,23),(26,29),(43,48),(51,52),(62,65),(66,69),(73,76),(84,87)]))) (.B 83 (.D 11 8 (.S1 11 0
  (.D 40 41 (.S1 59 73 (.K [] [(22,23,24),(63,65,66)] []
  [(15,72),(17,44),(29,43),(39,40),(48,51),(52,55)]))))) (.B 51 (.D 11 8 (.S1 11 0 (.S1 15 29 (.K []
  [(39,40,41),(82,84,87)] [] [(22,23),(43,44),(55,69),(59,62),(63,66),(73,76)])))) (.B 23 (.K []
  [(8,11,13),(17,62,63),(39,40,41)] [] [(15,29),(43,48),(52,55),(56,59),(65,66),(72,73),(82,84)]) (.K []
  [(8,11,13),(17,62,63),(24,26,29),(37,39,40),(41,43,44),(82,84,87)] []
  [(15,72),(22,56),(48,69),(52,55),(59,80),(73,76),(65,66)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_1 : verify R4 cert_g4_1 0x9d1b26cd991ba025d3a900 14 = true := by decide +kernel

private def cert_g4_2 : Cert :=
  .B 29 (.D 11 13 (.D 36 37 (.D 87 60 (.S1 59 80 (.S1 87 0 (.K [] [(69,71,72),(76,78,79)] []
  [(11,12),(35,36),(39,40),(48,51),(52,55)])))))) (.F 63 36 60 (.F 87 30 82 (.F 28 26 55 (.F 24 51 69 (.S1
  52 79 (.F 48 43 75 (.F 67 40 72 (.B 11 (.S1 59 80 (.S1 35 37 (.S1 39 44 (.S1 71 76 (.S1 78 83 (.E))))))
  (.B 37 (.S1 44 78 (.S1 8 13 (.S1 12 76 (.S1 56 59 (.E))))) (.F 16 13 80 (.C
  [(8,35,56,83,78),(12,39,44,71,76)] [(32,59)]) (.S1 32 0 (.S1 39 44 (.S1 56 0 (.S1 71 76 (.E)))))))) (.D
  76 12 (.S1 44 0 (.S1 76 0 (.C [(80,16,11,32,59)] [(56,83)]))))) (.D 39 12 (.S1 39 0 (.S1 67 0 (.S1 71 0
  (.C [(83,13,8,35,56)] [(32,59)]))))))) (.S1 8 11 (.S1 32 59 (.M [(39,40),(43,44),(75,76),(79,80)]))))
  (.S1 67 0 (.K [] [(8,11,13),(32,35,37),(75,78,80)] [] [(16,43),(39,44),(48,51)]))) (.S1 39 40 (.D 78 8
  (.S1 43 0 (.S1 52 0 (.S2 67 69 72 (.S1 24 26 (.S1 71 0 (.S1 78 0 (.M [(11,13),(56,59)])))))))))) (.S1 28
  30 (.F 24 51 69 (.S1 52 79 (.F 32 11 78 (.S1 56 83 (.C [(8,13,40,67,72),(16,43,48,75,80)]
  [(12,76),(44,71)])) (.E))) (.S1 8 11 (.S1 32 0 (.S1 40 43 (.E)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_2 : verify R4 cert_g4_2 0x8dd9a8999919b975013900 14 = true := by decide +kernel

private def cert_g4_3 : Cert :=
  .D 54 55 (.F 54 52 56 (.K []
  [(17,19,22),(23,24,26),(28,29,30),(32,35,37),(36,39,41),(60,63,65),(67,69,72),(71,73,76),(78,79,80),(82,84,87)]
  [] [(43,44)]) (.B 44 (.D 76 19 (.D 28 26 (.S1 24 69 (.S1 28 0 (.S1 32 37 (.S1 36 63 (.S1 48 0 (.S1 60 87
  (.S1 67 72 (.E)))))))))) (.F 43 41 48 (.K [] [(23,24,26),(36,37,39),(60,63,65),(67,69,72),(82,84,87)] []
  [(17,19),(28,30),(32,78),(71,76)]) (.D 84 63 (.S1 17 19 (.D 24 23 (.S1 24 26 (.S1 28 30 (.S1 60 65 (.S1
  67 72 (.D 80 78 (.S1 32 37 (.S1 71 76 (.E))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_3 : verify R4 cert_g4_3 0x95d3aa91d11ab975ca0000 14 = true := by decide +kernel

private def cert_g4_4 : Cert :=
  .B 16 (.S1 48 51 (.K [] [(36,39,41),(55,56,58),(63,65,66)] [] [(8,35),(22,67),(32,59),(44,78),(84,87)]))
  (.F 15 17 36 (.B 66 (.S1 84 0 (.K [] [(41,43,44),(51,54,56),(73,76,78)] []
  [(8,11),(19,22),(30,35),(37,58)])) (.B 56 (.S1 52 73 (.D 80 78 (.S1 8 65 (.S1 19 76 (.S1 63 84 (.S1 67 69
  (.D 48 43 (.S1 48 0 (.S1 80 0 (.K [] [(39,41,44)] [] [(30,87),(32,37)])))))))))) (.F 11 8 32 (.K []
  [(39,41,44),(51,52,54),(73,76,78)] [(67,22,43,48,69)] [(19,65),(30,87),(35,37),(59,80),(63,84),(55,58)])
  (.S1 19 76 (.S1 67 69 (.S1 80 0 (.K [] [(39,41,44)] [] [(43,48),(51,52),(55,58),(63,84),(73,87)])))))))
  (.S1 43 48 (.D 58 56 (.S1 58 59 (.D 67 66 (.D 69 67 (.D 65 8 (.S1 11 32 (.S1 30 76 (.D 54 52
  (.E)))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_4 : verify R4 cert_g4_4 0x91522e8dd91ab9404b8900 14 = true := by decide +kernel

private def cert_g4_5 : Cert :=
  .F 48 47 51 (.B 73 (.K [] [(29,30,32),(63,65,66)] [] [(11,12),(37,40),(41,44),(54,55),(80,83)]) (.K []
  [(28,29,30),(32,35,37),(39,40,41),(52,54,55),(63,65,66),(78,80,83)] []
  [(11,16),(12,76),(15,72),(44,71),(58,59),(84,87)])) (.K [] [(39,40,41),(71,73,76)] []
  [(11,12),(15,16),(28,29),(32,35),(55,58),(59,80),(63,66),(83,84)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_5 : verify R4 cert_g4_5 0x9953868cd993a970019800 14 = true := by decide +kernel

private def cert_g4_6 : Cert :=
  .K [] [(12,15,17),(28,29,30),(41,43,44),(52,54,55),(60,63,65),(76,78,79)] []
  [(8,11),(19,24),(47,48),(56,59),(66,80),(67,72),(84,87)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_6 : verify R4 cert_g4_6 0x91d10e99d19a00710a9900 14 = true := by decide +kernel

private def cert_g4_7 : Cert :=
  .F 11 12 16 (.F 48 47 51 (.K [] [(36,39,41),(52,54,55),(76,78,79)] []
  [(17,19),(23,44),(35,40),(59,60),(65,66),(71,72),(80,83),(84,87)]) (.K [] [(36,39,41)] []
  [(19,40),(23,87),(35,80),(55,76),(66,71),(79,84),(59,60)])) (.S1 59 60 (.M
  [(23,44),(35,36),(40,41),(47,48),(51,72),(52,55),(66,71),(78,79),(83,84)]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_7 : verify R4 cert_g4_7 0x99d18618d99398008b1800 14 = true := by decide +kernel

private def cert_g4_8 : Cert :=
  .S1 28 55 (.S1 48 51 (.D 24 19 (.S1 24 0 (.F 52 54 79 (.D 76 12 (.S1 76 0 (.C
  [(40,35,8,72,67),(32,11,16,80,59)] [(15,36),(56,83),(60,63),(84,87)]))) (.D 12 11 (.S1 12 0 (.S1 32 35
  (.S1 36 63 (.E)))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_8 : verify R4 cert_g4_8 0x99910899d9011911099900 14 = true := by decide +kernel

private def cert_g4_9 : Cert :=
  .D 24 23 (.S1 24 0 (.S1 28 55 (.D 48 47 (.S1 48 0 (.S1 52 79 (.K [] [(36,39,41),(60,63,65)]
  [(78,8,35,56,83)] [(12,76),(32,59),(40,67),(71,72),(84,87)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_9 : verify R4 cert_g4_9 0x98d18a9991839911801100 14 = true := by decide +kernel

private def cert_g4_10 : Cert :=
  .D 24 23 (.S1 24 0 (.D 48 47 (.S1 48 0 (.S1 52 55 (.S1 28 30 (.K [] [(12,15,17),(60,63,65)] []
  [(8,72),(11,32),(59,80),(56,83),(71,76),(84,87)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_10 : verify R4 cert_g4_10 0x9911829991801151829900 14 = true := by decide +kernel

private def cert_g4_tail : Cert :=
  .K [] [(12,15,17),(30,32,35),(36,39,41),(54,56,59),(60,63,65),(78,80,83)] []
  [(8,11),(19,24),(23,28),(43,48),(47,52),(67,72),(71,76),(84,87)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_tail : verify R4 cert_g4_tail 0x99518a99518a99518a9900 15 = true := by decide +kernel

private lemma P_g4 : P R4 0xbddbaeddd99bbb75dbbd00 15 := by
  have hinv_0 : ∀ x : Fin 91, (0xbddbaeddd99bbb75dbbd00 : ℕ).testBit (invG 4 x).val = (0xbddbaeddd99bbb75dbbd00 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R4 (clrv R4 0xbddbaeddd99bbb75dbbd00 10) 14 := by
    have heq : clrv R4 0xbddbaeddd99bbb75dbbd00 10 = 0x3cdba65c588b9b74db0000 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_0
  have hrem_0 : rem2 0xbddbaeddd99bbb75dbbd00 10 (invG 4 ⟨10, by omega⟩).val = 0x9ddbaeddd99bbb75dbb900 := by decide +kernel
  have hinv_1 : ∀ x : Fin 91, (0x9ddbaeddd99bbb75dbb900 : ℕ).testBit (invG 4 x).val = (0x9ddbaeddd99bbb75dbb900 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R4 (clrv R4 0x9ddbaeddd99bbb75dbb900 33) 14 := by
    have heq : clrv R4 0x9ddbaeddd99bbb75dbb900 33 = 0x9d1b26cd991ba025d3a900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_1
  have hrem_1 : rem2 0x9ddbaeddd99bbb75dbb900 33 (invG 4 ⟨33, by omega⟩).val = 0x9ddbae9dd99bb975dbb900 := by decide +kernel
  have hinv_2 : ∀ x : Fin 91, (0x9ddbae9dd99bb975dbb900 : ℕ).testBit (invG 4 x).val = (0x9ddbae9dd99bb975dbb900 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R4 (clrv R4 0x9ddbae9dd99bb975dbb900 20) 14 := by
    have heq : clrv R4 0x9ddbae9dd99bb975dbb900 20 = 0x8dd9a8999919b975013900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_2
  have hrem_2 : rem2 0x9ddbae9dd99bb975dbb900 20 (invG 4 ⟨20, by omega⟩).val = 0x9dd3ae9dd99bb975cbb900 := by decide +kernel
  have hinv_3 : ∀ x : Fin 91, (0x9dd3ae9dd99bb975cbb900 : ℕ).testBit (invG 4 x).val = (0x9dd3ae9dd99bb975cbb900 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R4 (clrv R4 0x9dd3ae9dd99bb975cbb900 13) 14 := by
    have heq : clrv R4 0x9dd3ae9dd99bb975cbb900 13 = 0x95d3aa91d11ab975ca0000 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_3
  have hrem_3 : rem2 0x9dd3ae9dd99bb975cbb900 13 (invG 4 ⟨13, by omega⟩).val = 0x99d3ae9dd99bb975cb9900 := by decide +kernel
  have hinv_4 : ∀ x : Fin 91, (0x99d3ae9dd99bb975cb9900 : ℕ).testBit (invG 4 x).val = (0x99d3ae9dd99bb975cb9900 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R4 (clrv R4 0x99d3ae9dd99bb975cb9900 26) 14 := by
    have heq : clrv R4 0x99d3ae9dd99bb975cb9900 26 = 0x91522e8dd91ab9404b8900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_4
  have hrem_4 : rem2 0x99d3ae9dd99bb975cb9900 26 (invG 4 ⟨26, by omega⟩).val = 0x99d38e9dd99bb971cb9900 := by decide +kernel
  have hinv_5 : ∀ x : Fin 91, (0x99d38e9dd99bb971cb9900 : ℕ).testBit (invG 4 x).val = (0x99d38e9dd99bb971cb9900 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R4 (clrv R4 0x99d38e9dd99bb971cb9900 22) 14 := by
    have heq : clrv R4 0x99d38e9dd99bb971cb9900 22 = 0x9953868cd993a970019800 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_5
  have hrem_5 : rem2 0x99d38e9dd99bb971cb9900 22 (invG 4 ⟨22, by omega⟩).val = 0x99d18e9dd99bb9718b9900 := by decide +kernel
  have hinv_6 : ∀ x : Fin 91, (0x99d18e9dd99bb9718b9900 : ℕ).testBit (invG 4 x).val = (0x99d18e9dd99bb9718b9900 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R4 (clrv R4 0x99d18e9dd99bb9718b9900 37) 14 := by
    have heq : clrv R4 0x99d18e9dd99bb9718b9900 37 = 0x91d10e99d19a00710a9900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_6
  have hrem_6 : rem2 0x99d18e9dd99bb9718b9900 37 (invG 4 ⟨37, by omega⟩).val = 0x99d18e99d99b99718b9900 := by decide +kernel
  have hinv_7 : ∀ x : Fin 91, (0x99d18e99d99b99718b9900 : ℕ).testBit (invG 4 x).val = (0x99d18e99d99b99718b9900 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R4 (clrv R4 0x99d18e99d99b99718b9900 29) 14 := by
    have heq : clrv R4 0x99d18e99d99b99718b9900 29 = 0x99d18618d99398008b1800 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_7
  have hrem_7 : rem2 0x99d18e99d99b99718b9900 29 (invG 4 ⟨29, by omega⟩).val = 0x99d18a99d99b99518b9900 := by decide +kernel
  have hinv_8 : ∀ x : Fin 91, (0x99d18a99d99b99518b9900 : ℕ).testBit (invG 4 x).val = (0x99d18a99d99b99518b9900 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R4 (clrv R4 0x99d18a99d99b99518b9900 44) 14 := by
    have heq : clrv R4 0x99d18a99d99b99518b9900 44 = 0x99910899d9011911099900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_8
  have hrem_8 : rem2 0x99d18a99d99b99518b9900 44 (invG 4 ⟨44, by omega⟩).val = 0x99d18a99d18b99518b9900 := by decide +kernel
  have hinv_9 : ∀ x : Fin 91, (0x99d18a99d18b99518b9900 : ℕ).testBit (invG 4 x).val = (0x99d18a99d18b99518b9900 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R4 (clrv R4 0x99d18a99d18b99518b9900 16) 14 := by
    have heq : clrv R4 0x99d18a99d18b99518b9900 16 = 0x98d18a9991839911801100 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_9
  have hrem_9 : rem2 0x99d18a99d18b99518b9900 16 (invG 4 ⟨16, by omega⟩).val = 0x99518a99d18b99518a9900 := by decide +kernel
  have hinv_10 : ∀ x : Fin 91, (0x99518a99d18b99518a9900 : ℕ).testBit (invG 4 x).val = (0x99518a99d18b99518a9900 : ℕ).testBit x.val := by decide +kernel
  have hin_10 : P R4 (clrv R4 0x99518a99d18b99518a9900 40) 14 := by
    have heq : clrv R4 0x99518a99d18b99518a9900 40 = 0x9911829991801151829900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_10
  have hrem_10 : rem2 0x99518a99d18b99518a9900 40 (invG 4 ⟨40, by omega⟩).val = 0x99518a99518a99518a9900 := by decide +kernel
  have htail : P R4 0x99518a99518a99518a9900 15 := verify_sound R4_symm R4_irrefl _ _ _ ok_g4_tail
  have hp_10 : P R4 0x99518a99d18b99518a9900 15 := P_sym_step (by omega) R4_inv4 _ 40 14 (by omega) hinv_10 hin_10 (by rw [hrem_10]; exact htail)
  have hp_9 : P R4 0x99d18a99d18b99518b9900 15 := P_sym_step (by omega) R4_inv4 _ 16 14 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact hp_10)
  have hp_8 : P R4 0x99d18a99d99b99518b9900 15 := P_sym_step (by omega) R4_inv4 _ 44 14 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R4 0x99d18e99d99b99718b9900 15 := P_sym_step (by omega) R4_inv4 _ 29 14 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R4 0x99d18e9dd99bb9718b9900 15 := P_sym_step (by omega) R4_inv4 _ 37 14 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R4 0x99d38e9dd99bb971cb9900 15 := P_sym_step (by omega) R4_inv4 _ 22 14 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R4 0x99d3ae9dd99bb975cb9900 15 := P_sym_step (by omega) R4_inv4 _ 26 14 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R4 0x9dd3ae9dd99bb975cbb900 15 := P_sym_step (by omega) R4_inv4 _ 13 14 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R4 0x9ddbae9dd99bb975dbb900 15 := P_sym_step (by omega) R4_inv4 _ 20 14 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R4 0x9ddbaeddd99bbb75dbb900 15 := P_sym_step (by omega) R4_inv4 _ 33 14 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R4 0xbddbaeddd99bbb75dbbd00 15 := P_sym_step (by omega) R4_inv4 _ 10 14 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

private lemma mem_mask1 : ∀ x : Fin 91,
    x ≠ 0 → x ≠ ⟨1, by omega⟩ → (R1 0).testBit x.val = false → (R1 1).testBit x.val = false →
    (0x13f9f3cf99f1f33e79f3f90 : ℕ).testBit x.val = true := by decide +kernel

private lemma mem_mask3 : ∀ x : Fin 91,
    x ≠ 0 → x ≠ ⟨3, by omega⟩ → (R3 0).testBit x.val = false → (R3 3).testBit x.val = false →
    (0x1beddb6ecdc9d9bb6ddbec0 : ℕ).testBit x.val = true := by decide +kernel

private lemma mem_mask4 : ∀ x : Fin 91,
    x ≠ 0 → x ≠ ⟨4, by omega⟩ → (R4 0).testBit x.val = false → (R4 4).testBit x.val = false →
    (0xbddbaeddd99bbb75dbbd00 : ℕ).testBit x.val = true := by decide +kernel

/-- Pigeonhole on `ℤ/91ℤ`: any 17-element subset has two distinct vertices at cyclic distance `≤ 5`. -/
private lemma exists_cdist_le_five (s : Finset (Fin 91)) (hs : 17 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ cdist a b ≤ 5 := by
  by_contra! hall
  let ball : Fin 91 → Finset (Fin 91) := fun a =>
    (Finset.range 6).image (fun t => ⟨(a.val + t) % 91, Nat.mod_lt _ (by omega)⟩)
  have hcard : ∀ a : Fin 91, (ball a).card = 6 := by
    intro a
    rw [card_image_of_injOn, card_range]
    intro t1 ht1 t2 ht2 heq
    rw [mem_coe, mem_range] at ht1 ht2
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have ha := a.isLt
    omega
  have hdisj : Set.PairwiseDisjoint (s : Set (Fin 91)) ball := by
    intro a ha b hb hab
    show Disjoint (ball a) (ball b)
    rw [Finset.disjoint_left]
    intro z hza hzb
    obtain ⟨t1, ht1, rfl⟩ := mem_image.mp hza
    obtain ⟨t2, ht2, hzv⟩ := mem_image.mp hzb
    rw [mem_range] at ht1 ht2
    have hv := congrArg Fin.val hzv
    dsimp only at hv
    have hgt := hall a ha b hb hab
    have hle : cdist a b ≤ 5 := by
      simp only [cdist, sub91]
      have ha' := a.isLt; have hb' := b.isLt
      omega
    omega
  have htot := card_biUnion hdisj
  have hle91 : (s.biUnion ball).card ≤ 91 := by
    simpa [Fintype.card_fin] using card_le_univ (s.biUnion ball)
  rw [htot] at hle91
  have hsum : ∑ a ∈ s, (ball a).card = s.card * 6 := by
    simp [hcard, sum_const, smul_eq_mul]
  omega

/-- Main independence bound: every independent set of `G` has size at most 16. -/
private lemma indep_le_16 (s : Finset (Fin 91)) (hind : G.IsIndepSet (s : Set (Fin 91))) :
    s.card ≤ 16 := by
  by_contra! hgt
  have h17 : 17 ≤ s.card := by omega
  obtain ⟨a0, ha0, b0, hb0, hab0, hcd0⟩ := exists_cdist_le_five s h17
  let D := (s ×ˢ s).filter (fun p => p.1 ≠ p.2)
  have hDne : D.Nonempty := ⟨(a0, b0), mem_filter.mpr ⟨mem_product.mpr ⟨ha0, hb0⟩, hab0⟩⟩
  let g := (D.image (fun p => cdist p.1 p.2)).min' (hDne.image _)
  have hg_mem : g ∈ D.image (fun p => cdist p.1 p.2) := min'_mem _ _
  obtain ⟨⟨a1, b1⟩, h1D, h1g⟩ := mem_image.mp hg_mem
  obtain ⟨h1prod, hab1⟩ := mem_filter.mp h1D
  obtain ⟨ha1, hb1⟩ := mem_product.mp h1prod
  have hg_le : g ≤ 5 :=
    (min'_le _ _ (mem_image.mpr ⟨(a0, b0), mem_filter.mpr ⟨mem_product.mpr ⟨ha0, hb0⟩, hab0⟩, rfl⟩)).trans hcd0
  have hg_min : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → g ≤ cdist x y := fun x hx y hy hxy =>
    min'_le _ _ (mem_image.mpr ⟨(x, y), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hxy⟩, rfl⟩)
  have hg_pos : 1 ≤ g := by
    rw [← h1g]; simp only [cdist, sub91]
    have hne : a1.val ≠ b1.val := fun h => hab1 (Fin.ext h)
    have ha' := a1.isLt; have hb' := b1.isLt
    omega
  -- Pick oriented pair (a, b) in s with sub91 b.val a.val = g
  have horient : ∃ a ∈ s, ∃ b ∈ s, sub91 b.val a.val = g := by
    have hmin : min (sub91 a1.val b1.val) (sub91 b1.val a1.val) = g := h1g
    rcases min_choice (sub91 a1.val b1.val) (sub91 b1.val a1.val) with h | h
    · exact ⟨b1, hb1, a1, ha1, h.symm.trans hmin⟩
    · exact ⟨a1, ha1, b1, hb1, h.symm.trans hmin⟩
  obtain ⟨a, ha, b, hb, hba⟩ := horient
  let s' := s.image (shift a)
  have hs'_card : s'.card = s.card := card_image_of_injective s (shift_inj a)
  have h0_mem : (0 : Fin 91) ∈ s' := by
    rw [mem_image]; exact ⟨a, ha, Fin.ext (sub91_self a.val a.isLt)⟩
  let gFin : Fin 91 := ⟨g, by omega⟩
  have hg_mem' : gFin ∈ s' := by
    rw [mem_image]; exact ⟨b, hb, Fin.ext hba⟩
  have h0g_ne : (0 : Fin 91) ≠ gFin := fun h => by
    have := congrArg Fin.val h; dsimp [gFin] at this; omega
  have hs'_ind : IndepR R1 s' := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have huv : u ≠ v := fun h => hne (congrArg _ h)
    change t1 (shift a u) (shift a v) = false
    rw [shift_adj]
    exact Bool.eq_false_iff.mpr (hind hu hv huv)
  have hs'_gap : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → g ≤ cdist x y := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    rw [shift_cdist]
    exact hg_min u hu v hv (fun h => hne (congrArg _ h))
  have hg_not2 : g ≠ 2 := by
    intro hg2
    have h0g := hs'_ind 0 h0_mem gFin hg_mem' h0g_ne
    have : gFin = ⟨2, by omega⟩ := Fin.ext hg2
    rw [this] at h0g; change t1 0 ⟨2, by omega⟩ = false at h0g
    rw [adj_of_two] at h0g; cases h0g
  have hg_not5 : g ≠ 5 := by
    intro hg5
    have h0g := hs'_ind 0 h0_mem gFin hg_mem' h0g_ne
    have : gFin = ⟨5, by omega⟩ := Fin.ext hg5
    rw [this] at h0g; change t1 0 ⟨5, by omega⟩ = false at h0g
    rw [adj_of_five] at h0g; cases h0g
  let rem := (s'.erase 0).erase gFin
  have hrem_card : 15 ≤ rem.card := by
    have h1 := card_erase_add_one h0_mem
    have h2 := card_erase_add_one (mem_erase.mpr ⟨h0g_ne.symm, hg_mem'⟩)
    change 15 ≤ ((s'.erase 0).erase gFin).card
    omega
  have hrem_sub : rem ⊆ s' := (erase_subset _ _).trans (erase_subset _ _)
  have hrem_ne0 : ∀ x ∈ rem, x ≠ 0 := fun x hx => (mem_erase.mp (mem_of_mem_erase hx)).1
  have hrem_neg : ∀ x ∈ rem, x ≠ gFin := fun x hx => (mem_erase.mp hx).1
  have hg_cases : g = 1 ∨ g = 3 ∨ g = 4 := by omega
  rcases hg_cases with hg1 | hg3 | hg4
  · have hgFin : gFin = ⟨1, by omega⟩ := Fin.ext hg1
    have hmem : ∀ x ∈ rem, (0x13f9f3cf99f1f33e79f3f90 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask1 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hs'_ind 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hs'_ind gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g1 rem hmem (indepR_mono hrem_sub hs'_ind); omega
  · have hgFin : gFin = ⟨3, by omega⟩ := Fin.ext hg3
    have hind3 : IndepR R3 s' := by
      intro x hx y hy hne
      by_contra! htr
      rcases R3_imp x y (by simpa using htr) with h1 | ⟨_, hcd⟩
      · have := hs'_ind x hx y hy hne; change t1 x y = false at this; rw [h1] at this; cases this
      · have := hs'_gap x hx y hy hne; omega
    have hmem : ∀ x ∈ rem, (0x1beddb6ecdc9d9bb6ddbec0 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask3 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hind3 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hind3 gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g3 rem hmem (indepR_mono hrem_sub hind3); omega
  · have hgFin : gFin = ⟨4, by omega⟩ := Fin.ext hg4
    have hind4 : IndepR R4 s' := by
      intro x hx y hy hne
      by_contra! htr
      rcases R4_imp x y (by simpa using htr) with h1 | ⟨_, hcd⟩
      · have := hs'_ind x hx y hy hne; change t1 x y = false at this; rw [h1] at this; cases this
      · have := hs'_gap x hx y hy hne; omega
    have hmem : ∀ x ∈ rem, (0xbddbaeddd99bbb75dbbd00 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask4 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hind4 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hind4 gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g4 rem hmem (indepR_mono hrem_sub hind4); omega

private lemma H_attained {n : ℕ} (F : SimpleGraph (Fin n)) (hF : F.CliqueFree 3) :
    ∃ s, F.IsNIndepSet (Erdos151.H n) s := by
  let sizes : Set ℕ :=
    {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}
  have hne : sizes.Nonempty := ⟨0, fun G _ => ⟨∅, by simp [isNIndepSet_iff]⟩⟩
  have hfin : sizes.Finite := by
    refine (Set.finite_Iic n).subset ?_
    intro k hk
    obtain ⟨s, hs⟩ := hk F hF
    simpa [hs.card_eq] using card_le_univ s
  exact (hne.csSup_mem hfin) F hF

private theorem H_le_16_of_le_91 {n : ℕ} (hn : n ≤ 91) : Erdos151.H n ≤ 16 := by
  let e := Fin.castLEEmb hn
  let F := G.comap e
  have hF : F.CliqueFree 3 := triangle_free.comap (SimpleGraph.Embedding.comap e G).isContained
  obtain ⟨s, hI⟩ := H_attained F hF
  have hi : G.IsIndepSet ((s.map e : Finset (Fin 91)) : Set (Fin 91)) := by
    intro x hx y hy hne hab
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg e h)) hab
  simpa [hI.card_eq] using indep_le_16 (s.map e) hi

private theorem R317_ge_92 (n : ℕ) (hH : Erdos151.H n = 17) : 92 ≤ n := by
  by_contra hlt
  have hle := H_le_16_of_le_91 (n := n) (by omega)
  omega

end R317Witness


open Finset SimpleGraph
open scoped Classical

theorem OMA.solution :
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1.H1 := by
  intro n hH17 G h4 hdeg _ hcovered _ _ hkns hpeel
  have h92 : 92 ≤ n := R317Witness.R317_ge_92 n hH17
  have h101 : n ≤ 101 := by
    have hp := hpeel (by omega)
    rw [hH17] at hp
    by_contra! hge
    have hmax : max (16 * (16 + 1) + 2 - 2 * n) ((16 - 4) ^ 2 / 2) = 72 := by omega
    rw [hmax] at hp
    change 2 * (n - 1) * (n - 16) ≤ 16 * 15 * 72 at hp
    have hprod : 2 * 101 * 86 ≤ 2 * (n - 1) * (n - 16) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
    omega
  rw [hH17]
  by_contra hfail
  have halpha : Threshold17.AllHaveTriangle G := by
    intro U hU
    by_contra hfree
    push Not at hfree
    have htr := Threshold17.transversal_of_free U
      (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => hfree a ha b hb c hc hab hac hbc)
      (fun a _ b _ hab => hcovered a b hab)
    rw [hU] at htr
    exact hfail htr
  have hdeg16 : ∀ v, (univ.filter (G.Adj v)).card ≤ 16 := fun v => by
    have := hdeg v; omega
  have hkns17 : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 16 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card := fun m0 t0 hm3 hmn ht0 =>
    hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega))
  exact Threshold17.threshold_bound h92 h101 h4 hdeg16 halpha hkns17
