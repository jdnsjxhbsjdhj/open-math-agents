import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Pure-Triangle `H(n) = 19` Closure of `n ≤ 105` and `n ≥ 110`

Reduces the entire pure-triangle threshold `Erdos151.H n = 19`
(`...R1.H1.R1.H3.R1.H2.R1.H1`) to ONLY FOUR FINITE ORDERS `{106, 107, 108, 109}`:
- `H1`: pure-triangle `K_4`-free graphs at `Erdos151.H n = 19` on `106 ≤ n ≤ 108`
  (the three orders below the known non-Cayley lower bound `R(3, 19) ≥ 109`),
- `H2`: pure-triangle `K_4`-free graphs at `Erdos151.H n = 19` at the single order `n = 109`.

Both infinite tails at `Erdos151.H n = 19` are closed unconditionally:
1. `n ≤ 105`: ruled out by a pure-kernel proof of `R(3, 19) ≥ 106` via a 105-vertex 18-regular
   triangle-free circulant graph on `ℤ/105ℤ` with cyclic-gap (`g ∈ {2, 3, 4, 5}`) and reflection
   symmetry reduction.
2. `n ≥ 110`: ruled out simultaneously for ALL `n ≥ 110` by combining:
   - parity-sharpened inductive Ramsey bounds `R(3, 6) ≤ 19`, `R(4, 5) ≤ 31`, `R(4, 6) ≤ 50`,
     `R(3, 7) ≤ 26`, `R(4, 7) ≤ 75`;
   - a sharpened zero-neighbor outsider bound `|U₀| ≤ {0, 1, 3, 5, 8, 11, 15}` for `r = 1..7`
     (adding `|U₀| ≤ (r - 1) + R(4, |I₁|)` to tighten `r = 7` from `17` down to `15`) together
     with the universal bipartite bound `2 * |U₀| ≤ r * (r - 1)` for `r = 8, 9` (`|U₀| ≤ 28, 36`);
   - the simultaneous two-neighbor and single-neighbor swap `2 * |B| + |U₁| ≤ d * (19 - d)`;
   - exact separation of `B` (`2 * E(z) = 4` for `z ∈ B`) from `A \ B` (`kz(z) ≥ 3`), with sharp
     linear tangents `2 * E(z) + 12 ≤ 12 * kz(z)` (at `d = 11`) and `2 * E(z) + 36 ≤ 15 * kz(z)`
     (at `d ∈ {10, 12..18}`), plus `60 * t ≤ ∑ S + 30 * ∑ d`, yielding per-vertex
     `25 * T + 2 * S + 60 * d ≤ 2931`;
   - contradicting KNS `27/7/6` at `m₀ = 37, t₀ = 43` (`45 * 43 * 109 * 108 = 22,778,820 > 22,773,870 = 7770 * 2931`)
     for every `n ≥ 110`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold19

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/217517
-- The following helpers are from the merged parent reduction by hkalodner.
private lemma transversal_of_free {n : ℕ} {G : SimpleGraph (Fin n)}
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


private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ hp hnp => hnp hp))]
  congr 1
  ext x
  simp only [mem_union, mem_filter]
  tauto

private lemma sum_filter_adj_even {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) :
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

private lemma no_tri_of_adj_cliqueFree4 {m : ℕ} {G : SimpleGraph (Fin m)}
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

private lemma ramsey_4_1 {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m))
    (hS : 1 ≤ S.card) :
    ∃ I ⊆ S, I.card = 1 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  refine ⟨{v}, singleton_subset_iff.mpr hv, card_singleton v, ?_⟩
  intro a ha b hb
  rw [mem_singleton.mp ha, mem_singleton.mp hb]
  exact G.loopless.irrefl _

private lemma ramsey_4_2 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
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

private lemma ramsey_3_3 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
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

private lemma ramsey_4_3 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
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

private lemma ramsey_3_4 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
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

private lemma ramsey_4_4 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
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

private lemma mantel_ordered_edges {m : ℕ} (G : SimpleGraph (Fin m)) (N : Finset (Fin m))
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


private lemma sum_link_ordered_edges_eq_six_tri {m : ℕ} (G : SimpleGraph (Fin m)) :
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


private lemma ramsey_3_5 {m : ℕ} {G : SimpleGraph (Fin m)}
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

private lemma ramsey_4_5 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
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


private lemma local_peeling_setup_gen {m k : ℕ} {G : SimpleGraph (Fin m)}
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


end Threshold19

end


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold19

private abbrev NoTriangle {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private abbrev AllHaveTriangle {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ U : Finset (Fin m), U.card = 19 →
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

private noncomputable abbrev twiceEdges {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : ℕ :=
  ∑ x ∈ S, (S.filter (G.Adj x)).card

private lemma exists_high_deg_or_high_nondeg_parity {m : ℕ} (G : SimpleGraph (Fin m))
    (S : Finset (Fin m)) (a b : ℕ) (ha_even : Even a) (hb_even : Even b) (ha_pos : 1 ≤ a)
    (hS : a + b - 1 ≤ S.card) :
    (∃ v ∈ S, a ≤ (S.filter (G.Adj v)).card) ∨
    (∃ v ∈ S, b ≤ ((S.erase v).filter (fun u => ¬ G.Adj v u)).card) := by
  by_cases hhi : ∃ v ∈ S, a ≤ (S.filter (G.Adj v)).card
  · exact Or.inl hhi
  · right
    push Not at hhi
    by_cases hgt : a + b ≤ S.card
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hlt := hhi v hv
      have hNle : ((S.erase v).filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (erase_subset _ _))
      have hNM : ((S.erase v).filter (G.Adj v)).card +
          ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
        rw [card_filter_add_not, card_erase_of_mem hv]
      exact ⟨v, hv, by omega⟩
    · have hSeq : S.card = a + b - 1 := by omega
      by_contra hno
      push Not at hno
      have hall : ∀ v ∈ S, (S.filter (G.Adj v)).card = a - 1 := by
        intro v hv
        have hlt := hhi v hv
        have hM := hno v hv
        have hNeq : (S.erase v).filter (G.Adj v) = S.filter (G.Adj v) := by
          ext u; simp only [mem_filter, mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
        have hNM : ((S.erase v).filter (G.Adj v)).card +
            ((S.erase v).filter (fun u => ¬ G.Adj v u)).card = S.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        rw [hNeq] at hNM
        omega
      have hsum : ∑ v ∈ S, (S.filter (G.Adj v)).card = (a + b - 1) * (a - 1) := by
        rw [Finset.sum_congr rfl hall, Finset.sum_const, smul_eq_mul, hSeq]
      obtain ⟨k, hk⟩ := sum_filter_adj_even G S
      obtain ⟨pa, hpa⟩ := ha_even
      obtain ⟨pb, hpb⟩ := hb_even
      have hodd : ((a + b - 1) * (a - 1)) % 2 = 1 := by
        have h1 : (a + b - 1) % 2 = 1 := by omega
        have h2 : (a - 1) % 2 = 1 := by omega
        rw [Nat.mul_mod, h1, h2]
      omega

private lemma ramsey_3_6_19 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : NoTriangle G S) (hS : 19 ≤ S.card) :
    ∃ I ⊆ S, I.card = 6 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  rcases exists_high_deg_or_high_nondeg_parity G S 6 14 ⟨3, rfl⟩ ⟨7, rfl⟩ (by omega) hS with
    ⟨v, hv, hN6⟩ | ⟨v, hv, hM14⟩
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN6
    refine ⟨I, hIN.trans (filter_subset _ _), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a haN.1 b hbN.1 ⟨haN.2, hbN.2, hab⟩
  · let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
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

private lemma ramsey_4_5_31 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 31 ≤ S.card) :
    ∃ I ⊆ S, I.card = 5 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  rcases exists_high_deg_or_high_nondeg_parity G S 14 18 ⟨7, rfl⟩ ⟨9, rfl⟩ (by omega) hS with
    ⟨v, _, hN14⟩ | ⟨v, hv, hM18⟩
  · let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_5 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN14
    exact ⟨I, hIN.trans (filter_subset _ _), hIcard, hIind⟩
  · let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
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

private lemma ramsey_4_6_50 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 50 ≤ S.card) :
    ∃ I ⊆ S, I.card = 6 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN19 : 19 ≤ N.card
  · obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_6_19 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN19
    exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, hIind⟩
  · have hM31 : 31 ≤ M.card := by omega
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_5_31 h4 M hM31
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans ((filter_subset _ _).trans (erase_subset _ _))),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_3_7_26 {m : ℕ} {G : SimpleGraph (Fin m)} (S : Finset (Fin m))
    (h3 : NoTriangle G S) (hS : 26 ≤ S.card) :
    ∃ I ⊆ S, I.card = 7 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let N := (S.erase v).filter (G.Adj v)
  let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
  have hNM : N.card + M.card = S.card - 1 := by
    rw [card_filter_add_not, card_erase_of_mem hv]
  by_cases hN7 : 7 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN7
    refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIcard, ?_⟩
    intro a ha b hb hab
    have haN := mem_filter.mp (hIN ha)
    have hbN := mem_filter.mp (hIN hb)
    exact h3 v hv a (mem_of_mem_erase haN.1) b (mem_of_mem_erase hbN.1) ⟨haN.2, hbN.2, hab⟩
  · have hM19 : 19 ≤ M.card := by omega
    have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_3_6_19 M
      (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM19
    have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
    refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
      by rw [card_insert_of_notMem hvJ, hJcard], ?_⟩
    intro a ha b hb
    rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
    · exact G.loopless.irrefl _
    · exact (mem_filter.mp (hJM hbJ)).2
    · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
    · exact hJind a haJ b hbJ

private lemma ramsey_4_7_75 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4)
    (S : Finset (Fin m)) (hS : 75 ≤ S.card) :
    ∃ I ⊆ S, I.card = 7 ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  rcases exists_high_deg_or_high_nondeg_parity G S 26 50 ⟨13, rfl⟩ ⟨25, rfl⟩ (by omega) hS with
    ⟨v, _, hN26⟩ | ⟨v, hv, hM50⟩
  · let N := S.filter (G.Adj v)
    obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_7_26 N
      (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN26
    exact ⟨I, hIN.trans (filter_subset _ _), hIcard, hIind⟩
  · let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    obtain ⟨J, hJM, hJcard, hJind⟩ := ramsey_4_6_50 h4 M hM50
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
    {U : Finset (Fin m)} (halpha : AllHaveTriangle G) (hU : NoTriangle G U) : U.card ≤ 18 := by
  by_contra! h
  obtain ⟨V, hVU, hV⟩ := le_card_iff_exists_subset_card.mp (show 19 ≤ U.card by omega)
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

private lemma two_and_single_neighbor_swap {m : ℕ} {G : SimpleGraph (Fin m)} (hG : G.CliqueFree 4)
    {N B U₁ : Finset (Fin m)} (hN : NoTriangle G N)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)))
    (hU₁ : ∀ z ∈ U₁, (N.filter (G.Adj z)).card = 1)
    (p : Fin m) (hpN : p ∈ N) :
    NoTriangle G (N.erase p ∪ (B ∪ U₁).filter (G.Adj p)) := by
  let V := N.erase p
  let W := (B ∪ U₁).filter (G.Adj p)
  have hpW : ∀ z ∈ W, G.Adj p z := fun z hz => (mem_filter.mp hz).2
  have hvN : ∀ a ∈ V, a ∈ N := fun a ha => mem_of_mem_erase ha
  have hvp : ∀ a ∈ V, a ≠ p := fun a ha => (mem_erase.mp ha).1
  have hU₁_no_V : ∀ z ∈ W, z ∈ U₁ → ∀ a ∈ V, ¬ G.Adj a z := by
    intro z hz hzU a ha haz
    have h1 := hU₁ z hzU
    have hp_mem : p ∈ N.filter (G.Adj z) := mem_filter.mpr ⟨hpN, (hpW z hz).symm⟩
    have ha_mem : a ∈ N.filter (G.Adj z) := mem_filter.mpr ⟨hvN a ha, haz.symm⟩
    have hpair : ({a, p} : Finset (Fin m)) ⊆ N.filter (G.Adj z) := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hc := card_le_card hpair
    rw [card_pair (hvp a ha)] at hc
    omega
  have hOne : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ W,
      G.Adj a b → G.Adj a c → G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    rcases mem_union.mp (mem_filter.mp hc).1 with hcB | hcU
    · have hpair := equal_pair_of_card_two (hB c hcB).1
        (mem_filter.mpr ⟨hvN a ha, hac.symm⟩) (mem_filter.mpr ⟨hvN b hb, hbc.symm⟩) hab.ne
      have hmem : p ∈ N.filter (G.Adj c) := mem_filter.mpr ⟨hpN, (hpW c hc).symm⟩
      rw [hpair] at hmem
      simp [Ne.symm (hvp a ha), Ne.symm (hvp b hb)] at hmem
    · exact hU₁_no_V c hc hcU a ha hac
  have hTwo : ∀ a ∈ V, ∀ b ∈ W, ∀ c ∈ W,
      G.Adj a b → G.Adj a c → G.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    rcases mem_union.mp (mem_filter.mp hb).1 with hbB | hbU
    swap
    · exact hU₁_no_V b hb hbU a ha hab
    · have hpair := equal_pair_of_card_two (hB b hbB).1
        (mem_filter.mpr ⟨hvN a ha, hab.symm⟩)
        (mem_filter.mpr ⟨hpN, (hpW b hb).symm⟩) (hvp a ha)
      have hap : G.Adj a p := by
        have hpos := (hB b hbB).2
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
  intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
  change x ∈ V ∪ W at hx; change y ∈ V ∪ W at hy; change z ∈ V ∪ W at hz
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

private lemma count_two_and_single_rows {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N B U₁ : Finset (Fin m)} (hN : NoTriangle G N)
    (hNB : Disjoint N B) (hNU₁ : Disjoint N U₁) (hBU₁ : Disjoint B U₁)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)))
    (hU₁ : ∀ z ∈ U₁, (N.filter (G.Adj z)).card = 1) :
    2 * B.card + U₁.card ≤ N.card * (19 - N.card) := by
  have hrow : ∀ p ∈ N, ((B ∪ U₁).filter (G.Adj p)).card ≤ 19 - N.card := by
    intro p hp
    have h := card_triangle_free_le halpha (two_and_single_neighbor_swap hG hN hB hU₁ p hp)
    have hdisj : Disjoint (N.erase p) ((B ∪ U₁).filter (G.Adj p)) :=
      Disjoint.mono (erase_subset _ _) (filter_subset _ _) (disjoint_union_right.mpr ⟨hNB, hNU₁⟩)
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hp] at h
    have hn : 0 < N.card := card_pos.mpr ⟨p, hp⟩
    omega
  have hsum_eq : 2 * B.card + U₁.card = ∑ z ∈ B ∪ U₁, (N.filter (G.Adj z)).card := by
    rw [sum_union hBU₁]
    have h1 : 2 * B.card = ∑ z ∈ B, (N.filter (G.Adj z)).card := by
      calc 2 * B.card = ∑ _z ∈ B, 2 := by simp [mul_comm]
        _ = _ := sum_congr rfl (fun z hz => (hB z hz).1.symm)
    have h2 : U₁.card = ∑ z ∈ U₁, (N.filter (G.Adj z)).card := by
      calc U₁.card = ∑ _z ∈ U₁, 1 := by simp
        _ = _ := sum_congr rfl (fun z hz => (hU₁ z hz).symm)
    omega
  calc 2 * B.card + U₁.card
      = ∑ z ∈ B ∪ U₁, (N.filter (G.Adj z)).card := hsum_eq
    _ = ∑ p ∈ N, ((B ∪ U₁).filter (G.Adj p)).card := by
        simp_rw [card_filter]
        rw [sum_comm]
        exact sum_congr rfl (fun p _ => sum_congr rfl (fun z _ => by
          by_cases h : G.Adj p z
          · simp [h, h.symm]
          · simp [h, show ¬ G.Adj z p from fun hzp => h hzp.symm]))
    _ ≤ N.card * (19 - N.card) := by
        simpa only [sum_const, smul_eq_mul] using sum_le_sum hrow

/-- Sharpened zero-neighbor outsider bound for `r = 19 - d ∈ {1..9}`:
`{0, 1, 3, 5, 8, 11, 15, 28, 36}` (using `|U₀| ≤ (r - 1) + R(4, |I₁|)` to tighten `r = 7` to `15`,
and universal nested-maximal-independent-set bipartite bound `2 * |U₀| ≤ r * (r - 1)` for `r = 8, 9`). -/
private def u0Cap19 (r : ℕ) : ℕ :=
  match r with
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 8
  | 6 => 11
  | 7 => 15
  | 8 => 28
  | _ => 36

private lemma zero_nbr_bipartite_le_19 {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N R : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R)
    (hdlo : 10 ≤ N.card) (hdhi : N.card ≤ 18) :
    (R.filter (fun z => (N.filter (G.Adj z)).card = 0)).card ≤ u0Cap19 (19 - N.card) := by
  let U₀ := R.filter (fun z => (N.filter (G.Adj z)).card = 0)
  let r := 19 - N.card
  change U₀.card ≤ u0Cap19 r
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
  let Inds := U₀.powerset.filter (fun I => ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
  have hIndsNe : Inds.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨I₁, hI₁mem, hI₁max⟩ := exists_max_image Inds Finset.card hIndsNe
  have hI₁sub : I₁ ⊆ U₀ := mem_powerset.mp (mem_filter.mp hI₁mem).1
  have hI₁ind : ∀ a ∈ I₁, ∀ b ∈ I₁, ¬ G.Adj a b := (mem_filter.mp hI₁mem).2
  have hNoBig1 : ∀ J ⊆ U₀, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ I₁.card := fun J hJ hJind =>
    hI₁max J (mem_filter.mpr ⟨mem_powerset.mpr hJ, hJind⟩)
  have hNoBig2 : ∀ I₂ ⊆ U₀ \ I₁, (∀ a ∈ I₂, ∀ b ∈ I₂, ¬ G.Adj a b) →
      I₁.card + I₂.card ≤ r - 1 := by
    intro I₂ hI₂sub hI₂ind
    have hBip : NoTriangle G (I₁ ∪ I₂) := by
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
    have hle := hU₀_no_tri (I₁ ∪ I₂) (union_subset hI₁sub (hI₂sub.trans sdiff_subset)) hBip
    rw [card_union_of_disjoint (Disjoint.mono_right hI₂sub disjoint_sdiff_self_right)] at hle
    exact hle
  have hI₁le : I₁.card ≤ r - 1 := by
    have := hNoBig2 ∅ (empty_subset _) (by simp); omega
  by_cases hr8 : 8 ≤ r
  · -- Universal nested-maximal-independent-set bipartite bound `2 * U₀.card ≤ r * (r - 1)`
    have hI₁dom : ∀ u ∈ U₀ \ I₁, ∃ x ∈ I₁, G.Adj x u := by
      intro u hu
      obtain ⟨huU, huNot⟩ := mem_sdiff.mp hu
      by_contra hnone; push Not at hnone
      have hmem : insert u I₁ ∈ Inds := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset huU hI₁sub), ?_⟩
        intro a ha b hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _
        · exact fun h => hnone b hb' h.symm
        · exact hnone a ha'
        · exact hI₁ind a ha' b hb'
      have hle := hI₁max (insert u I₁) hmem
      rw [card_insert_of_notMem huNot] at hle; omega
    let W := U₀ \ I₁
    let Inds2 := W.powerset.filter (fun I => ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
    have hInds2Ne : Inds2.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
    obtain ⟨I₂, hI₂mem, hI₂max⟩ := exists_max_image Inds2 Finset.card hInds2Ne
    have hI₂sub : I₂ ⊆ W := mem_powerset.mp (mem_filter.mp hI₂mem).1
    have hI₂ind : ∀ a ∈ I₂, ∀ b ∈ I₂, ¬ G.Adj a b := (mem_filter.mp hI₂mem).2
    have hI₂dom : ∀ v ∈ W \ I₂, ∃ y ∈ I₂, G.Adj y v := by
      intro v hv
      obtain ⟨hvW, hvNot⟩ := mem_sdiff.mp hv
      by_contra hnone; push Not at hnone
      have hmem : insert v I₂ ∈ Inds2 := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvW hI₂sub), ?_⟩
        intro a ha b hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _
        · exact fun h => hnone b hb' h.symm
        · exact hnone a ha'
        · exact hI₂ind a ha' b hb'
      have hle := hI₂max (insert v I₂) hmem
      rw [card_insert_of_notMem hvNot] at hle; omega
    have hab : I₁.card + I₂.card ≤ r - 1 := hNoBig2 I₂ hI₂sub hI₂ind
    have hNb_U0 : ∀ x : Fin m, (U₀.filter (G.Adj x)).card ≤ r - 1 := fun x =>
      hU₀_no_tri _ (filter_subset _ _) (no_tri_of_adj_cliqueFree4 hG x (fun v hv => (mem_filter.mp hv).2))
    have hB1 : U₀.card ≤ I₁.card * r := by
      have hcov : W ⊆ I₁.biUnion (fun x => U₀.filter (G.Adj x)) := fun u hu => by
        obtain ⟨x, hx, hxu⟩ := hI₁dom u hu
        exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨(mem_sdiff.mp hu).1, hxu⟩⟩
      have hWle : W.card ≤ I₁.card * (r - 1) := by
        calc W.card ≤ (I₁.biUnion (fun x => U₀.filter (G.Adj x))).card := card_le_card hcov
          _ ≤ ∑ x ∈ I₁, (U₀.filter (G.Adj x)).card := card_biUnion_le
          _ ≤ ∑ _x ∈ I₁, (r - 1) := sum_le_sum (fun x _ => hNb_U0 x)
          _ = I₁.card * (r - 1) := by simp
      have hsplit : W.card + I₁.card = U₀.card := card_sdiff_add_card_eq_card hI₁sub
      have hmul : I₁.card * (r - 1) + I₁.card = I₁.card * r := by
        have : r = (r - 1) + 1 := by omega
        calc I₁.card * (r - 1) + I₁.card = I₁.card * ((r - 1) + 1) := by ring
          _ = I₁.card * r := by rw [← this]
      omega
    have hB2 : U₀.card ≤ I₁.card + I₂.card * (r - 1) := by
      have hcov : W \ I₂ ⊆ I₂.biUnion (fun y => W.filter (G.Adj y)) := fun v hv => by
        obtain ⟨y, hy, hyv⟩ := hI₂dom v hv
        exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hyv⟩⟩
      have hNb_W : ∀ y ∈ I₂, (W.filter (G.Adj y)).card ≤ r - 2 := by
        intro y hy
        obtain ⟨x, hx, hxy⟩ := hI₁dom y (hI₂sub hy)
        have hxU : x ∈ U₀.filter (G.Adj y) := mem_filter.mpr ⟨hI₁sub hx, hxy.symm⟩
        have hxNotW : x ∉ W.filter (G.Adj y) := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hx
        have hsub : W.filter (G.Adj y) ⊆ (U₀.filter (G.Adj y)).erase x := fun v hv =>
          mem_erase.mpr ⟨fun h => hxNotW (h ▸ hv), mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩⟩
        have h1 := card_le_card hsub; rw [card_erase_of_mem hxU] at h1
        have h2 := hNb_U0 y; omega
      have hWle : (W \ I₂).card ≤ I₂.card * (r - 2) := by
        calc (W \ I₂).card ≤ (I₂.biUnion (fun y => W.filter (G.Adj y))).card := card_le_card hcov
          _ ≤ ∑ y ∈ I₂, (W.filter (G.Adj y)).card := card_biUnion_le
          _ ≤ ∑ _y ∈ I₂, (r - 2) := sum_le_sum hNb_W
          _ = I₂.card * (r - 2) := by simp
      have hsplit1 : W.card + I₁.card = U₀.card := card_sdiff_add_card_eq_card hI₁sub
      have hsplit2 : (W \ I₂).card + I₂.card = W.card := card_sdiff_add_card_eq_card hI₂sub
      have hmul : I₂.card * (r - 2) + I₂.card = I₂.card * (r - 1) := by
        have : r - 1 = (r - 2) + 1 := by omega
        calc I₂.card * (r - 2) + I₂.card = I₂.card * ((r - 2) + 1) := by ring
          _ = I₂.card * (r - 1) := by rw [← this]
      omega
    have hI2_le : I₂.card * (r - 1) ≤ (r - 1 - I₁.card) * (r - 1) := Nat.mul_le_mul_right _ (by omega)
    have hB2' : U₀.card ≤ I₁.card + (r - 1 - I₁.card) * (r - 1) := hB2.trans (Nat.add_le_add_left hI2_le _)
    have hlin : (r - 2) * U₀.card + r * U₀.card ≤
        (r - 2) * (I₁.card * r) + r * (I₁.card + (r - 1 - I₁.card) * (r - 1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hB1) (Nat.mul_le_mul_left _ hB2')
    have hcomb : (r - 1) * (2 * U₀.card) ≤ (r - 1) * (r * (r - 1)) := by
      have ha_le : I₁.card ≤ r - 1 := by omega
      zify [show 2 ≤ r by omega, ha_le, show 1 ≤ r by omega] at hlin ⊢
      nlinarith
    have h2le : 2 * U₀.card ≤ r * (r - 1) := Nat.le_of_mul_le_mul_left hcomb (by omega)
    have hr9 : r ≤ 9 := by omega
    generalize hr_eq : r = rr at hr8 hr9 h2le ⊢
    interval_cases rr <;> simp only [u0Cap19] <;> omega
  · -- Sharpened Ramsey-bipartite bound for r ∈ {1..7}, including `|U₀| ≤ (r - 1) + R(4, |I₁|)`!
    have hU₀_eq : (U₀ \ I₁).card + I₁.card = U₀.card := card_sdiff_add_card_eq_card hI₁sub
    have hR1 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 1) → S.card < 1 := by
      intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_1 G S hge; have := h J hJ hJi; omega
    have hR2 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 2) → S.card < 4 := by
      intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_2 hG S hge; have := h J hJ hJi; omega
    have hR3 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 3) → S.card < 9 := by
      intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_3 hG S hge; have := h J hJ hJi; omega
    have hB1_0 : I₁.card = 0 → U₀.card = 0 := fun ha => by
      have := hR1 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
    have hB1_1 : I₁.card = 1 → U₀.card ≤ 3 := fun ha => by
      have := hR2 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
    have hB1_2 : I₁.card = 2 → U₀.card ≤ 8 := fun ha => by
      have := hR3 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
    -- Sharp `a = 3` bound: pick any `v ∈ U₀`; `|N_{U₀}(v)| ≤ r - 1` and `|M_{U₀}(v)| ≤ R(4, 3) - 1 = 8` => `|U₀| ≤ r + 8`!
    have hB1_3_sharp : I₁.card = 3 → U₀.card ≤ r + 8 := fun ha => by
      by_cases hemp : U₀.card = 0
      · omega
      · obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < U₀.card)
        let Nv := (U₀.erase v).filter (G.Adj v)
        let Mv := (U₀.erase v).filter (fun u => ¬ G.Adj v u)
        have hNM : Nv.card + Mv.card = U₀.card - 1 := by
          rw [card_filter_add_not, card_erase_of_mem hv]
        have hNv_le : Nv.card ≤ r - 1 :=
          hU₀_no_tri Nv ((filter_subset _ _).trans (erase_subset _ _))
            (no_tri_of_adj_cliqueFree4 hG v (fun u hu => (mem_filter.mp hu).2))
        have hMv_le : Mv.card < 9 := by
          apply hR3 Mv
          intro J hJ hJind
          have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJ hv')).1).1 rfl
          have hJsub : insert v J ⊆ U₀ := insert_subset hv (hJ.trans ((filter_subset _ _).trans (erase_subset _ _)))
          have hJind' : ∀ a ∈ insert v J, ∀ b ∈ insert v J, ¬ G.Adj a b := by
            intro a ha' b hb'
            rcases mem_insert.mp ha' with rfl | haJ <;> rcases mem_insert.mp hb' with rfl | hbJ
            · exact G.loopless.irrefl _
            · exact (mem_filter.mp (hJ hbJ)).2
            · exact fun h => (mem_filter.mp (hJ haJ)).2 h.symm
            · exact hJind a haJ b hbJ
          have := hNoBig1 (insert v J) hJsub hJind'
          rw [card_insert_of_notMem hvJ] at this
          omega
        omega
    have hB2_1 : r - I₁.card = 1 → (U₀ \ I₁).card = 0 := fun hr => by
      have := hR1 (U₀ \ I₁) (fun J hJ hJi => by have := hNoBig2 J hJ hJi; omega); omega
    have hB2_2 : r - I₁.card = 2 → (U₀ \ I₁).card ≤ 3 := fun hr => by
      have := hR2 (U₀ \ I₁) (fun J hJ hJi => by have := hNoBig2 J hJ hJi; omega); omega
    have hB2_3 : r - I₁.card = 3 → (U₀ \ I₁).card ≤ 8 := fun hr => by
      have := hR3 (U₀ \ I₁) (fun J hJ hJi => by have := hNoBig2 J hJ hJi; omega); omega
    have hr1 : 1 ≤ r := by omega
    have hr7 : r ≤ 7 := by omega
    have ha6 : I₁.card ≤ 6 := by omega
    generalize hr_eq : r = rr at hr1 hr7 hI₁le hB1_3_sharp hB2_1 hB2_2 hB2_3 ⊢
    generalize ha_eq : I₁.card = aa at ha6 hI₁le hU₀_eq hB1_0 hB1_1 hB1_2 hB1_3_sharp hB2_1 hB2_2 hB2_3 ⊢
    interval_cases rr <;> interval_cases aa <;>
      (try have := hB1_0 rfl) <;> (try have := hB1_1 rfl) <;> (try have := hB1_2 rfl) <;>
      (try have := hB1_3_sharp rfl) <;>
      (try have := hB2_1 rfl) <;> (try have := hB2_2 rfl) <;> (try have := hB2_3 rfl) <;>
      simp only [u0Cap19] at * <;> omega

private lemma local_count_arith19 {m d T S aCard bCard u0 u1 pos sumA sumRA : ℕ}
    (hm : 110 ≤ m) (hd10 : 10 ≤ d) (hd18 : d ≤ 18)
    (hMantelT : 2 * T ≤ d * d) (hEvenT : Even T)
    (hcross : sumA + sumRA + T ≤ 17 * d)
    (hA12 : d = 12 → 23 ≤ aCard) (hA13 : d = 13 → 47 ≤ aCard)
    (hA14 : d = 14 → 65 ≤ aCard) (hA15 : d = 15 → 77 ≤ aCard)
    (hA16 : d = 16 → 85 ≤ aCard) (hA17 : d = 17 → 89 ≤ aCard) (hA18 : d = 18 → 91 ≤ aCard)
    (hU10 : d = 10 → u0 ≤ 36) (hU11 : d = 11 → u0 ≤ 28) (hU12 : d = 12 → u0 ≤ 15)
    (hU13 : d = 13 → u0 ≤ 11) (hU14 : d = 14 → u0 ≤ 8) (hU15 : d = 15 → u0 ≤ 5)
    (hU16 : d = 16 → u0 ≤ 3) (hU17 : d = 17 → u0 ≤ 1) (hU18 : d = 18 → u0 ≤ 0)
    (hSwap : 2 * bCard + u1 ≤ d * (19 - d))
    (hBA : bCard ≤ aCard)
    (hA_charge : 3 * aCard ≤ sumA + bCard)
    (hPosCard : pos + aCard + u0 = m - 1 - d)
    (hPosCharge : 2 * pos ≤ sumRA + u1)
    (hPos1 : pos ≤ sumRA)
    (hA2 : 2 * aCard ≤ sumA) :
    T ≤ 72 ∧
      ((d = 11 → 2 * S + 12 * (aCard - bCard) ≤ 4 * bCard + 12 * (sumA - 2 * bCard)) →
       (d ≠ 11 → 2 * S + 36 * (aCard - bCard) ≤ 4 * bCard + 15 * (sumA - 2 * bCard)) →
       25 * T + 2 * S + 60 * d ≤ 2931) := by
  obtain ⟨qT, hqT⟩ := hEvenT
  have hT : T ≤ 72 := by
    interval_cases d
    · omega
    · omega
    · have := hA12 rfl; have := hU12 rfl; omega
    · have := hA13 rfl; have := hU13 rfl; omega
    · have := hA14 rfl; have := hU14 rfl; omega
    · have := hA15 rfl; have := hU15 rfl; omega
    · have := hA16 rfl; have := hU16 rfl; omega
    · have := hA17 rfl; have := hU17 rfl; omega
    · have := hA18 rfl; have := hU18 rfl; omega
  refine ⟨hT, fun h11 hne11 => ?_⟩
  interval_cases d
  · have := hU10 rfl; have := hne11 (by omega); omega
  · have := hU11 rfl; have := h11 rfl; omega
  · have := hA12 rfl; have := hU12 rfl; have := hne11 (by omega); omega
  · have := hA13 rfl; have := hU13 rfl; have := hne11 (by omega); omega
  · have := hA14 rfl; have := hU14 rfl; have := hne11 (by omega); omega
  · have := hA15 rfl; have := hU15 rfl; have := hne11 (by omega); omega
  · have := hA16 rfl; have := hU16 rfl; have := hne11 (by omega); omega
  · have := hA17 rfl; have := hU17 rfl; have := hne11 (by omega); omega
  · have := hA18 rfl; have := hU18 rfl; have := hne11 (by omega); omega

private lemma local_count19 {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 110 ≤ m)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 18)
    (halpha : AllHaveTriangle G) (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let T := twiceEdges G N
    let S := ∑ z ∈ (univ.erase w) \ N, twiceEdges G (N.filter (G.Adj z))
    25 * T + 2 * S + 60 * N.card ≤ 2931 := by
  have hsetup := local_peeling_setup_gen (k := 18) (by omega) hG hdegree halpha w
  dsimp only at hsetup ⊢
  let N := univ.filter (G.Adj w)
  let R := (univ.erase w) \ N
  let T := twiceEdges G N
  let E : Fin m → ℕ := fun z => twiceEdges G (N.filter (G.Adj z))
  let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
  let S := ∑ z ∈ R, E z
  let A := R.filter (fun z => 0 < E z)
  let d := N.card
  change 25 * T + 2 * S + 60 * d ≤ 2931
  change (2 * T ≤ d * d) ∧ Even T ∧ (S = ∑ z ∈ A, E z) ∧ Even S ∧
    ((∑ z ∈ R, kz z) + T ≤ 17 * d) ∧ (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * E z ≤ kz z * kz z) ∧ (∀ z ∈ R, E z ≤ T) ∧
    (∀ z ∈ R, Even (E z)) ∧ _ at hsetup
  obtain ⟨hMantelT, hEvenT, hS, _, hcross, hmin, hMantelE, hEt, hEvenE, hRam⟩ := hsetup
  change ∀ r4 : ℕ, (∀ U : Finset (Fin m), r4 ≤ U.card →
    ∃ I ⊆ U, I.card = (19 : ℕ) - d ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
    m ≤ d + A.card + r4 at hRam
  have hd : d ≤ 18 := hdegree w
  have hkz : ∀ z, kz z ≤ d := fun z => card_le_card (filter_subset _ _)
  by_cases hd9 : d ≤ 9
  · have hd2 : d * d ≤ 81 := Nat.mul_le_mul hd9 hd9
    have hT : T ≤ 40 := by omega
    have hpoint : ∀ z ∈ R, 2 * E z ≤ 9 * kz z := fun z hz =>
      (hMantelE z hz).trans (Nat.mul_le_mul_right _ ((hkz z).trans hd9))
    have hSbound : 2 * S ≤ 9 * ∑ z ∈ R, kz z := by
      simp only [S, mul_sum]; exact sum_le_sum hpoint
    omega
  · have hA : (d = 12 → 23 ≤ A.card) ∧ (d = 13 → 47 ≤ A.card) ∧
        (d = 14 → 65 ≤ A.card) ∧ (d = 15 → 77 ≤ A.card) ∧
        (d = 16 → 85 ≤ A.card) ∧ (d = 17 → 89 ≤ A.card) ∧ (d = 18 → 91 ≤ A.card) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro he; have h := hRam 75 (fun U hU => by rw [he]; exact ramsey_4_7_75 hG U hU); omega
      · intro he; have h := hRam 50 (fun U hU => by rw [he]; exact ramsey_4_6_50 hG U hU); omega
      · intro he; have h := hRam 31 (fun U hU => by rw [he]; exact ramsey_4_5_31 hG U hU); omega
      · intro he; have h := hRam 18 (fun U hU => by rw [he]; exact ramsey_4_4 hG U hU); omega
      · intro he; have h := hRam 9 (fun U hU => by rw [he]; exact ramsey_4_3 hG U hU); omega
      · intro he; have h := hRam 4 (fun U hU => by rw [he]; exact ramsey_4_2 hG U hU); omega
      · intro he; have h := hRam 1 (fun U hU => by rw [he]; exact ramsey_4_1 G U hU); omega
    have hN : NoTriangle G N :=
      no_tri_of_adj_cliqueFree4 hG w (fun x hx => (mem_filter.mp hx).2)
    let B := A.filter (fun z => kz z = 2)
    let U₁ := (R \ A).filter (fun z => kz z = 1)
    have hB_spec : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)) :=
      fun z hz => ⟨(mem_filter.mp hz).2, (mem_filter.mp (mem_filter.mp hz).1).2⟩
    have hU₁_spec : ∀ z ∈ U₁, (N.filter (G.Adj z)).card = 1 := fun z hz => (mem_filter.mp hz).2
    have hNB : Disjoint N B := Disjoint.mono_right ((filter_subset _ _).trans (filter_subset _ _)) disjoint_sdiff_self_right
    have hNU₁ : Disjoint N U₁ := Disjoint.mono_right ((filter_subset _ _).trans sdiff_subset) disjoint_sdiff_self_right
    have hBU₁ : Disjoint B U₁ := Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_right
    have hSwap := count_two_and_single_rows hG halpha hN hNB hNU₁ hBU₁ hB_spec hU₁_spec
    change 2 * B.card + U₁.card ≤ d * (19 - d) at hSwap
    have hBA : B.card ≤ A.card := card_le_card (filter_subset _ _)
    have hA_charge : 3 * A.card ≤ (∑ z ∈ A, kz z) + B.card := by
      have hpt : ∀ z ∈ A, 3 ≤ kz z + if kz z = 2 then 1 else 0 := fun z hz => by
        have := hmin z hz; split <;> omega
      have h := sum_le_sum hpt
      simp only [sum_const, smul_eq_mul, sum_add_distrib] at h
      rw [← card_filter] at h
      simpa [B, mul_comm] using h
    let U₀ := R.filter (fun z => kz z = 0)
    have hU₀ : U₀.card ≤ u0Cap19 (19 - d) :=
      zero_nbr_bipartite_le_19 hG halpha hN disjoint_sdiff_self_right (by omega) hd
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
    have hPosSub : R \ (A ∪ U₀) ⊆ R \ A := fun z hz =>
      mem_sdiff.mpr ⟨(mem_sdiff.mp hz).1, fun ha => (mem_sdiff.mp hz).2 (mem_union_left _ ha)⟩
    have hPosCharge : 2 * (R \ (A ∪ U₀)).card ≤ (∑ z ∈ R \ A, kz z) + U₁.card := by
      have hpt : ∀ z ∈ R \ (A ∪ U₀), 2 ≤ kz z + if kz z = 1 then 1 else 0 := fun z hz => by
        have hzR : z ∈ R := (mem_sdiff.mp hz).1
        have hzNotU : z ∉ U₀ := fun hu => (mem_sdiff.mp hz).2 (mem_union_right _ hu)
        have hne0 : kz z ≠ 0 := fun h0 => hzNotU (mem_filter.mpr ⟨hzR, h0⟩)
        split <;> omega
      have h := sum_le_sum hpt
      simp only [sum_const, smul_eq_mul, sum_add_distrib] at h
      rw [← card_filter] at h
      have hU₁le : ((R \ (A ∪ U₀)).filter (fun z => kz z = 1)).card ≤ U₁.card :=
        card_le_card (filter_subset_filter _ hPosSub)
      have hSumle : ∑ z ∈ R \ (A ∪ U₀), kz z ≤ ∑ z ∈ R \ A, kz z := sum_le_sum_of_subset hPosSub
      omega
    have hPos1 : (R \ (A ∪ U₀)).card ≤ ∑ z ∈ R \ A, kz z := by
      calc (R \ (A ∪ U₀)).card = ∑ _z ∈ R \ (A ∪ U₀), 1 := by simp
        _ ≤ ∑ z ∈ R \ (A ∪ U₀), kz z := sum_le_sum fun z hz => by
            have hzR : z ∈ R := (mem_sdiff.mp hz).1
            have hzNotU : z ∉ U₀ := fun hu => (mem_sdiff.mp hz).2 (mem_union_right _ hu)
            have hne0 : kz z ≠ 0 := fun h0 => hzNotU (mem_filter.mpr ⟨hzR, h0⟩)
            omega
        _ ≤ ∑ z ∈ R \ A, kz z := sum_le_sum_of_subset hPosSub
    have hA2 : 2 * A.card ≤ ∑ z ∈ A, kz z := by
      calc 2 * A.card = ∑ _z ∈ A, 2 := by simp [mul_comm]
        _ ≤ ∑ z ∈ A, kz z := sum_le_sum hmin
    have hSplitSum : (∑ z ∈ R \ A, kz z) + (∑ z ∈ A, kz z) = ∑ z ∈ R, kz z :=
      Finset.sum_sdiff (filter_subset _ _)
    have hU₀_cases : (d = 10 → U₀.card ≤ 36) ∧ (d = 11 → U₀.card ≤ 28) ∧
        (d = 12 → U₀.card ≤ 15) ∧ (d = 13 → U₀.card ≤ 11) ∧
        (d = 14 → U₀.card ≤ 8) ∧ (d = 15 → U₀.card ≤ 5) ∧
        (d = 16 → U₀.card ≤ 3) ∧ (d = 17 → U₀.card ≤ 1) ∧ (d = 18 → U₀.card ≤ 0) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro he; rw [he] at hU₀; exact hU₀)
    obtain ⟨hU10, hU11, hU12, hU13, hU14, hU15, hU16, hU17, hU18⟩ := hU₀_cases
    obtain ⟨hA12, hA13, hA14, hA15, hA16, hA17, hA18⟩ := hA
    have harith := local_count_arith19 hm (by omega) hd hMantelT hEvenT (by omega)
      hA12 hA13 hA14 hA15 hA16 hA17 hA18 hU10 hU11 hU12 hU13 hU14 hU15 hU16 hU17 hU18
      hSwap hBA hA_charge hPosCard hPosCharge hPos1 hA2 (S := S)
    have hTmax : T ≤ 72 := harith.1
    -- Split S = ∑_{B} E z + ∑_{A \ B} E z, with 2 * E z ≤ 4 on B!
    have hBsubA : B ⊆ A := filter_subset _ _
    have hSsplit : S = (∑ z ∈ A \ B, E z) + (∑ z ∈ B, E z) := by
      rw [hS, Finset.sum_sdiff hBsubA]
    have hKsplit : (∑ z ∈ A \ B, kz z) + (∑ z ∈ B, kz z) = ∑ z ∈ A, kz z :=
      Finset.sum_sdiff hBsubA
    have hKB : ∑ z ∈ B, kz z = 2 * B.card := by
      calc ∑ z ∈ B, kz z = ∑ _z ∈ B, 2 := sum_congr rfl (fun z hz => (mem_filter.mp hz).2)
        _ = 2 * B.card := by simp [mul_comm]
    have hEB : 2 * ∑ z ∈ B, E z ≤ 4 * B.card := by
      rw [mul_sum]
      calc ∑ z ∈ B, 2 * E z ≤ ∑ _z ∈ B, 4 := sum_le_sum fun z hz => by
            have hzR := (mem_filter.mp (hBsubA hz)).1
            have hmE := hMantelE z hzR
            have hk2 : kz z = 2 := (mem_filter.mp hz).2
            rw [hk2] at hmE; omega
        _ = 4 * B.card := by simp [mul_comm]
    have hCardAB : (A \ B).card = A.card - B.card := by
      have := card_sdiff_add_card_eq_card hBsubA; omega
    have hKAB : ∑ z ∈ A \ B, kz z = (∑ z ∈ A, kz z) - 2 * B.card := by omega
    have hminAB : ∀ z ∈ A \ B, 3 ≤ kz z := fun z hz => by
      have hzA := (mem_sdiff.mp hz).1
      have hzNotB := (mem_sdiff.mp hz).2
      have h2 := hmin z hzA
      have hne2 : kz z ≠ 2 := fun h => hzNotB (mem_filter.mpr ⟨hzA, h⟩)
      omega
    refine harith.2 (fun hd11 => ?_) (fun _ => ?_)
    · have hpt11 : ∀ z ∈ A \ B, 2 * E z + 12 ≤ 12 * kz z := fun z hz => by
        have hzR := (mem_filter.mp (mem_sdiff.mp hz).1).1
        have hmE := hMantelE z hzR
        obtain ⟨qE, hqE⟩ := hEvenE z hzR
        have hlo := hminAB z hz
        have hkd : kz z ≤ 11 := by have := hkz z; omega
        interval_cases kz z <;> omega
      have hsum11 : 2 * (∑ z ∈ A \ B, E z) + 12 * (A \ B).card ≤ 12 * ∑ z ∈ A \ B, kz z := by
        calc 2 * (∑ z ∈ A \ B, E z) + 12 * (A \ B).card
            = ∑ z ∈ A \ B, (2 * E z + 12) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm (A \ B).card 12]
          _ ≤ 12 * ∑ z ∈ A \ B, kz z := by rw [mul_sum]; exact sum_le_sum hpt11
      rw [hCardAB, hKAB] at hsum11
      omega
    · have hptG : ∀ z ∈ A \ B, 2 * E z + 36 ≤ 15 * kz z := fun z hz => by
        have hzR := (mem_filter.mp (mem_sdiff.mp hz).1).1
        have hmE := hMantelE z hzR
        obtain ⟨qE, hqE⟩ := hEvenE z hzR
        have hlo := hminAB z hz
        have hle := hEt z hzR
        by_cases hsmall : kz z ≤ 12
        · interval_cases kz z <;> omega
        · omega
      have hsumG : 2 * (∑ z ∈ A \ B, E z) + 36 * (A \ B).card ≤ 15 * ∑ z ∈ A \ B, kz z := by
        calc 2 * (∑ z ∈ A \ B, E z) + 36 * (A \ B).card
            = ∑ z ∈ A \ B, (2 * E z + 36) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm (A \ B).card 36]
          _ ≤ 15 * ∑ z ∈ A \ B, kz z := by rw [mul_sum]; exact sum_le_sum hptG
      rw [hCardAB, hKAB] at hsumG
      omega

private lemma six_mul_choose_three (m : ℕ) : 6 * m.choose 3 = m * (m - 1) * (m - 2) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rcases k with _ | _ | k
    · rfl
    · rfl
    · rw [Nat.choose_succ_succ]
      have h2 : 2 * (k + 2).choose 2 = (k + 2) * (k + 1) := by
        rw [Nat.choose_two_right]
        have hsub0 : k + 2 - 1 = k + 1 := by omega
        rw [hsub0]
        have hdiv : 2 ∣ (k + 2) * (k + 1) := by
          rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
          · exact ⟨(t + 1) * (2 * t + 3), by ring⟩
        omega
      have hsub1 : k + 3 - 1 = k + 2 := by omega
      have hsub2 : k + 3 - 2 = k + 1 := by omega
      have hsub3 : k + 2 - 1 = k + 1 := by omega
      have hsub4 : k + 2 - 2 = k := by omega
      rw [hsub1, hsub2]
      rw [hsub3, hsub4] at ih
      linarith

/-- Simultaneous closure of ALL `m ≥ 110` at pure-triangle `H(m) = 19`. -/
private lemma threshold_bound19 {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 110 ≤ m)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 18)
    (halpha : AllHaveTriangle G)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hT := sum_link_ordered_edges_eq_six_tri G
  have hS := sum_twoS_lower_r5 hG
  have hUpper : (∑ w : Fin m, (25 * twiceEdges G (univ.filter (G.Adj w)) +
      2 * (∑ z ∈ (univ.erase w) \ univ.filter (G.Adj w),
        twiceEdges G ((univ.filter (G.Adj w)).filter (G.Adj z))) +
      60 * (univ.filter (G.Adj w)).card)) ≤ 2931 * m := by
    calc _ ≤ ∑ _w : Fin m, (2931 : ℕ) := sum_le_sum fun w _ => local_count19 hm hG hdegree halpha w
      _ = 2931 * m := by simp [mul_comm]
  simp_rw [sum_add_distrib, ← mul_sum] at hUpper
  dsimp only [twiceEdges] at hUpper
  dsimp only at hT hS
  have htri_le : 270 * (G.cliqueFinset 3).card ≤ 2931 * m := by omega
  have hk := hcount 37 43 (by omega) (by omega) (fun t ht => by omega)
  have h37 : (37 : ℕ).choose 3 = 7770 := by decide
  rw [h37] at hk
  have hmul : 45 * 43 * (6 * m.choose 3) ≤ 7770 * (270 * (G.cliqueFinset 3).card) := by linarith
  rw [six_mul_choose_three m] at hmul
  have hstep : m * (45 * 43 * (m - 1) * (m - 2)) ≤ m * (7770 * 2931) := by nlinarith
  have hcut := Nat.le_of_mul_le_mul_left hstep (by omega)
  have hlow : 45 * 43 * 109 * 108 ≤ 45 * 43 * (m - 1) * (m - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (45 * 43) (by omega)) (by omega)
  omega

end Threshold19

end

namespace R319Witness

open Finset SimpleGraph
open scoped Classical

/-- Connection set `S` on `ℤ/105ℤ` (18 elements, symmetric, triangle-free, `1 ∈ S`). -/
private def S_mask : ℕ := 0x100881082044048088104204402

private def rows2 : Array ℕ := #[
  0x100881082044048088104204402, 0x1102104088090110208408805, 0x220420811012022041081100a,
  0x4408410220240440821022014, 0x8810820440480881042044028, 0x11021040880901102084088050,
  0x220420811012022041081100a0, 0x44084102202404408210220140, 0x88108204404808810420440280,
  0x110210408809011020840880500, 0x20420811012022041081100a01, 0x40841022024044082102201402,
  0x81082044048088104204402804, 0x102104088090110208408805008, 0x420811012022041081100a011,
  0x8410220240440821022014022, 0x10820440480881042044028044, 0x21040880901102084088050088,
  0x420811012022041081100a0110, 0x84102202404408210220140220, 0x108204404808810420440280440,
  0x10408809011020840880500881, 0x20811012022041081100a01102, 0x41022024044082102201402204,
  0x82044048088104204402804408, 0x104088090110208408805008810, 0x811012022041081100a011021,
  0x10220240440821022014022042, 0x20440480881042044028044084, 0x40880901102084088050088108,
  0x811012022041081100a0110210, 0x102202404408210220140220420, 0x4404808810420440280440841,
  0x8809011020840880500881082, 0x11012022041081100a01102104, 0x22024044082102201402204208,
  0x44048088104204402804408410, 0x88090110208408805008810820, 0x11012022041081100a011021040,
  0x20240440821022014022042081, 0x40480881042044028044084102, 0x80901102084088050088108204,
  0x1012022041081100a0110210408, 0x2404408210220140220420811, 0x4808810420440280440841022,
  0x9011020840880500881082044, 0x12022041081100a01102104088, 0x24044082102201402204208110,
  0x48088104204402804408410220, 0x90110208408805008810820440, 0x12022041081100a011021040880,
  0x40440821022014022042081101, 0x80881042044028044084102202, 0x101102084088050088108204404,
  0x22041081100a0110210408809, 0x4408210220140220420811012, 0x8810420440280440841022024,
  0x11020840880500881082044048, 0x22041081100a01102104088090, 0x44082102201402204208110120,
  0x88104204402804408410220240, 0x110208408805008810820440480, 0x2041081100a011021040880901,
  0x40821022014022042081101202, 0x81042044028044084102202404, 0x102084088050088108204404808,
  0x41081100a0110210408809011, 0x8210220140220420811012022, 0x10420440280440841022024044,
  0x20840880500881082044048088, 0x41081100a01102104088090110, 0x82102201402204208110120220,
  0x104204402804408410220240440, 0x8408805008810820440480881, 0x1081100a011021040880901102,
  0x21022014022042081101202204, 0x42044028044084102202404408, 0x84088050088108204404808810,
  0x1081100a0110210408809011020, 0x10220140220420811012022041, 0x20440280440841022024044082,
  0x40880500881082044048088104, 0x81100a01102104088090110208, 0x102201402204208110120220410,
  0x4402804408410220240440821, 0x8805008810820440480881042, 0x1100a011021040880901102084,
  0x22014022042081101202204108, 0x44028044084102202404408210, 0x88050088108204404808810420,
  0x1100a0110210408809011020840, 0x20140220420811012022041081, 0x40280440841022024044082102,
  0x80500881082044048088104204, 0x100a01102104088090110208408, 0x1402204208110120220410811,
  0x2804408410220240440821022, 0x5008810820440480881042044, 0xa011021040880901102084088,
  0x14022042081101202204108110, 0x28044084102202404408210220, 0x50088108204404808810420440,
  0xa0110210408809011020840880, 0x140220420811012022041081100, 0x80440841022024044082102201
]

private def rows3 : Array ℕ := #[
  0x180881082044048088104204406, 0x10110210408809011020840880d, 0x220420811012022041081101b,
  0x4408410220240440821022036, 0x881082044048088104204406c, 0x110210408809011020840880d8,
  0x220420811012022041081101b0, 0x44084102202404408210220360, 0x881082044048088104204406c0,
  0x110210408809011020840880d80, 0x20420811012022041081101b01, 0x40841022024044082102203602,
  0x81082044048088104204406c04, 0x10210408809011020840880d808, 0x420811012022041081101b011,
  0x8410220240440821022036022, 0x1082044048088104204406c044, 0x210408809011020840880d8088,
  0x420811012022041081101b0110, 0x84102202404408210220360220, 0x1082044048088104204406c0440,
  0x10408809011020840880d80881, 0x20811012022041081101b01102, 0x41022024044082102203602204,
  0x82044048088104204406c04408, 0x10408809011020840880d808810, 0x811012022041081101b011021,
  0x10220240440821022036022042, 0x2044048088104204406c044084, 0x408809011020840880d8088108,
  0x811012022041081101b0110210, 0x102202404408210220360220420, 0x44048088104204406c0440841,
  0x8809011020840880d80881082, 0x11012022041081101b01102104, 0x22024044082102203602204208,
  0x44048088104204406c04408410, 0x8809011020840880d808810820, 0x11012022041081101b011021040,
  0x20240440821022036022042081, 0x4048088104204406c044084102, 0x809011020840880d8088108204,
  0x1012022041081101b0110210408, 0x2404408210220360220420811, 0x48088104204406c0440841022,
  0x9011020840880d80881082044, 0x12022041081101b01102104088, 0x24044082102203602204208110,
  0x48088104204406c04408410220, 0x9011020840880d808810820440, 0x12022041081101b011021040880,
  0x40440821022036022042081101, 0x8088104204406c044084102202, 0x1011020840880d8088108204404,
  0x22041081101b0110210408809, 0x4408210220360220420811012, 0x88104204406c0440841022024,
  0x11020840880d80881082044048, 0x22041081101b01102104088090, 0x44082102203602204208110120,
  0x88104204406c04408410220240, 0x11020840880d808810820440480, 0x2041081101b011021040880901,
  0x40821022036022042081101202, 0x8104204406c044084102202404, 0x1020840880d8088108204404808,
  0x41081101b0110210408809011, 0x8210220360220420811012022, 0x104204406c0440841022024044,
  0x20840880d80881082044048088, 0x41081101b01102104088090110, 0x82102203602204208110120220,
  0x104204406c04408410220240440, 0x840880d808810820440480881, 0x1081101b011021040880901102,
  0x21022036022042081101202204, 0x4204406c044084102202404408, 0x840880d8088108204404808810,
  0x1081101b0110210408809011020, 0x10220360220420811012022041, 0x204406c0440841022024044082,
  0x40880d80881082044048088104, 0x81101b01102104088090110208, 0x102203602204208110120220410,
  0x4406c04408410220240440821, 0x880d808810820440480881042, 0x1101b011021040880901102084,
  0x22036022042081101202204108, 0x4406c044084102202404408210, 0x880d8088108204404808810420,
  0x1101b0110210408809011020840, 0x20360220420811012022041081, 0x406c0440841022024044082102,
  0x80d80881082044048088104204, 0x101b01102104088090110208408, 0x3602204208110120220410811,
  0x6c04408410220240440821022, 0xd808810820440480881042044, 0x1b011021040880901102084088,
  0x36022042081101202204108110, 0x6c044084102202404408210220, 0xd8088108204404808810420440,
  0x1b0110210408809011020840880, 0x160220420811012022041081101, 0xc0440841022024044082102203
]

private def rows4 : Array ℕ := #[
  0x1c088108204404808810420440e, 0x18110210408809011020840881d, 0x10220420811012022041081103b,
  0x4408410220240440821022077, 0x88108204404808810420440ee, 0x110210408809011020840881dc,
  0x220420811012022041081103b8, 0x44084102202404408210220770, 0x88108204404808810420440ee0,
  0x110210408809011020840881dc0, 0x20420811012022041081103b81, 0x40841022024044082102207702,
  0x8108204404808810420440ee04, 0x10210408809011020840881dc08, 0x420811012022041081103b811,
  0x8410220240440821022077022, 0x108204404808810420440ee044, 0x210408809011020840881dc088,
  0x420811012022041081103b8110, 0x84102202404408210220770220, 0x108204404808810420440ee0440,
  0x10408809011020840881dc0881, 0x20811012022041081103b81102, 0x41022024044082102207702204,
  0x8204404808810420440ee04408, 0x10408809011020840881dc08810, 0x811012022041081103b811021,
  0x10220240440821022077022042, 0x204404808810420440ee044084, 0x408809011020840881dc088108,
  0x811012022041081103b8110210, 0x102202404408210220770220420, 0x4404808810420440ee0440841,
  0x8809011020840881dc0881082, 0x11012022041081103b81102104, 0x22024044082102207702204208,
  0x4404808810420440ee04408410, 0x8809011020840881dc08810820, 0x11012022041081103b811021040,
  0x20240440821022077022042081, 0x404808810420440ee044084102, 0x809011020840881dc088108204,
  0x1012022041081103b8110210408, 0x2404408210220770220420811, 0x4808810420440ee0440841022,
  0x9011020840881dc0881082044, 0x12022041081103b81102104088, 0x24044082102207702204208110,
  0x4808810420440ee04408410220, 0x9011020840881dc08810820440, 0x12022041081103b811021040880,
  0x40440821022077022042081101, 0x808810420440ee044084102202, 0x1011020840881dc088108204404,
  0x22041081103b8110210408809, 0x4408210220770220420811012, 0x8810420440ee0440841022024,
  0x11020840881dc0881082044048, 0x22041081103b81102104088090, 0x44082102207702204208110120,
  0x8810420440ee04408410220240, 0x11020840881dc08810820440480, 0x2041081103b811021040880901,
  0x40821022077022042081101202, 0x810420440ee044084102202404, 0x1020840881dc088108204404808,
  0x41081103b8110210408809011, 0x8210220770220420811012022, 0x10420440ee0440841022024044,
  0x20840881dc0881082044048088, 0x41081103b81102104088090110, 0x82102207702204208110120220,
  0x10420440ee04408410220240440, 0x840881dc08810820440480881, 0x1081103b811021040880901102,
  0x21022077022042081101202204, 0x420440ee044084102202404408, 0x840881dc088108204404808810,
  0x1081103b8110210408809011020, 0x10220770220420811012022041, 0x20440ee0440841022024044082,
  0x40881dc0881082044048088104, 0x81103b81102104088090110208, 0x102207702204208110120220410,
  0x440ee04408410220240440821, 0x881dc08810820440480881042, 0x1103b811021040880901102084,
  0x22077022042081101202204108, 0x440ee044084102202404408210, 0x881dc088108204404808810420,
  0x1103b8110210408809011020840, 0x20770220420811012022041081, 0x40ee0440841022024044082102,
  0x81dc0881082044048088104204, 0x103b81102104088090110208408, 0x7702204208110120220410811,
  0xee04408410220240440821022, 0x1dc08810820440480881042044, 0x3b811021040880901102084088,
  0x77022042081101202204108110, 0xee044084102202404408210220, 0x1dc088108204404808810420440,
  0x1b8110210408809011020840881, 0x170220420811012022041081103, 0xe0440841022024044082102207
]

private def rows5 : Array ℕ := #[
  0x1e088108204404808810420441e, 0x1c110210408809011020840883d, 0x18220420811012022041081107b,
  0x1044084102202404408210220f7, 0x88108204404808810420441ef, 0x110210408809011020840883de,
  0x220420811012022041081107bc, 0x44084102202404408210220f78, 0x88108204404808810420441ef0,
  0x110210408809011020840883de0, 0x20420811012022041081107bc1, 0x4084102202404408210220f782,
  0x8108204404808810420441ef04, 0x10210408809011020840883de08, 0x420811012022041081107bc11,
  0x84102202404408210220f7822, 0x108204404808810420441ef044, 0x210408809011020840883de088,
  0x420811012022041081107bc110, 0x84102202404408210220f78220, 0x108204404808810420441ef0440,
  0x10408809011020840883de0881, 0x20811012022041081107bc1102, 0x4102202404408210220f782204,
  0x8204404808810420441ef04408, 0x10408809011020840883de08810, 0x811012022041081107bc11021,
  0x102202404408210220f7822042, 0x204404808810420441ef044084, 0x408809011020840883de088108,
  0x811012022041081107bc110210, 0x102202404408210220f78220420, 0x4404808810420441ef0440841,
  0x8809011020840883de0881082, 0x11012022041081107bc1102104, 0x2202404408210220f782204208,
  0x4404808810420441ef04408410, 0x8809011020840883de08810820, 0x11012022041081107bc11021040,
  0x202404408210220f7822042081, 0x404808810420441ef044084102, 0x809011020840883de088108204,
  0x1012022041081107bc110210408, 0x2404408210220f78220420811, 0x4808810420441ef0440841022,
  0x9011020840883de0881082044, 0x12022041081107bc1102104088, 0x2404408210220f782204208110,
  0x4808810420441ef04408410220, 0x9011020840883de08810820440, 0x12022041081107bc11021040880,
  0x404408210220f7822042081101, 0x808810420441ef044084102202, 0x1011020840883de088108204404,
  0x22041081107bc110210408809, 0x4408210220f78220420811012, 0x8810420441ef0440841022024,
  0x11020840883de0881082044048, 0x22041081107bc1102104088090, 0x4408210220f782204208110120,
  0x8810420441ef04408410220240, 0x11020840883de08810820440480, 0x2041081107bc11021040880901,
  0x408210220f7822042081101202, 0x810420441ef044084102202404, 0x1020840883de088108204404808,
  0x41081107bc110210408809011, 0x8210220f78220420811012022, 0x10420441ef0440841022024044,
  0x20840883de0881082044048088, 0x41081107bc1102104088090110, 0x8210220f782204208110120220,
  0x10420441ef04408410220240440, 0x840883de08810820440480881, 0x1081107bc11021040880901102,
  0x210220f7822042081101202204, 0x420441ef044084102202404408, 0x840883de088108204404808810,
  0x1081107bc110210408809011020, 0x10220f78220420811012022041, 0x20441ef0440841022024044082,
  0x40883de0881082044048088104, 0x81107bc1102104088090110208, 0x10220f782204208110120220410,
  0x441ef04408410220240440821, 0x883de08810820440480881042, 0x1107bc11021040880901102084,
  0x220f7822042081101202204108, 0x441ef044084102202404408210, 0x883de088108204404808810420,
  0x1107bc110210408809011020840, 0x20f78220420811012022041081, 0x41ef0440841022024044082102,
  0x83de0881082044048088104204, 0x107bc1102104088090110208408, 0xf782204208110120220410811,
  0x1ef04408410220240440821022, 0x3de08810820440480881042044, 0x7bc11021040880901102084088,
  0xf7822042081101202204108110, 0x1ef044084102202404408210220, 0x1de088108204404808810420441,
  0x1bc110210408809011020840883, 0x178220420811012022041081107, 0xf044084102202404408210220f
]

private def R2 (v : ℕ) : ℕ := rows2[v]?.getD 0
private def R3 (v : ℕ) : ℕ := rows3[v]?.getD 0
private def R4 (v : ℕ) : ℕ := rows4[v]?.getD 0
private def R5 (v : ℕ) : ℕ := rows5[v]?.getD 0

private def t2 (i j : Fin 105) : Bool := (R2 i.val).testBit j.val

private def sub105 (a b : ℕ) : ℕ := (a + 105 - b) % 105
private def add105 (a b : ℕ) : ℕ := (a + b) % 105

private lemma sub105_lt (a b : ℕ) : sub105 a b < 105 := Nat.mod_lt _ (by omega)

private lemma add105_sub105 (a d : ℕ) (ha : a < 105) (hd : d < 105) :
    add105 (sub105 a d) d = a := by
  unfold add105 sub105; omega

private lemma sub105_sub105 (a b d : ℕ) (ha : a < 105) (hb : b < 105) (hd : d < 105) :
    sub105 (sub105 a d) (sub105 b d) = sub105 a b := by
  unfold sub105
  by_cases had : d ≤ a <;> by_cases hbd : d ≤ b
  · have h1 : (a + 105 - d) % 105 = a - d := by omega
    have h2 : (b + 105 - d) % 105 = b - d := by omega
    rw [h1, h2]; congr 1; omega
  · have h1 : (a + 105 - d) % 105 = a - d := by omega
    have h2 : (b + 105 - d) % 105 = b + 105 - d := by omega
    rw [h1, h2]; omega
  · have h1 : (a + 105 - d) % 105 = a + 105 - d := by omega
    have h2 : (b + 105 - d) % 105 = b - d := by omega
    rw [h1, h2]; omega
  · have h1 : (a + 105 - d) % 105 = a + 105 - d := by omega
    have h2 : (b + 105 - d) % 105 = b + 105 - d := by omega
    rw [h1, h2]; congr 1; omega

private lemma sub105_self (a : ℕ) (_ha : a < 105) : sub105 a a = 0 := by
  unfold sub105; omega

private def cdist (a b : Fin 105) : ℕ := min (sub105 a.val b.val) (sub105 b.val a.val)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t2_eq_cayley : ∀ a b : Fin 105, t2 a b = S_mask.testBit (sub105 a.val b.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R2_symm : ∀ a b : Fin 105, (R2 a.val).testBit b.val = (R2 b.val).testBit a.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_symm : ∀ a b : Fin 105, (R3 a.val).testBit b.val = (R3 b.val).testBit a.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_symm : ∀ a b : Fin 105, (R4 a.val).testBit b.val = (R4 b.val).testBit a.val := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R5_symm : ∀ a b : Fin 105, (R5 a.val).testBit b.val = (R5 b.val).testBit a.val := by
  decide +kernel

private lemma R2_irrefl : ∀ a : Fin 105, (R2 a.val).testBit a.val = false := by decide +kernel
private lemma R3_irrefl : ∀ a : Fin 105, (R3 a.val).testBit a.val = false := by decide +kernel
private lemma R4_irrefl : ∀ a : Fin 105, (R4 a.val).testBit a.val = false := by decide +kernel
private lemma R5_irrefl : ∀ a : Fin 105, (R5 a.val).testBit a.val = false := by decide +kernel

private def G : SimpleGraph (Fin 105) where
  Adj i j := t2 i j = true
  symm := ⟨fun i j h => by simpa [t2, R2_symm i j] using h⟩
  loopless := ⟨fun i h => by simp [t2, R2_irrefl i] at h⟩

private def shift (d x : Fin 105) : Fin 105 := ⟨sub105 x.val d.val, sub105_lt _ _⟩

private lemma shift_inj (d : Fin 105) : Function.Injective (shift d) := by
  intro x y h
  have hv : sub105 x.val d.val = sub105 y.val d.val := congrArg Fin.val h
  have := congrArg (fun z => add105 z d.val) hv
  rw [add105_sub105 x.val d.val x.isLt d.isLt, add105_sub105 y.val d.val y.isLt d.isLt] at this
  exact Fin.ext this

private lemma shift_adj (d a b : Fin 105) : t2 (shift d a) (shift d b) = t2 a b := by
  rw [t2_eq_cayley, t2_eq_cayley]
  simp only [shift, sub105_sub105 a.val b.val d.val a.isLt b.isLt d.isLt]

private lemma shift_cdist (d a b : Fin 105) : cdist (shift d a) (shift d b) = cdist a b := by
  simp only [cdist, shift, sub105_sub105 a.val b.val d.val a.isLt b.isLt d.isLt,
    sub105_sub105 b.val a.val d.val b.isLt a.isLt d.isLt]

private lemma edge_zero_disjoint : ∀ b : Fin 105, t2 0 b = true → (R2 0 &&& R2 b.val) = 0 := by
  decide +kernel

private lemma triangle_free : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  let b' := shift a b
  let c' := shift a c
  have h0b : t2 0 b' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub105_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hab
  have h0c : t2 0 c' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub105_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hac
  have hbc' : t2 b' c' = true := by rw [shift_adj]; exact hbc
  have hz := congrArg (fun m : ℕ => m.testBit c'.val) (edge_zero_disjoint b' h0b)
  change (R2 0).testBit c'.val = true at h0c
  change (R2 b'.val).testBit c'.val = true at hbc'
  simp [Nat.testBit_and, h0c, hbc'] at hz

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_imp : ∀ a b : Fin 105,
    (R3 a.val).testBit b.val = true → t2 a b = true ∨ (a ≠ b ∧ cdist a b < 3) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_imp : ∀ a b : Fin 105,
    (R4 a.val).testBit b.val = true → t2 a b = true ∨ (a ≠ b ∧ cdist a b < 4) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R5_imp : ∀ a b : Fin 105,
    (R5 a.val).testBit b.val = true → t2 a b = true ∨ (a ≠ b ∧ cdist a b < 5) := by
  decide +kernel

private def invG (g : ℕ) (x : Fin 105) : Fin 105 := ⟨sub105 g x.val, sub105_lt _ _⟩

private lemma invG_invol (g : ℕ) (hg : g < 105) (x : Fin 105) :
    invG g (invG g x) = x := by
  apply Fin.ext; simp only [invG, sub105]; omega

private lemma invG_inj (g : ℕ) (hg : g < 105) : Function.Injective (invG g) :=
  fun _ _ h => by have := congrArg (invG g) h; rwa [invG_invol g hg, invG_invol g hg] at this

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R2_inv2 : ∀ a b : Fin 105,
    (R2 (invG 2 a).val).testBit (invG 2 b).val = (R2 a.val).testBit b.val := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R3_inv3 : ∀ a b : Fin 105,
    (R3 (invG 3 a).val).testBit (invG 3 b).val = (R3 a.val).testBit b.val := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R4_inv4 : ∀ a b : Fin 105,
    (R4 (invG 4 a).val).testBit (invG 4 b).val = (R4 a.val).testBit b.val := by decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma R5_inv5 : ∀ a b : Fin 105,
    (R5 (invG 5 a).val).testBit (invG 5 b).val = (R5 a.val).testBit b.val := by decide +kernel

private lemma adj_of_one : t2 0 ⟨1, by omega⟩ = true := by decide

/- Generic pure-kernel certificate verifier parameterized by a symmetric loopless row oracle `R`. -/

private def IndepR (R : ℕ → ℕ) (s : Finset (Fin 105)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (R x.val).testBit y.val = false

private def P (R : ℕ → ℕ) (m k : ℕ) : Prop :=
  ∀ s : Finset (Fin 105), (∀ x ∈ s, m.testBit x.val = true) → IndepR R s → s.card < k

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

private lemma indepR_mono {R : ℕ → ℕ} {s s' : Finset (Fin 105)} (hsub : s' ⊆ s)
    (h : IndepR R s) : IndepR R s' :=
  fun x hx y hy hne => h x (hsub hx) y (hsub hy) hne

private lemma card_le_erase_add_one {s : Finset (Fin 105)} {a : Fin 105} :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]; omega

private lemma erase_val (s : Finset (Fin 105)) (v : ℕ) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ v := by
  by_cases hv : v < 105
  · refine ⟨s.erase ⟨v, hv⟩, Finset.erase_subset _ _, card_le_erase_add_one, fun x hx h => ?_⟩
    exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
  · exact ⟨s, subset_rfl, by omega, fun x _ h => hv (h ▸ x.isLt)⟩

private lemma pair_erase {R : ℕ → ℕ}
    (s : Finset (Fin 105)) (a b : ℕ) (hind : IndepR R s) (hab : (R a).testBit b = true) :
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
    (s : Finset (Fin 105)) (a b c : ℕ) (hind : IndepR R s)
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
    (s : Finset (Fin 105)) (a b c d : ℕ) (hind : IndepR R s)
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
    (s : Finset (Fin 105)) (a b c d e : ℕ) (hind : IndepR R s)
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
  (decide (u < 105)) && m.testBit u && (R u).testBit v &&
    (let nu := m &&& R u
     nu == (nu &&& (R v ||| 2 ^ v)))

private lemma P_dom {R : ℕ → ℕ} (hsym : ∀ a b : Fin 105, (R a.val).testBit b.val = (R b.val).testBit a.val)
    (hirr : ∀ a : Fin 105, (R a.val).testBit a.val = false)
    (m u v k : ℕ) (hd : domB R m u v = true) (hch : P R (clrBit m v) k) : P R m k := by
  simp only [domB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨⟨⟨hu105, hmu⟩, huv⟩, hsub_nu⟩ := hd
  intro s hs hind
  by_cases hv : ∃ w ∈ s, w.val = v
  · obtain ⟨w, hw, hwv⟩ := hv
    let u' : Fin 105 := ⟨u, hu105⟩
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
    (hi : P R (clrv R m v) (k + 1)) (s : Finset (Fin 105))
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
    (hsym : ∀ a b : Fin 105, (R a.val).testBit b.val = (R b.val).testBit a.val)
    (hirr : ∀ a : Fin 105, (R a.val).testBit a.val = false)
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
private lemma P_sym_step {R : ℕ → ℕ} {g : ℕ} (hg : g < 105)
    (hinvR : ∀ a b : Fin 105, (R (invG g a).val).testBit (invG g b).val = (R a.val).testBit b.val)
    (m v k : ℕ) (hv : v < 105)
    (hinvM : ∀ x : Fin 105, m.testBit (invG g x).val = m.testBit x.val)
    (hin : P R (clrv R m v) k)
    (hout : P R (rem2 m v (invG g ⟨v, hv⟩).val) (k + 1)) : P R m (k + 1) := by
  intro s hs hind
  let v' : Fin 105 := ⟨v, hv⟩
  let iv' : Fin 105 := invG g v'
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


/- Certificates for minimum cyclic gap `g = 2` (`cap = 16`, 11 spine steps). -/

private def cert_g2_0 : Cert :=
  .B 102 (.F 13 27 52 (.F 42 74 85 (.F 80 90 94 (.F 58 57 72 (.B 61 (.C [(8,9,30,20,99)]
  [(17,83),(24,38),(25,46),(33,65),(49,50),(55,69),(77,98)]) (.F 22 8 65 (.B 60 (.D 49 35 (.S1 49 0 (.M
  [(20,30),(24,25),(33,87),(47,98),(38,77),(55,69),(82,83)]))) (.C
  [(83,17,49,50,82),(24,25,87,77,38),(33,47,46,20,99)] [(9,35),(30,69),(55,98)])) (.M
  [(17,38),(20,30),(24,25),(35,49),(46,60),(50,82),(69,83),(77,98)]))) (.C [(20,30,9,8,99)]
  [(17,38),(22,65),(24,50),(35,49),(55,69),(77,87),(60,61)])) (.S1 38 77 (.F 30 9 20 (.C
  [(49,35,61,60,50),(22,8,87,33,65)] [(25,46),(57,83),(72,82),(98,99)]) (.S1 49 50 (.D 83 57 (.S1 83 0 (.M
  [(22,61),(25,87),(33,65),(72,98)]))))))) (.C
  [(9,30,69,83,82),(22,61,47,33,65),(49,17,38,24,50),(57,25,98,72,58)] [(55,94),(80,90),(77,87)])) (.S1 30
  69 (.F 49 35 50 (.F 24 25 90 (.S1 80 94 (.F 58 57 72 (.D 83 82 (.S1 83 0 (.F 74 8 60 (.F 22 61 65 (.C
  [(99,33,47,46,85)] [(55,87),(77,98)]) (.S1 46 85 (.S1 77 98 (.E)))) (.S1 33 65 (.S1 55 98 (.E)))))) (.S1
  77 87 (.S1 55 65 (.S1 85 99 (.M [(8,22),(60,61)])))))) (.D 94 55 (.S1 77 0 (.D 83 82 (.D 72 33 (.D 65 22
  (.D 61 60 (.D 74 8 (.S1 61 0 (.S1 65 0 (.S1 72 0 (.S1 74 0 (.S1 83 0 (.S1 85 99 (.E))))))))))))))) (.D 83
  57 (.S1 83 0 (.C [(98,47,8,87,55),(46,72,33,99,85)] [(22,65),(58,90),(80,94)])))))) (.B 8 (.F 13 27 52
  (.F 30 20 69 (.F 42 63 85 (.F 88 49 98 (.F 94 55 80 (.F 65 11 33 (.C
  [(101,17,38,24,50),(60,46,25,35,61),(72,58,57,83,82)] [(36,90),(76,77)]) (.S1 24 38 (.M
  [(17,60),(35,101),(36,46),(57,58),(61,82)]))) (.S1 33 72 (.D 58 57 (.S1 58 0 (.C
  [(77,11,25,24,38),(17,60,50,82,83)] [(35,61),(36,46)]))))) (.D 38 24 (.S1 38 0 (.S1 46 60 (.S1 61 82 (.D
  83 57 (.D 94 80 (.D 101 58 (.S1 83 0 (.S1 94 0 (.S1 101 0 (.M [(11,65),(33,76)])))))))))))) (.D 38 17
  (.S1 38 0 (.S1 88 98 (.F 60 50 61 (.F 82 72 83 (.C [(33,65,11,25,76),(35,36,57,58,101)]
  [(55,94),(80,90)]) (.C [(101,35,36,90,80)] [(11,65),(25,76),(55,94)])) (.S1 25 57 (.S1 83 0 (.M
  [(33,65),(55,94),(58,72),(80,90)])))))))) (.S1 42 85 (.S1 80 94 (.C
  [(58,57,25,98,72),(24,38,17,49,50),(11,65,33,76,77)] [(35,36),(60,61)])))) (.S1 30 69 (.D 85 46 (.S1 85 0
  (.F 60 50 61 (.F 82 72 83 (.F 33 65 76 (.F 55 94 98 (.D 88 49 (.S1 88 0 (.C
  [(63,24,25,11,77),(35,36,57,58,101)] [(80,90)]))) (.S1 11 90 (.S1 24 63 (.D 49 35 (.S1 49 0 (.S1 57 58
  (.E))))))) (.S1 24 63 (.D 94 80 (.S1 94 0 (.M [(35,101),(36,98),(49,88),(57,58)]))))) (.D 88 49 (.S1 88 0
  (.F 36 35 90 (.D 101 80 (.D 94 55 (.D 65 11 (.S1 65 0 (.S1 94 0 (.S1 101 0 (.C [(76,25,24,63,77)]
  []))))))) (.D 65 55 (.E)))))) (.D 83 57 (.S1 25 98 (.S1 63 77 (.S1 83 0 (.S1 88 0 (.M
  [(33,65),(55,94),(58,72),(80,90)]))))))))))) (.B 50 (.F 94 55 80 (.F 65 22 33 (.B 20 (.S1 42 85 (.D 103
  77 (.S1 103 0 (.C [(9,35,25,87,88),(13,27,17,38,92)] [(47,61),(57,83),(58,90),(72,98),(69,70)])))) (.F 99
  85 98 (.F 72 46 58 (.B 9 (.S1 42 74 (.D 103 77 (.S1 103 0 (.M
  [(13,27),(17,83),(38,92),(25,57),(47,90),(61,87),(69,70)])))) (.F 63 42 77 (.F 74 35 88 (.C
  [(90,17,27,70,69)] [(13,52),(25,87),(57,83),(30,103),(47,61),(38,92)]) (.M
  [(13,92),(27,70),(17,38),(30,69),(47,90),(57,83),(52,103)])) (.S1 88 0 (.M
  [(13,92),(27,70),(17,83),(25,57),(35,61),(30,69),(47,90)])))) (.C
  [(61,35,9,88,87),(63,42,52,38,77),(17,27,70,69,83)] [(13,92),(30,103)])) (.D 63 9 (.D 74 35 (.S1 61 87
  (.S1 63 0 (.S1 74 0 (.M [(13,92),(27,70),(17,38),(30,69),(52,103),(57,83),(58,90)])))))))) (.F 58 57 90
  (.F 83 17 69 (.C [(103,30,9,63,77)] [(13,92),(27,70),(20,46),(25,98),(35,74),(38,52),(42,85)]) (.D 92 13
  (.S1 92 0 (.M [(9,35),(20,74),(46,85),(25,98),(42,52),(63,77)])))) (.D 98 77 (.S1 98 0 (.M
  [(9,63),(30,103),(13,92),(27,70),(20,46),(35,74),(38,52),(42,85)]))))) (.F 22 61 88 (.F 27 13 17 (.D 83
  57 (.S1 58 72 (.S1 83 0 (.C [(25,35,74,20,46),(92,30,9,52,38)] [(33,47),(42,63),(77,103),(85,99)])))) (.M
  [(9,30),(20,74),(46,72),(25,35),(33,47),(42,63),(57,58),(77,103),(85,99)])) (.C [(103,30,20,63,77)]
  [(13,27),(17,83),(38,92),(25,46),(33,72),(42,52),(57,58),(85,99)]))) (.B 61 (.F 94 55 80 (.F 65 11 33 (.B
  38 (.S1 13 27 (.C [(101,58,57,83,69),(72,46,20,99,98),(30,9,63,49,103)]
  [(25,76),(36,90),(42,85),(74,88)])) (.B 63 (.S1 74 88 (.C [(52,13,92,30,103),(27,17,83,69,70)]
  [(25,46),(36,57),(58,101),(72,98),(76,90),(85,99)])) (.B 90 (.D 83 57 (.S1 83 0 (.S1 101 0 (.F 25 46 98
  (.S1 72 0 (.S1 77 103 (.C [(27,13,92,49,70),(30,9,88,74,20)] [(42,52),(85,99)]))) (.D 74 42 (.S1 74 0 (.M
  [(9,30),(13,27),(49,70),(52,103)]))))))) (.F 24 25 103 (.S1 76 77 (.B 20 (.S1 9 88 (.S1 42 85 (.M
  [(13,27),(17,83),(49,92),(36,57),(58,101),(72,98),(69,70)]))) (.F 74 42 88 (.F 9 30 52 (.F 13 27 92 (.M
  [(17,49),(36,46),(57,83),(58,101),(69,70),(72,98),(85,99)]) (.M
  [(36,46),(57,58),(69,83),(72,98),(85,99)])) (.M
  [(17,27),(36,46),(49,70),(57,83),(58,101),(72,98),(85,99)])) (.S1 99 0 (.M
  [(13,92),(27,70),(17,83),(30,69),(36,57),(46,72),(58,101)]))))) (.S1 9 88 (.D 92 13 (.S1 36 0 (.D 72 58
  (.S1 72 0 (.S1 92 0 (.M [(17,101),(27,70),(20,74),(42,85),(69,83)]))))))))))) (.F 58 57 101 (.C
  [(92,13,27,17,38),(24,63,9,30,103),(52,20,46,85,42)] [(36,98),(49,70),(69,83),(74,88)]) (.D 98 88 (.S1 98
  0 (.C [(103,24,38,70,49)] [(9,63),(30,92),(13,27),(20,74),(46,85),(42,52)]))))) (.F 11 25 77 (.F 27 13 17
  (.D 83 57 (.S1 36 46 (.S1 58 72 (.S1 33 99 (.D 85 42 (.S1 83 0 (.S1 85 0 (.C
  [(74,20,30,9,88),(52,38,92,49,103)] [(24,63)])))))))) (.M
  [(9,88),(20,30),(24,63),(33,72),(36,46),(57,58),(42,74),(85,99)])) (.D 83 17 (.D 27 13 (.S1 27 0 (.S1 36
  0 (.S1 58 72 (.S1 33 99 (.D 85 42 (.S1 83 0 (.S1 85 0 (.M [(9,30),(20,52),(49,92),(74,88)]))))))))))))
  (.B 98 (.F 11 65 90 (.F 22 76 101 (.S1 33 87 (.D 58 57 (.S1 58 0 (.F 85 42 46 (.F 94 40 80 (.F 18 17 69
  (.F 27 13 70 (.F 29 30 83 (.B 9 (.S1 20 74 (.M [(24,38),(49,92)])) (.F 35 49 74 (.C [(63,20,52,38,24)]
  [(60,92),(82,103)]) (.S1 24 38 (.E)))) (.D 52 38 (.S1 24 63 (.D 49 35 (.S1 49 0 (.S1 52 0 (.S1 60 74
  (.E)))))))) (.C [(82,9,30,29,83)] [(20,63),(24,103),(35,74)])) (.S1 29 0 (.C [(74,20,52,9,35)]
  [(13,92),(24,63),(82,103)]))) (.S1 69 0 (.F 27 13 17 (.B 9 (.S1 20 74 (.M [(24,38),(49,92)])) (.F 35 49
  74 (.C [(63,20,52,38,24)] [(60,92),(82,103)]) (.S1 24 38 (.E)))) (.M
  [(9,82),(35,74),(20,63),(24,103)])))) (.F 13 27 92 (.F 24 38 103 (.F 35 9 49 (.S1 82 83 (.S1 17 18 (.C
  [(80,29,30,40,94)] [(69,70)]))) (.M [(18,69),(29,80),(40,83)])) (.S1 9 35 (.M
  [(18,69),(29,80),(40,83)]))) (.S1 9 35 (.S1 24 103 (.M [(18,69),(29,80),(40,83)])))))))) (.S1 18 57 (.D
  94 40 (.S1 94 0 (.F 27 13 70 (.C [(29,30,9,82,83),(85,42,52,20,46)] [(24,103),(38,92),(49,63),(60,74)])
  (.M [(9,30),(20,46),(24,63),(29,83),(42,74),(82,103)])))))) (.S1 18 57 (.D 94 40 (.S1 87 101 (.S1 94 0
  (.C [(103,30,9,35,49),(27,13,52,38,70),(63,20,46,85,42)] [(29,83),(60,74),(82,92)])))))) (.B 17 (.F 13 52
  92 (.F 58 57 72 (.F 40 30 94 (.F 29 55 80 (.S1 69 70 (.F 47 33 46 (.F 65 11 22 (.F 36 35 87 (.F 25 24 76
  (.C [(99,20,63,42,85)] [(9,82),(74,88),(77,103)]) (.M [(9,82),(20,99),(74,88),(42,85)])) (.S1 76 0 (.M
  [(20,99),(24,63),(42,85),(82,103)]))) (.S1 87 0 (.C [(82,9,35,74,20)] [(24,103),(42,63),(85,99)]))) (.S1
  11 77 (.S1 22 88 (.M [(9,35),(24,63),(42,74),(82,103)]))))) (.C [(11,25,24,63,77),(22,36,35,9,88)]
  [(20,46),(33,47),(42,74),(82,103),(85,99)])) (.S1 70 0 (.S1 82 0 (.F 24 25 63 (.C
  [(11,65,22,76,77),(35,36,87,88,74)] [(33,99),(42,85),(46,47)]) (.D 36 22 (.D 47 33 (.S1 36 0 (.S1 47 0
  (.S1 65 0 (.S1 74 88 (.E))))))))))) (.C [(99,20,63,42,85)]
  [(9,88),(30,69),(11,65),(22,76),(24,103),(35,74),(55,94),(70,80),(77,87)])) (.F 24 25 63 (.C
  [(99,33,47,46,85),(11,65,22,76,77),(35,36,87,88,74)] [(29,55),(40,72),(57,58),(69,70),(80,94)]) (.D 36 22
  (.D 47 33 (.S1 36 0 (.S1 47 0 (.D 65 55 (.S1 58 72 (.S1 29 80 (.S1 40 94 (.S1 65 0 (.S1 69 70 (.S1 74 88
  (.E)))))))))))))) (.F 27 13 70 (.B 46 (.D 99 33 (.S1 99 0 (.B 69 (.S1 29 80 (.S1 40 94 (.S1 57 58 (.F 11
  65 77 (.D 76 22 (.S1 76 0 (.S1 87 88 (.C [(74,35,9,52,42),(38,24,63,49,92)] [(82,103)])))) (.S1 24 0 (.M
  [(9,35),(42,52),(49,88),(82,92)])))))) (.F 18 57 80 (.F 58 90 101 (.F 11 65 77 (.F 22 76 88 (.D 87 55 (.D
  94 40 (.S1 87 0 (.S1 94 0 (.F 29 30 83 (.C [(74,35,9,52,42),(38,24,63,49,92)] [(82,103)]) (.M
  [(24,38),(35,74),(49,63),(42,52)])))))) (.S1 35 0 (.D 94 40 (.S1 94 0 (.F 29 30 83 (.M
  [(24,38),(42,63),(52,103),(82,92)]) (.M [(24,38),(42,52)])))))) (.S1 24 0 (.D 94 40 (.S1 94 0 (.M
  [(9,30),(29,83),(35,49),(42,52),(74,88),(82,92)]))))) (.D 65 55 (.D 94 40 (.S1 65 0 (.S1 94 0 (.C
  [(74,42,52,9,88)] [(29,30),(38,92),(77,103),(49,63),(82,83)])))))) (.D 40 30 (.S1 40 0 (.F 11 65 77 (.C
  [(103,24,38,92,49),(22,76,55,87,88)] [(9,63),(35,74),(42,52)]) (.S1 24 0 (.M
  [(9,35),(42,52),(49,88),(82,92)]))))))))) (.F 85 42 99 (.B 90 (.S1 7 33 (.F 18 57 72 (.F 25 35 87 (.D 101
  22 (.D 65 55 (.D 94 40 (.S1 65 0 (.S1 94 0 (.S1 101 0 (.F 29 30 83 (.B 9 (.S1 20 74 (.M
  [(38,77),(49,92)])) (.F 88 49 74 (.C [(63,20,52,38,77)] [(60,92),(82,103)]) (.D 52 38 (.E)))) (.D 52 38
  (.S1 52 0 (.S1 60 74 (.D 88 49 (.S1 63 77 (.E))))))))))))) (.D 63 20 (.S1 22 65 (.D 94 40 (.S1 63 0 (.S1
  94 0 (.M [(29,30),(38,52),(60,92),(82,83)]))))))) (.D 94 55 (.D 65 22 (.S1 65 0 (.S1 94 0 (.C
  [(101,35,9,88,87),(74,20,30,92,60)] [(38,52),(49,63),(77,103)]))))))) (.B 87 (.S1 11 65 (.S1 22 76 (.S1
  47 57 (.F 58 7 72 (.F 18 69 80 (.D 94 40 (.S1 94 0 (.F 29 30 83 (.B 9 (.S1 20 74 (.M [(24,38),(49,92)]))
  (.F 35 49 74 (.C [(63,20,52,38,24)] [(60,92),(82,103)]) (.S1 24 38 (.E)))) (.D 52 38 (.S1 24 63 (.D 49 35
  (.S1 49 0 (.S1 52 0 (.S1 60 74 (.E)))))))))) (.S1 40 0 (.B 9 (.S1 20 74 (.M [(24,38),(49,92)])) (.F 35 49
  74 (.C [(63,20,52,38,24)] [(60,92),(82,103)]) (.S1 24 38 (.E)))))) (.S1 83 0 (.S1 94 0 (.B 9 (.S1 20 74
  (.M [(24,38),(49,92)])) (.F 35 49 74 (.C [(63,20,30,103,24)] [(38,52),(60,92)]) (.S1 24 38 (.E))))))))))
  (.B 30 (.D 52 38 (.S1 52 0 (.S1 60 74 (.F 24 25 63 (.F 11 65 77 (.C
  [(88,22,36,35,49),(82,72,18,57,83),(47,33,7,58,101)] [(55,76),(80,94)]) (.D 88 49 (.D 94 80 (.S1 7 58
  (.S1 88 0 (.S1 94 0 (.C [(83,57,18,72,82)] [(35,36),(47,101)]))))))) (.D 36 22 (.S1 36 0 (.D 83 82 (.S1
  83 0 (.S1 88 0 (.C [(58,7,33,47,101)] [(18,72),(55,65),(80,94)])))))))))) (.B 82 (.D 52 38 (.S1 40 94
  (.S1 52 0 (.S1 60 74 (.F 24 25 63 (.F 11 65 77 (.F 29 55 80 (.C [(18,57,47,101,69),(35,36,22,88,49)]
  [(7,58),(33,76)]) (.S1 33 47 (.D 58 57 (.S1 58 0 (.M [(22,36),(35,49)]))))) (.S1 29 80 (.D 88 49 (.S1 88
  0 (.C [(69,7,58,57,18)] [(35,36),(47,101)]))))) (.D 36 22 (.S1 36 0 (.S1 88 0 (.F 18 69 80 (.S1 29 55 (.D
  65 33 (.S1 7 58 (.S1 47 101 (.E))))) (.D 47 33 (.E))))))))))) (.B 35 (.D 88 22 (.S1 88 0 (.F 11 65 77 (.F
  20 52 63 (.C [(76,33,7,69,55),(103,24,38,92,60)] [(18,80),(29,83),(40,94),(58,72),(47,57)]) (.S1 60 92
  (.C [(76,33,7,69,55)] [(18,80),(29,83),(40,94),(58,72),(47,57)]))) (.S1 20 52 (.S1 24 0 (.S1 47 57 (.S1
  60 92 (.M [(7,58),(18,69),(29,72),(40,83),(80,94)])))))))) (.F 36 22 57 (.F 47 33 101 (.F 58 7 72 (.F 18
  69 80 (.F 29 55 83 (.D 65 11 (.S1 40 94 (.S1 65 0 (.F 25 24 76 (.B 9 (.S1 20 74 (.M [(38,77),(49,92)]))
  (.C [(103,49,63,20,52)] [(38,77),(60,92),(74,88)])) (.M [(9,52),(20,74),(49,88),(60,92)]))))) (.C
  [(92,38,24,63,49)] [(9,88),(11,25),(20,52),(60,74),(77,103)])) (.D 65 11 (.S1 40 0 (.S1 65 0 (.F 25 24 76
  (.B 9 (.S1 20 74 (.M [(38,77),(49,92)])) (.C [(103,49,63,20,52)] [(38,77),(60,92),(74,88)])) (.M
  [(9,52),(20,74),(49,88),(60,92)])))))) (.D 94 55 (.D 65 11 (.S1 65 0 (.S1 83 0 (.S1 94 0 (.F 25 24 76 (.B
  9 (.S1 20 74 (.M [(38,77),(49,92)])) (.C [(103,49,63,20,52)] [(38,77),(60,92),(74,88)])) (.M
  [(9,52),(20,74),(49,88),(60,92)])))))))) (.S1 18 0 (.C [(94,40,83,29,55),(92,38,24,63,49)]
  [(9,88),(11,25),(20,52),(60,74),(77,103)]))) (.S1 11 77 (.C [(69,7,80,29,55)]
  [(9,52),(20,63),(24,38),(33,72),(40,94),(49,92),(60,74)])))))))) (.B 90 (.S1 7 0 (.C
  [(94,40,30,29,55),(18,57,83,82,72),(9,35,25,87,88),(38,77,103,49,92)] [(22,65)])) (.F 47 57 101 (.F 58 7
  72 (.F 18 69 80 (.F 94 40 55 (.F 29 30 83 (.F 65 11 22 (.C [(36,35,9,88,87),(25,24,38,77,76)]
  [(49,92),(82,103)]) (.S1 87 0 (.M [(9,35),(24,38),(49,92),(82,103)]))) (.C [(65,11,25,76,22)]
  [(24,38),(35,36),(49,88),(77,87)])) (.M [(9,35),(11,25),(22,36),(24,38),(49,88),(77,103),(82,92)])) (.S1
  40 0 (.F 65 11 22 (.C [(36,35,9,88,87),(25,24,38,77,76)] [(49,92),(82,103)]) (.S1 87 0 (.M
  [(9,35),(24,38),(49,92),(82,103)]))))) (.D 94 55 (.S1 83 0 (.S1 94 0 (.F 65 11 22 (.C
  [(36,35,9,88,87),(25,24,38,77,76)] [(30,92),(49,103)]) (.S1 87 0 (.M
  [(9,30),(24,103),(38,92),(35,49)]))))))) (.S1 7 0 (.M
  [(9,30),(11,65),(24,38),(29,72),(55,76),(40,94),(49,88),(77,103),(82,92)])))))) (.F 18 57 72 (.F 94 40 55
  (.F 29 30 83 (.B 87 (.C [(7,46,47,90,58),(24,63,9,82,103)] [(11,65),(20,99),(22,76),(42,85),(35,74)]) (.B
  46 (.D 99 33 (.S1 99 0 (.C [(88,9,35,101,22)] [(11,65),(24,63),(42,74),(58,90),(76,77),(82,103)]))) (.F 7
  33 58 (.F 47 90 101 (.F 36 22 35 (.D 65 11 (.S1 65 0 (.F 25 24 76 (.C [(99,20,63,42,85)]
  [(9,82),(74,88),(77,103)]) (.M [(9,82),(20,99),(74,88),(42,85)])))) (.S1 11 77 (.M
  [(20,99),(24,63),(42,85),(82,103)]))) (.S1 25 0 (.S1 65 0 (.C [(99,20,63,42,85)]
  [(9,82),(74,88),(77,103)])))) (.D 85 42 (.S1 85 0 (.M
  [(9,35),(11,25),(20,82),(63,77),(22,36),(24,103),(74,88)])))))) (.F 99 33 85 (.F 7 46 58 (.F 42 63 74 (.C
  [(24,25,35,36,90),(11,65,22,76,77)] [(47,101),(87,88)]) (.M [(11,65),(25,76),(22,36),(47,90),(87,101)]))
  (.S1 24 63 (.S1 35 74 (.S1 42 0 (.C [(88,22,76,77,87)] [(11,65)]))))) (.M
  [(11,77),(25,35),(22,36),(24,63),(74,88),(58,90)]))) (.B 46 (.S1 33 99 (.M
  [(9,35),(11,77),(22,88),(24,63),(42,74),(58,90),(82,103)])) (.C
  [(88,9,35,36,22),(7,33,47,90,58),(11,25,24,63,77),(42,74,20,99,85)] [(82,103)]))) (.S1 7 0 (.D 94 55 (.S1
  94 0 (.C [(65,11,77,76,22),(85,42,63,20,99)] [(9,88),(30,103),(24,90),(35,74),(87,101)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_0 : verify R2 cert_g2_0 0xec55ad3562b696c55a6b562b80 16 = true := by decide +kernel

private def cert_g2_1 : Cert :=
  .B 57 (.F 13 27 52 (.F 42 63 85 (.B 76 (.S1 11 65 (.S1 24 38 (.C [(4,30,69,15,88),(19,20,46,72,98)]
  [(17,60),(35,101),(61,82),(48,49),(80,94)]))) (.B 69 (.S1 80 94 (.C [(24,38,17,49,50)]
  [(4,88),(11,77),(19,20),(33,65),(72,82),(35,61),(44,98),(46,60)])) (.B 50 (.S1 35 61 (.C
  [(88,4,30,44,98)] [(15,77),(17,90),(38,48),(19,20),(33,65),(37,80),(46,72),(55,94)])) (.F 24 38 90 (.F 48
  49 80 (.F 17 60 101 (.S1 35 61 (.F 37 11 88 (.F 15 77 94 (.M
  [(4,30),(19,33),(20,82),(44,98),(46,72),(55,65)]) (.M [(19,20),(30,44),(33,65),(46,72)])) (.D 44 30 (.S1
  44 0 (.S1 55 94 (.M [(19,33),(20,82),(46,72)])))))) (.C [(88,4,30,44,98)]
  [(11,37),(15,77),(19,20),(33,65),(55,94),(72,82)])) (.S1 15 77 (.S1 11 65 (.M
  [(4,30),(19,20),(33,72),(44,98),(46,60),(61,82)])))) (.D 101 35 (.S1 49 88 (.S1 15 94 (.S1 101 0 (.M
  [(4,30),(19,20),(33,72),(44,98),(46,60),(61,82),(55,65)]))))))))) (.F 35 61 101 (.F 38 17 48 (.D 60 50
  (.S1 60 0 (.D 82 72 (.S1 82 0 (.C [(88,4,30,44,98)] [(11,65),(15,69),(33,76),(55,94),(80,90)]))))) (.M
  [(4,30),(11,50),(15,88),(33,65),(44,76),(55,94),(72,82)])) (.S1 38 48 (.M
  [(4,30),(11,65),(15,88),(33,72),(44,98),(76,90),(55,94)])))) (.F 85 19 46 (.C
  [(60,50,49,35,61),(24,63,77,11,90),(80,94,15,69,101),(30,4,55,65,44)] [(33,76),(72,82),(88,98)]) (.C
  [(61,35,49,50,82),(24,63,77,11,90)] [(4,30),(15,88),(69,101),(44,65),(55,76),(80,94)]))) (.B 90 (.F 94 15
  55 (.F 65 33 44 (.F 83 4 82 (.F 96 30 42 (.F 101 35 50 (.F 25 46 98 (.S1 60 61 (.D 72 71 (.S1 72 0 (.F 19
  20 85 (.F 31 52 63 (.F 13 27 67 (.C [(88,37,38,48,49)] [(77,78)]) (.E)) (.S1 27 48 (.E))) (.F 13 27 67
  (.C [(88,37,38,48,49)] [(77,78)]) (.E)))))) (.S1 61 71 (.M [(13,27),(31,52),(37,38),(48,49)]))) (.M
  [(13,52),(27,48),(19,20),(31,85),(37,38),(46,72),(63,77),(88,98)])) (.S1 19 98 (.F 13 27 67 (.C
  [(25,35,61,60,46),(37,38,48,49,88)] [(50,101),(71,72),(77,78)]) (.S1 25 0 (.S1 38 0 (.S1 49 50 (.S1 60 61
  (.S1 71 72 (.E))))))))) (.D 98 19 (.D 101 35 (.D 60 46 (.D 67 13 (.S1 60 0 (.S1 67 0 (.S1 71 85 (.S1 98 0
  (.S1 101 0 (.M [(27,37),(38,48),(42,52),(49,63)]))))))))))) (.F 96 42 82 (.C
  [(101,35,61,60,50),(25,4,77,67,46),(13,27,37,38,52),(20,63,31,85,71)] [(48,49),(78,88)]) (.D 101 35 (.D
  60 46 (.D 25 4 (.S1 25 0 (.S1 60 0 (.S1 71 0 (.S1 101 0 (.M
  [(13,27),(37,38),(48,49),(67,77),(78,88)])))))))))) (.F 33 19 72 (.F 44 30 83 (.F 96 42 82 (.C
  [(101,35,61,60,50),(49,48,27,37,63)] [(13,67),(20,71),(46,78),(31,85),(38,52)]) (.D 101 35 (.D 60 46 (.D
  67 13 (.D 78 27 (.S1 37 38 (.E))))))) (.C [(101,35,61,60,50)]
  [(13,27),(37,38),(42,63),(52,78),(46,67),(48,49),(71,85)])) (.D 83 44 (.S1 83 0 (.C [(101,35,61,60,50)]
  [(13,67),(27,78),(30,96),(31,63),(37,38),(42,52),(48,49)]))))) (.B 37 (.S1 48 49 (.F 13 52 67 (.F 42 85
  96 (.F 94 15 55 (.F 65 33 44 (.F 19 20 98 (.F 30 4 31 (.S1 77 78 (.F 24 25 50 (.F 83 17 82 (.C
  [(71,61,60,6,72),(35,89,46,100,101)] []) (.S1 6 0 (.S1 35 89 (.S1 46 100 (.E))))) (.S1 6 72 (.S1 17 83
  (.E))))) (.C [(89,35,61,60,46)] [(6,72),(24,78),(50,71),(100,101)])) (.S1 4 83 (.D 31 17 (.S1 31 0 (.M
  [(24,78),(50,60),(35,61),(100,101)]))))) (.F 4 25 77 (.C [(24,50,60,46,78),(6,20,71,17,101)]
  [(31,82),(35,89),(61,100)]) (.D 89 50 (.S1 89 0 (.M [(6,20),(17,71),(31,82),(60,61),(100,101)]))))) (.F
  19 20 33 (.F 24 50 78 (.C [(30,31,17,83,44),(71,61,60,6,72),(35,89,46,100,101)] []) (.S1 6 72 (.S1 61 100
  (.M [(17,31),(30,44)])))) (.D 31 17 (.S1 31 0 (.S1 44 83 (.M [(24,78),(50,60),(35,61),(100,101)]))))))
  (.S1 20 0 (.F 33 65 72 (.C [(44,83,4,25,98),(24,50,89,35,78)] [(15,77),(55,94),(60,61),(100,101)]) (.D 83
  4 (.D 94 15 (.S1 77 78 (.S1 83 0 (.S1 94 0 (.C [(89,35,25,24,50)] [(60,61),(100,101)]))))))))) (.D 89 50
  (.S1 89 0 (.F 15 25 94 (.C [(100,61,60,6,101),(85,19,33,72,71)] [(4,30),(17,83),(44,65),(55,98),(82,96)])
  (.F 19 33 85 (.D 65 44 (.S1 30 96 (.S1 65 0 (.M [(6,60),(17,83),(71,72),(61,82),(100,101)])))) (.M
  [(17,60),(30,96),(44,83),(61,82),(100,101)]))))))) (.B 46 (.F 13 27 52 (.F 42 63 96 (.F 24 38 50 (.F 6 49
  101 (.S1 35 61 (.D 71 17 (.S1 71 0 (.F 11 65 77 (.F 31 30 82 (.F 33 19 76 (.F 80 48 94 (.C
  [(69,15,58,4,55)] [(44,83),(88,98)]) (.M [(4,83),(44,98)])) (.M [(4,88),(15,94),(69,83),(48,80)])) (.C
  [(94,15,58,48,80)] [(19,33),(55,76),(88,98)])) (.S1 19 58 (.D 94 80 (.S1 48 69 (.S1 30 31 (.S1 82 83
  (.E)))))))))) (.D 71 61 (.S1 71 0 (.M
  [(4,30),(11,65),(15,77),(19,98),(33,76),(31,82),(44,83),(55,94)])))) (.D 31 30 (.S1 31 0 (.S1 35 61 (.S1
  80 94 (.M [(4,55),(15,58),(19,33),(44,65),(69,83),(88,98)])))))) (.F 6 38 101 (.S1 35 61 (.D 71 50 (.S1
  11 65 (.S1 71 0 (.C [(83,4,55,76,44)] [(15,58),(19,33),(48,69),(80,94),(88,98)]))))) (.S1 11 65 (.S1 61
  71 (.M [(4,83),(55,94),(15,88),(19,33),(44,76)]))))) (.F 24 50 63 (.D 71 61 (.S1 71 0 (.F 11 65 77 (.C
  [(33,19,58,44,76),(80,94,15,69,101)] [(4,88),(30,96),(35,49),(55,98),(82,83)]) (.S1 19 58 (.D 88 49 (.S1
  35 101 (.S1 80 94 (.S1 88 0 (.M [(30,69),(82,83)]))))))))) (.D 96 30 (.S1 35 61 (.S1 80 94 (.S1 96 0 (.M
  [(4,55),(15,58),(19,33),(44,65),(69,83),(88,98)]))))))) (.B 50 (.F 61 35 100 (.F 80 48 94 (.B 4 (.D 67 13
  (.S1 15 69 (.S1 67 0 (.M [(6,85),(20,63),(17,38),(27,78),(19,33),(31,52),(42,96),(44,65),(72,98)])))) (.F
  25 15 98 (.F 55 65 69 (.F 33 19 72 (.D 58 44 (.D 83 17 (.S1 58 0 (.S1 83 0 (.C
  [(88,67,13,27,78),(77,38,6,20,63)] [(30,96),(31,85),(42,52)]))))) (.M
  [(13,27),(17,31),(30,96),(44,83),(38,52),(42,63),(67,77),(78,88)])) (.C [(96,17,31,52,42)]
  [(6,38),(20,63),(13,27),(19,85),(58,72),(77,78),(67,88)])) (.D 67 13 (.D 83 17 (.S1 33 65 (.S1 67 0 (.S1
  83 0 (.M [(6,20),(27,78),(30,96),(31,85),(38,52),(42,63)])))))))) (.F 13 52 67 (.F 25 4 98 (.D 88 78 (.D
  77 63 (.S1 77 0 (.S1 88 0 (.M [(6,72),(17,31),(19,20),(33,65),(30,96),(44,83),(42,85)]))))) (.S1 33 65
  (.S1 78 0 (.M [(6,20),(17,96),(31,85),(42,63)])))) (.S1 63 0 (.M
  [(4,25),(6,72),(17,83),(19,85),(33,65),(30,96),(44,98)])))) (.S1 13 52 (.C
  [(80,48,58,15,94),(88,4,30,44,98),(72,6,20,19,33),(85,31,17,96,42)] [(55,65),(63,77),(69,83)]))) (.B 77
  (.S1 24 25 (.D 36 35 (.S1 36 0 (.F 13 27 52 (.D 89 88 (.S1 89 0 (.F 42 85 96 (.F 94 55 80 (.F 65 33 44
  (.F 19 20 58 (.F 30 31 69 (.S1 48 49 (.F 83 17 82 (.C [(72,6,60,61,71)] [(100,101)]) (.E))) (.M
  [(6,49),(60,61),(71,72)])) (.D 31 17 (.S1 31 0 (.S1 49 100 (.S1 60 61 (.E)))))) (.C [(100,49,6,60,61)]
  [(17,101),(31,82),(20,71),(48,69)])) (.C [(71,17,31,30,20),(44,58,72,82,83),(6,49,100,61,60)] [(19,33)]))
  (.S1 20 0 (.S1 60 61 (.F 33 65 72 (.C [(83,44,58,48,69)] [(49,100),(55,94),(80,101)]) (.D 83 69 (.D 94 80
  (.S1 48 49 (.S1 83 0 (.S1 94 0 (.S1 100 101 (.E))))))))))))) (.S1 49 88 (.S1 60 61 (.C
  [(101,58,44,30,69),(19,33,72,71,85)] [(55,65),(80,94),(82,83)]))))))) (.F 11 25 65 (.B 17 (.D 100 61 (.S1
  100 0 (.F 13 52 67 (.F 24 63 78 (.S1 42 85 (.F 6 20 72 (.S1 82 0 (.F 33 19 76 (.C
  [(80,48,58,15,94),(35,36,4,88,89),(30,44,98,55,69)] []) (.F 30 4 69 (.S1 48 80 (.D 94 15 (.D 36 35 (.S1
  36 0 (.S1 88 89 (.E)))))) (.S1 35 89 (.E))))) (.S1 44 76 (.M [(4,36),(15,69),(35,89),(48,80),(55,94)]))))
  (.D 82 72 (.S1 6 85 (.S1 82 0 (.C [(98,19,33,76,44)] [(4,30),(15,36),(48,58),(55,69),(80,94)]))))) (.S1
  63 89 (.D 82 72 (.S1 6 85 (.S1 82 0 (.C [(98,19,33,76,44)]
  [(4,30),(15,36),(48,58),(55,69),(80,94)])))))))) (.F 60 6 61 (.B 58 (.S1 33 76 (.S1 80 94 (.F 36 35 98
  (.S1 55 69 (.D 83 82 (.S1 83 0 (.F 71 20 85 (.F 30 31 96 (.F 42 52 63 (.C
  [(13,27,78,24,67),(38,89,88,49,100)] []) (.S1 27 100 (.E))) (.C [(13,27,78,24,67),(38,89,88,49,100)] []))
  (.S1 96 0 (.C [(13,27,78,24,67),(38,89,88,49,100)] [])))))) (.C [(100,27,13,52,38)]
  [(20,71),(30,96),(24,63),(31,82),(42,85),(69,83)])))) (.B 88 (.D 36 35 (.S1 36 0 (.F 13 27 52 (.F 24 38
  63 (.S1 100 101 (.C [(80,48,69,55,94),(42,85,31,30,96),(19,20,71,72,33)] [(44,76),(82,83)])) (.M
  [(19,85),(33,76),(30,44),(55,94),(69,83),(71,72),(80,101),(82,96)])) (.S1 24 63 (.M
  [(19,85),(33,76),(30,44),(55,94),(69,83),(71,72),(80,101),(82,96)]))))) (.B 20 (.S1 31 85 (.S1 42 96 (.F
  13 27 67 (.F 24 38 78 (.D 89 35 (.S1 89 0 (.F 33 72 76 (.F 44 83 98 (.C [(100,49,48,69,101)]
  [(4,55),(15,36),(80,94)]) (.S1 15 94 (.M [(48,49),(80,101)]))) (.C [(83,4,36,15,69)]
  [(48,49),(80,94),(100,101)])))) (.S1 49 0 (.F 33 72 76 (.C [(98,36,4,83,44)] [(15,69),(55,94),(80,101)])
  (.M [(4,83),(15,36),(69,101),(80,94)])))) (.S1 38 0 (.S1 49 0 (.F 33 72 76 (.C [(98,36,4,83,44)]
  [(15,69),(55,94),(80,101)]) (.M [(4,83),(15,36),(69,101),(80,94)]))))))) (.F 71 72 85 (.F 19 33 98 (.F 76
  44 55 (.F 94 15 80 (.F 36 4 35 (.F 67 13 24 (.F 78 27 52 (.C [(42,63,31,30,96),(49,48,69,101,100)]
  [(38,89),(82,83)]) (.S1 49 63 (.D 101 69 (.S1 30 96 (.E))))) (.S1 42 96 (.S1 89 0 (.C [(82,31,30,69,83)]
  [(48,49),(100,101)])))) (.D 69 48 (.S1 69 0 (.M [(13,27),(24,38),(31,52),(42,63),(82,96)])))) (.F 4 30 83
  (.C [(82,31,52,42,96),(13,27,78,24,67)] [(35,49),(38,100),(63,89)]) (.F 42 52 63 (.M
  [(13,67),(27,78),(24,38),(35,89),(49,100)]) (.E)))) (.S1 15 36 (.F 80 48 101 (.C
  [(82,31,52,42,96),(13,27,78,24,67)] [(35,49),(38,100),(63,89)]) (.D 89 63 (.S1 89 0 (.M
  [(13,52),(24,67),(31,82),(42,96)])))))) (.F 4 30 83 (.F 15 69 94 (.F 80 48 101 (.C
  [(82,31,52,42,96),(13,27,78,24,67)] [(35,49),(38,100),(63,89)]) (.D 89 63 (.S1 89 0 (.M
  [(13,52),(24,67),(31,82),(42,96)])))) (.C [(82,31,52,42,96),(13,27,78,24,67)]
  [(35,49),(38,100),(63,89)])) (.S1 15 94 (.C [(42,52,38,24,63),(13,27,78,35,67),(48,49,100,101,80)] []))))
  (.D 96 30 (.S1 96 0 (.F 44 76 83 (.F 4 36 55 (.C [(15,69,48,80,94),(101,35,78,27,100)]
  [(13,52),(24,67),(38,89),(49,63)]) (.M [(13,67),(27,100),(24,38),(48,49),(52,78),(63,89),(80,101)])) (.F
  15 36 94 (.C [(67,13,27,78,24)] [(35,49),(38,52),(48,80),(63,89),(100,101)]) (.D 101 100 (.S1 101 0 (.C
  [(67,13,27,78,24)] [(38,52),(48,49),(63,89)]))))))))))) (.C
  [(98,19,33,76,44),(13,52,78,24,67),(31,30,96,42,63)] [(4,36),(15,58),(48,80),(69,83),(55,94),(88,89)])))
  (.S1 36 0 (.D 94 80 (.S1 94 0 (.F 67 13 88 (.F 78 27 52 (.F 89 38 63 (.F 42 85 96 (.F 19 20 58 (.F 30 31
  69 (.S1 48 49 (.F 83 17 82 (.C [(72,6,60,61,71)] [(100,101)]) (.E))) (.M [(6,49),(60,61),(71,72)])) (.D
  31 17 (.S1 31 0 (.S1 49 100 (.S1 60 61 (.E)))))) (.S1 20 0 (.D 72 58 (.S1 60 61 (.D 83 69 (.S1 48 49 (.S1
  72 0 (.S1 83 0 (.S1 100 101 (.E)))))))))) (.S1 60 61 (.M [(19,85),(58,101),(30,69),(71,72),(82,83)])))
  (.S1 49 63 (.S1 60 61 (.M [(19,85),(58,101),(30,69),(71,72),(82,83)])))) (.B 17 (.D 100 61 (.S1 100 0 (.M
  [(6,20),(19,85),(30,69),(42,63),(72,82),(48,58)]))) (.F 60 6 61 (.C [(38,48,58,101,100),(19,20,30,31,85)]
  [(42,63),(69,83),(71,72),(82,96)]) (.S1 19 58 (.S1 48 69 (.S1 83 0 (.M [(30,31),(42,63)]))))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_1 : verify R2 cert_g2_1 0x35472d71aab697547acb1aa850 16 = true := by decide +kernel

private def cert_g2_2 : Cert :=
  .B 58 (.F 80 70 94 (.F 83 17 69 (.F 96 30 42 (.F 103 52 77 (.B 46 (.C [(38,6,27,13,92)]
  [(9,35),(22,61),(31,63),(33,65),(55,87),(74,88)]) (.F 85 6 31 (.F 20 63 74 (.F 38 92 100 (.C
  [(9,35,25,87,88),(22,61,47,33,65)] [(13,67),(27,78),(55,98)]) (.M
  [(22,65),(25,35),(33,47),(55,87),(67,88)])) (.D 67 13 (.S1 27 78 (.S1 38 92 (.S1 67 0 (.C
  [(98,25,87,33,47)] [(22,61),(55,65)])))))) (.C [(100,9,88,22,61)]
  [(13,67),(25,35),(33,87),(47,98),(55,65),(78,92)]))) (.S1 55 65 (.S1 33 47 (.S1 92 0 (.M
  [(6,27),(22,61),(25,35),(46,85),(74,88)]))))) (.M
  [(6,27),(13,67),(22,61),(25,35),(33,47),(38,100),(77,98),(46,78),(55,65),(87,88)])) (.F 6 20 85 (.C
  [(103,52,9,63,77),(13,67,35,78,92),(65,22,61,47,33)] [(25,98),(46,100),(42,74),(87,88)]) (.D 103 77 (.S1
  103 0 (.M [(9,35),(13,67),(22,65),(61,100),(25,87),(33,47),(78,92),(88,98)]))))) (.S1 17 83 (.F 6 20 85
  (.F 65 22 33 (.C [(103,30,9,63,77),(42,52,78,35,74),(100,46,25,87,61)] [(13,92),(67,88),(47,98)]) (.C
  [(98,25,35,67,77)] [(9,30),(13,92),(52,103),(42,63),(46,78),(74,100)])) (.D 103 77 (.S1 103 0 (.M
  [(9,35),(13,67),(22,65),(61,100),(25,87),(33,47),(78,92),(88,98)])))))) (.B 38 (.F 13 27 67 (.F 80 90 94
  (.F 103 19 30 (.F 96 42 57 (.F 85 31 46 (.F 20 63 74 (.F 9 35 88 (.S1 78 0 (.F 22 61 65 (.C
  [(72,33,87,25,98),(15,47,4,55,69)] [(44,83)]) (.S1 72 98 (.M [(4,25),(15,69)])))) (.D 47 33 (.S1 47 0
  (.S1 72 0 (.M [(44,65),(55,69)]))))) (.S1 78 0 (.F 22 61 65 (.C [(72,33,87,25,98),(15,47,4,55,69)]
  [(44,83)]) (.S1 72 98 (.M [(4,25),(15,69)]))))) (.M
  [(4,55),(9,35),(15,69),(22,61),(33,65),(44,83),(87,88)])) (.S1 20 46 (.M
  [(4,55),(9,35),(15,69),(22,61),(33,65),(44,87),(72,98)]))) (.D 63 42 (.D 72 46 (.D 83 57 (.S1 63 0 (.S1
  72 0 (.S1 83 0 (.M [(15,47),(25,87),(22,61),(35,74),(55,65),(78,88)])))))))) (.F 103 19 30 (.F 96 42 57
  (.F 83 4 44 (.C [(65,22,61,87,33),(72,46,78,88,98)] [(9,63),(20,74),(31,85),(25,35)]) (.S1 22 61 (.S1 33
  72 (.M [(9,35),(20,74),(46,78),(31,63)])))) (.S1 4 88 (.S1 9 35 (.S1 20 46 (.M
  [(22,61),(33,65),(44,87),(72,98)]))))) (.D 65 22 (.D 63 42 (.D 72 46 (.D 83 57 (.S1 63 0 (.S1 65 0 (.S1
  72 0 (.S1 83 0 (.M [(25,35),(61,87),(74,88)]))))))))))) (.F 22 61 65 (.F 72 33 98 (.C
  [(96,30,9,63,42),(20,19,85,31,74),(44,83,4,25,87),(47,15,94,80,90)] [(55,69)]) (.D 103 30 (.S1 4 83 (.S1
  9 63 (.S1 20 74 (.S1 31 85 (.S1 42 96 (.S1 103 0 (.M [(15,69),(80,90)]))))))))) (.S1 72 98 (.C
  [(96,30,9,63,42)] [(4,25),(15,94),(69,83),(19,103),(20,74),(31,85),(80,90)])))) (.B 47 (.D 72 6 (.S1 72 0
  (.F 22 65 88 (.F 25 35 87 (.F 55 69 94 (.F 67 13 77 (.F 80 59 70 (.F 44 30 83 (.F 92 19 78 (.D 103 52
  (.S1 103 0 (.C [(100,9,63,20,74)] [(17,27),(31,85),(42,96)]))) (.D 100 74 (.S1 100 0 (.M
  [(17,31),(42,63)])))) (.S1 19 85 (.D 63 42 (.S1 52 78 (.E))))) (.S1 17 83 (.M
  [(9,63),(30,103),(42,52),(74,100),(78,92)]))) (.M
  [(9,19),(17,83),(31,85),(20,30),(42,96),(74,100),(44,70),(59,80)])) (.S1 44 0 (.F 67 13 77 (.F 92 19 78
  (.D 103 52 (.S1 103 0 (.C [(100,9,63,20,74)] [(17,27),(31,85),(42,96)]))) (.D 100 74 (.S1 100 0 (.M
  [(17,31),(42,63)])))) (.M [(9,100),(19,85),(17,31),(20,74),(42,96)])))) (.D 100 27 (.D 94 80 (.S1 94 0
  (.S1 100 0 (.C [(103,19,70,31,30)] [(13,92),(17,96),(20,52),(59,85),(42,63),(69,83)])))))) (.S1 25 35 (.D
  100 27 (.D 94 80 (.S1 94 0 (.S1 100 0 (.C [(13,52,20,19,92),(59,69,30,31,85)]
  [(17,83),(42,63),(70,96),(77,103)]))))))))) (.B 88 (.F 35 25 61 (.F 77 63 103 (.F 94 55 80 (.F 48 27 69
  (.F 13 52 92 (.C [(42,85,6,57,96),(59,20,46,72,33)] [(17,83),(19,70),(30,31),(44,65),(90,100)]) (.M
  [(6,57),(17,83),(33,59),(44,65),(46,72),(70,96),(90,100)])) (.D 92 19 (.S1 44 65 (.S1 33 72 (.S1 92 0 (.M
  [(20,46),(31,52),(42,85),(57,96)])))))) (.M
  [(6,20),(13,92),(27,100),(17,96),(31,85),(19,33),(30,44),(42,52),(46,72),(57,83)])) (.D 92 13 (.S1 92 0
  (.C [(85,6,27,100,46)] [(17,90),(33,72),(59,80),(44,65),(48,69),(55,94),(57,83),(70,96)])))) (.F 72 6 33
  (.F 65 44 55 (.D 94 80 (.S1 94 0 (.F 48 27 69 (.D 83 17 (.S1 83 0 (.S1 90 0 (.F 13 52 92 (.F 59 20 85 (.C
  [(96,30,31,63,42)] [(19,70),(77,103)]) (.S1 70 96 (.E))) (.S1 59 85 (.S1 63 77 (.E))))))) (.D 92 19 (.D
  96 42 (.D 85 31 (.S1 85 0 (.S1 92 0 (.S1 96 0 (.M [(20,52),(63,77)])))))))))) (.M
  [(13,27),(17,90),(31,52),(19,92),(20,63),(42,96),(48,80),(59,85),(77,103)])) (.M
  [(13,52),(17,31),(30,92),(44,83),(42,63),(48,69),(55,94),(70,80),(77,103)]))) (.B 30 (.F 83 17 57 (.B 27
  (.D 52 42 (.D 74 35 (.S1 52 0 (.S1 63 77 (.D 67 46 (.D 85 19 (.S1 67 0 (.S1 74 0 (.D 90 80 (.S1 85 0 (.S1
  90 0 (.M [(15,25),(22,61),(33,65),(55,87),(72,98)])))))))))))) (.F 13 52 67 (.F 37 63 80 (.D 70 19 (.S1
  70 0 (.F 42 74 85 (.C [(6,72,46,100,90),(48,22,65,33,87)] [(15,25),(35,61),(55,94),(59,98),(77,78)]) (.D
  78 77 (.S1 78 0 (.S1 90 0 (.M [(15,25),(22,61),(33,65),(55,87),(72,98)]))))))) (.S1 15 25 (.M
  [(6,85),(72,98),(19,33),(22,65),(61,100),(35,74),(46,78),(55,87)]))) (.D 63 37 (.S1 63 0 (.C
  [(94,15,25,87,55)] [(6,90),(72,98),(19,33),(22,65),(48,74),(59,85),(61,100),(70,80)]))))) (.S1 13 52 (.C
  [(94,15,77,87,55)] [(19,70),(33,65),(22,48),(35,61),(37,63),(42,74),(46,85),(72,98),(59,80)]))) (.B 27
  (.D 92 19 (.S1 92 0 (.F 22 61 65 (.F 33 72 87 (.F 44 83 98 (.F 80 90 94 (.C
  [(55,4,25,15,69),(96,42,52,31,57)] [(9,63),(35,67),(20,74),(46,85),(77,103)]) (.C [(96,42,52,31,57)]
  [(4,25),(9,63),(35,67),(20,74),(46,85),(77,103)])) (.S1 15 94 (.D 96 42 (.D 103 52 (.S1 80 90 (.S1 96 0
  (.S1 103 0 (.M [(9,35),(20,74),(46,67),(31,63)])))))))) (.S1 4 83 (.D 103 52 (.S1 103 0 (.C
  [(94,15,69,90,80)] [(9,35),(20,63),(31,85),(57,67),(42,74)]))))) (.C
  [(9,52,103,77,63),(4,25,15,69,83),(20,46,85,31,74)] [(42,96),(57,67),(72,98),(80,90)])))) (.B 19 (.F 13
  52 67 (.F 59 69 80 (.S1 37 63 (.F 42 74 96 (.F 31 17 57 (.C [(6,72,46,100,90),(48,22,65,44,87)]
  [(4,83),(15,25),(77,78),(35,61),(55,94)]) (.S1 35 61 (.S1 46 72 (.M
  [(4,55),(15,94),(77,87),(22,48),(44,65)])))) (.D 90 6 (.D 72 46 (.S1 72 0 (.D 78 77 (.S1 78 0 (.S1 90 0
  (.M [(4,25),(15,94),(22,61),(44,65),(55,87)]))))))))) (.M
  [(4,25),(6,57),(17,31),(22,65),(61,100),(35,74),(42,63),(44,87),(46,72),(77,78)])) (.D 72 6 (.D 96 17 (.D
  63 37 (.S1 63 0 (.S1 72 0 (.S1 96 0 (.M
  [(4,25),(15,94),(69,83),(22,61),(48,74),(44,65),(55,87),(59,80),(90,100)])))))))) (.F 92 13 78 (.B 69
  (.S1 80 94 (.F 4 25 77 (.D 103 52 (.S1 103 0 (.F 17 31 96 (.F 22 61 65 (.C [(98,44,87,33,72)]
  [(6,85),(20,74),(9,35),(42,63),(46,67),(57,100)]) (.S1 9 63 (.D 98 72 (.S1 98 0 (.M
  [(6,20),(42,74),(46,85),(57,67)]))))) (.M [(6,20),(9,35),(22,61),(33,65),(44,87),(46,67),(72,98)]))))
  (.S1 44 65 (.S1 22 61 (.S1 33 72 (.M [(6,20),(9,52),(17,96),(31,85),(42,74)])))))) (.B 25 (.S1 67 77 (.F
  55 65 94 (.C [(103,37,63,9,52),(22,48,74,100,61),(20,6,72,33,59)]
  [(17,31),(42,85),(44,83),(70,96),(80,90)]) (.D 72 6 (.D 83 17 (.S1 61 100 (.S1 72 0 (.S1 83 0 (.S1 90 0
  (.F 37 63 103 (.C [(96,42,52,31,70)] [(9,48),(20,74),(59,85)]) (.S1 48 74 (.S1 59 85 (.E)))))))))))) (.F
  15 77 94 (.F 103 37 52 (.B 31 (.S1 42 96 (.C [(4,55,65,44,83),(22,48,9,35,61)]
  [(6,20),(33,87),(59,80),(46,67),(72,98),(90,100)])) (.B 100 (.S1 35 67 (.C [(96,17,83,4,70)]
  [(6,20),(22,65),(48,80),(33,72),(59,85),(42,63),(44,98),(55,87)])) (.B 20 (.D 85 42 (.S1 85 0 (.C
  [(96,17,83,4,70)] [(9,35),(22,48),(33,72),(44,65),(55,98),(57,67),(80,90),(61,87)]))) (.F 63 9 42 (.F 74
  35 48 (.C [(22,61,87,33,65),(55,4,70,44,98)] [(6,72),(57,96),(17,83),(46,67),(59,85),(80,90)]) (.M
  [(4,55),(6,57),(17,83),(33,59),(44,65),(46,85),(72,98),(70,96)])) (.M
  [(4,70),(55,87),(6,57),(17,83),(22,61),(33,59),(44,65),(46,67),(80,90),(72,98)]))))) (.B 44 (.S1 4 55 (.M
  [(6,72),(57,96),(17,90),(22,48),(33,59),(35,61),(46,67),(74,100)])) (.C
  [(70,4,83,17,96),(90,6,72,46,100)] [(22,48),(33,65),(59,85),(35,74),(61,87),(55,98),(57,67)]))) (.S1 37 0
  (.B 31 (.S1 42 96 (.D 83 44 (.S1 83 0 (.M [(6,90),(20,59),(9,35),(22,48),(33,65),(46,72),(61,100)]))))
  (.F 70 44 96 (.F 17 83 90 (.M [(6,20),(9,35),(22,61),(48,74),(33,65),(59,85),(42,52),(46,72),(57,100)])
  (.M [(9,35),(20,46),(22,61),(48,74),(33,65),(59,85),(42,52)])) (.M
  [(6,85),(20,74),(9,52),(35,61),(22,48),(33,59),(46,72),(90,100)]))))))) (.D 103 37 (.S1 103 0 (.B 69 (.S1
  4 25 (.S1 80 94 (.C [(100,9,63,20,74)] [(6,85),(72,98),(17,31),(22,61),(33,65),(42,96),(44,87)]))) (.F 15
  25 94 (.B 31 (.S1 42 96 (.C [(100,9,48,22,61)] [(4,83),(55,87),(6,20),(33,59),(44,65),(72,98),(80,90)]))
  (.B 87 (.S1 22 65 (.M [(4,70),(6,85),(20,74),(9,63),(17,83),(42,96),(59,80),(72,98),(90,100)])) (.F 61 22
  100 (.C [(9,48,74,20,63),(4,55,65,44,70)] [(6,85),(72,98),(17,83),(33,59),(42,96),(80,90)]) (.M
  [(4,55),(6,20),(17,96),(33,59),(42,63),(44,83),(70,80),(72,98)])))) (.F 61 22 100 (.F 9 48 63 (.M
  [(6,90),(20,59),(17,83),(31,85),(33,72),(42,74),(44,65),(70,96)]) (.M
  [(6,90),(17,83),(33,72),(59,85),(44,65),(70,96)])) (.M
  [(6,20),(17,31),(33,72),(59,85),(42,63),(44,83),(70,96)])))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_2 : verify R2 cert_g2_2 0x9555a9656aae91d46aca5aa250 16 = true := by decide +kernel

private def cert_g2_3 : Cert :=
  .B 88 (.F 13 52 92 (.F 36 35 46 (.D 100 61 (.S1 100 0 (.F 42 63 85 (.F 6 20 72 (.S1 82 103 (.S1 24 25
  (.F 11 65 77 (.F 47 33 48 (.F 76 44 55 (.F 58 19 59 (.C [(80,29,30,40,94)] [(69,70)]) (.E)) (.S1 19 40
  (.E))) (.D 70 44 (.S1 70 0 (.M [(29,30),(40,94)])))) (.S1 47 48 (.F 58 19 59 (.C [(80,29,30,40,94)]
  [(69,70)]) (.E)))))) (.S1 47 48 (.M [(11,25),(24,103),(44,65),(55,69),(70,80),(76,77)]))) (.C
  [(11,25,76,33,65),(82,72,29,30,103)] [(40,94),(44,58),(47,48),(55,69),(70,80)])))) (.S1 6 0 (.S1 42 63
  (.S1 24 103 (.S1 82 0 (.F 11 65 77 (.B 69 (.M [(19,29),(33,76),(40,94),(44,58)]) (.F 48 58 80 (.D 59 33
  (.S1 59 0 (.F 70 19 44 (.D 76 55 (.S1 29 30 (.S1 40 94 (.E)))) (.E)))) (.S1 30 40 (.E)))) (.F 94 40 80
  (.M [(19,70),(29,30),(48,58),(59,69)]) (.E)))))))) (.F 6 72 85 (.F 24 25 63 (.C
  [(11,65,33,76,77),(35,36,46,47,61),(29,55,69,48,80)] [(40,94),(44,70),(58,59)]) (.S1 36 0 (.D 100 61 (.S1
  40 94 (.S1 100 0 (.M [(29,55),(33,65),(47,48),(44,58),(69,70),(59,80)])))))) (.D 36 35 (.S1 36 0 (.D 100
  61 (.S1 47 48 (.S1 100 0 (.M [(11,25),(24,63),(44,65),(55,69),(70,80),(76,77)])))))))) (.B 19 (.S1 6 72
  (.D 82 61 (.S1 82 0 (.F 13 52 67 (.F 42 63 74 (.D 100 46 (.D 89 35 (.S1 89 0 (.S1 100 0 (.F 24 25 78 (.F
  59 69 80 (.F 30 4 44 (.F 94 15 55 (.F 47 37 48 (.C [(87,36,22,76,77)] [(11,65)]) (.E)) (.S1 11 37 (.E)))
  (.S1 11 37 (.S1 15 94 (.E)))) (.D 47 4 (.S1 47 0 (.M [(11,65),(22,36),(44,76),(77,87)])))) (.F 30 44 69
  (.S1 59 80 (.D 94 55 (.D 65 22 (.S1 36 37 (.S1 47 48 (.E)))))) (.S1 22 36 (.E)))))))) (.D 78 46 (.S1 78 0
  (.F 11 25 65 (.M [(4,47),(30,69),(15,36),(22,76),(44,87),(55,94),(59,80)]) (.S1 30 69 (.E)))))) (.D 89 63
  (.D 100 74 (.S1 89 0 (.S1 100 0 (.C [(87,25,4,30,44),(11,37,36,22,65),(47,15,94,80,48)]
  [(55,76),(59,69)]))))))))) (.B 77 (.S1 24 25 (.F 13 52 92 (.F 42 74 85 (.F 6 20 72 (.F 82 9 61 (.D 100 46
  (.D 89 35 (.S1 89 0 (.S1 100 0 (.F 36 22 37 (.F 40 30 94 (.F 29 55 80 (.F 47 33 48 (.D 65 44 (.S1 58 59
  (.S1 65 0 (.S1 69 70 (.E))))) (.E)) (.S1 33 47 (.E))) (.D 65 33 (.S1 47 48 (.S1 58 59 (.E))))) (.S1 33 59
  (.D 70 44 (.S1 70 0 (.M [(29,30),(40,94)]))))))))) (.D 89 46 (.S1 36 37 (.S1 89 0 (.M
  [(33,59),(44,58),(55,65),(69,70),(80,94)]))))) (.D 89 35 (.S1 89 0 (.M
  [(9,48),(22,36),(37,47),(44,65),(55,69),(61,100),(70,80)])))) (.S1 89 0 (.C
  [(9,30,29,61,82),(47,33,72,58,37)] [(22,36),(40,94),(44,65),(55,69),(70,80)]))) (.F 6 72 85 (.C
  [(70,44,58,37,69),(40,61,29,55,94),(59,33,47,48,80)] [(22,65),(35,36),(74,100),(46,89)]) (.D 89 35 (.S1
  89 0 (.M [(22,36),(37,47),(44,65),(48,69),(55,94),(61,100),(70,80)])))))) (.B 46 (.S1 6 0 (.F 11 37 65
  (.F 13 52 92 (.F 24 63 103 (.S1 42 74 (.F 35 9 61 (.S1 82 0 (.F 22 48 76 (.F 33 59 87 (.F 40 30 94 (.C
  [(80,29,15,69,70),(4,55,98,44,58)] []) (.E)) (.D 70 4 (.S1 70 0 (.M [(15,29),(30,40)])))) (.D 70 4 (.S1
  59 98 (.S1 70 0 (.M [(15,29),(30,40)])))))) (.M [(4,55),(15,58),(33,76),(59,69),(44,70),(80,94)]))) (.F
  35 61 74 (.S1 40 94 (.C [(22,48,58,44,76),(4,55,29,80,70)] [(15,69),(33,87),(59,98)])) (.M
  [(4,55),(15,58),(33,76),(59,69),(44,70),(80,94)]))) (.S1 24 63 (.F 35 61 74 (.S1 40 94 (.C
  [(22,48,58,44,76),(4,55,29,80,70)] [(15,69),(33,87),(59,98)])) (.M
  [(4,55),(15,58),(33,76),(59,69),(44,70),(80,94)])))) (.D 70 4 (.S1 24 0 (.S1 59 98 (.S1 70 0 (.M
  [(9,30),(13,52),(15,29),(35,61),(40,94),(42,74),(48,87),(82,92)]))))))) (.B 30 (.S1 70 80 (.F 6 72 85 (.D
  82 61 (.D 100 74 (.S1 82 0 (.S1 100 0 (.F 13 52 67 (.S1 42 63 (.D 89 35 (.D 78 24 (.S1 78 0 (.S1 89 0 (.F
  94 15 55 (.B 33 (.M [(11,25),(22,48),(36,98),(37,58)]) (.F 59 58 98 (.F 47 37 48 (.C [(87,25,76,22,36)]
  [(11,65)]) (.E)) (.S1 11 65 (.S1 22 76 (.E))))) (.S1 11 37 (.S1 22 48 (.E))))))))) (.D 89 63 (.S1 89 0
  (.F 94 15 55 (.C [(11,25,76,22,65),(33,47,37,36,87)] [(48,58),(59,98)]) (.S1 11 37 (.E)))))))))) (.C
  [(13,52,78,24,67),(63,37,36,35,89)] [(11,25),(15,94),(47,48),(22,76),(55,65),(61,87),(74,100)]))) (.B 37
  (.D 89 35 (.S1 89 0 (.F 67 13 24 (.F 70 4 44 (.F 78 52 92 (.F 42 74 85 (.C
  [(6,20,59,33,72),(40,61,29,15,94),(22,48,87,55,65)] [(9,82),(25,98)]) (.S1 9 82 (.M
  [(15,94),(25,87),(22,61),(29,55),(33,65),(40,72)]))) (.C [(94,15,25,87,55)]
  [(6,85),(22,48),(29,61),(33,65),(59,98),(74,100),(40,72)])) (.C [(94,15,29,61,40)]
  [(6,20),(9,52),(33,59),(42,85),(72,82),(74,100),(78,92),(22,48)])) (.C
  [(100,9,48,22,61),(4,55,65,44,70),(15,29,72,40,94)] [(6,85),(20,82),(33,87),(59,98),(42,74)])))) (.F 11
  25 65 (.B 48 (.D 100 61 (.S1 100 0 (.F 40 72 94 (.F 6 20 85 (.F 15 29 36 (.F 4 55 70 (.C
  [(98,44,76,33,59)] [(13,67),(24,63),(35,89),(78,92),(82,103),(42,52)]) (.S1 33 59 (.M
  [(13,67),(24,63),(35,89),(78,92),(82,103),(42,52)]))) (.D 59 33 (.D 70 44 (.S1 59 0 (.S1 70 0 (.S1 76 0
  (.C [(89,63,42,52,103)] [(13,67),(24,78),(82,92)]))))))) (.S1 33 76 (.M
  [(4,36),(13,67),(15,29),(24,103),(78,92),(35,89),(44,70),(55,98)]))) (.D 76 44 (.D 70 4 (.D 36 35 (.S1 36
  0 (.S1 70 0 (.S1 76 0 (.M [(13,52),(20,59),(24,63),(42,85),(78,92),(89,103)])))))))))) (.B 61 (.F 9 52 63
  (.S1 89 103 (.C [(92,13,67,24,78),(42,74,20,6,85),(33,59,58,44,76)]
  [(4,36),(15,69),(55,94),(70,80),(72,98)])) (.S1 67 0 (.S1 74 0 (.S1 92 0 (.C [(98,36,4,58,44)]
  [(6,72),(15,69),(33,76),(59,85),(55,94),(70,80)]))))) (.F 22 36 76 (.F 40 72 94 (.F 6 20 85 (.F 100 9 74
  (.F 42 52 63 (.F 13 67 92 (.S1 82 103 (.S1 24 78 (.S1 35 89 (.B 55 (.M [(15,47),(33,59),(44,58),(70,80)])
  (.F 29 15 80 (.C [(69,59,58,4,70),(33,47,98,44,87)] []) (.S1 4 0 (.S1 33 87 (.S1 44 98 (.E))))))))) (.S1
  89 103 (.B 55 (.M [(15,47),(33,59),(44,58),(70,80)]) (.C [(98,44,58,4,47)]
  [(15,29),(33,87),(59,80),(69,70)])))) (.S1 35 67 (.S1 82 92 (.B 55 (.M [(15,47),(33,59),(44,58),(70,80)])
  (.C [(98,44,58,4,47)] [(15,29),(33,87),(59,80),(69,70)]))))) (.S1 89 103 (.F 13 67 92 (.S1 24 78 (.B 55
  (.M [(15,47),(33,59),(44,58),(70,80)]) (.C [(98,44,58,4,47)] [(15,29),(33,87),(59,80),(69,70)]))) (.B 55
  (.M [(15,47),(33,59),(44,58),(70,80)]) (.C [(98,44,58,4,47)] [(15,29),(33,87),(59,80),(69,70)]))))) (.D
  100 9 (.S1 100 0 (.F 13 67 92 (.C [(103,24,78,35,89),(98,44,58,4,47)] [(15,29),(33,87),(55,69),(70,80)])
  (.S1 89 103 (.C [(98,44,58,4,47)] [(15,29),(33,87),(55,69),(70,80)])))))) (.D 47 4 (.D 87 44 (.S1 47 0
  (.D 70 69 (.S1 70 0 (.S1 87 0 (.C [(85,42,52,20,59)]
  [(9,35),(13,67),(24,63),(74,100),(78,92),(89,103)])))))))) (.S1 47 0 (.C
  [(29,72,40,94,80),(6,20,52,42,85),(13,67,24,78,92),(63,9,82,103,89)] [(58,59),(69,70),(74,100)]))))) (.D
  67 13 (.S1 36 0 (.S1 67 0 (.F 47 48 61 (.F 29 72 80 (.S1 40 94 (.S1 58 59 (.S1 69 70 (.C
  [(6,20,52,42,85),(63,9,82,103,89)] [(74,100),(78,92)])))) (.D 85 42 (.S1 69 0 (.D 92 78 (.S1 85 0 (.S1 92
  0 (.M [(9,52),(20,63),(74,100),(89,103)]))))))) (.D 72 6 (.S1 70 0 (.S1 72 0 (.D 92 78 (.S1 92 0 (.S1 94
  0 (.M [(20,52),(42,63),(59,85),(89,103)])))))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_3 : verify R2 cert_g2_3 0x9453a5756aac91d53a6358aa50 16 = true := by decide +kernel

private def cert_g2_4 : Cert :=
  .F 71 61 72 (.B 37 (.F 7 6 46 (.D 89 35 (.S1 89 0 (.F 13 52 67 (.F 24 25 78 (.F 15 77 94 (.F 42 74 96
  (.D 60 59 (.S1 60 0 (.F 31 30 82 (.C [(83,4,55,65,44)] [(22,48),(49,100),(87,101)]) (.M
  [(22,48),(49,100),(55,65),(87,101)])))) (.S1 49 59 (.M [(4,55),(22,65),(44,83),(87,101)]))) (.C
  [(42,74,31,30,96),(48,22,101,100,49)] [(44,65),(59,60),(82,83)])) (.D 94 55 (.S1 94 0 (.C
  [(42,74,31,30,96),(48,22,101,100,49)] [(44,65),(59,60),(82,83)])))) (.C
  [(15,25,4,55,94),(30,44,83,82,96)] [(22,65),(48,87),(49,59),(60,74),(100,101)])))) (.S1 13 52 (.S1 24 0
  (.S1 35 74 (.S1 42 96 (.S1 59 0 (.C [(15,77,4,55,94),(22,48,87,44,65)] [(30,31),(82,83)]))))))) (.B 88
  (.F 13 27 52 (.F 36 35 46 (.F 42 63 96 (.F 24 25 38 (.S1 100 101 (.S1 47 48 (.F 6 7 60 (.C
  [(11,65,44,76,77),(30,31,82,83,69)] [(55,94),(59,80)]) (.D 94 55 (.S1 94 0 (.C [(77,11,65,44,76)]
  [(30,31),(82,83)])))))) (.S1 47 101 (.S1 60 0 (.M [(7,69),(30,31),(44,65),(55,94),(82,83)])))) (.C
  [(100,38,48,47,101)] [(6,7),(11,25),(44,65),(55,76),(69,83),(59,60),(80,94)])) (.S1 6 38 (.S1 24 63 (.S1
  42 96 (.C [(77,11,65,44,76)] [(30,31),(48,69),(55,94),(59,80),(82,83)]))))) (.D 60 46 (.D 36 35 (.S1 36 0
  (.S1 47 101 (.S1 60 0 (.C [(96,30,44,83,82)] [(7,69),(11,25),(24,63),(55,65),(76,77),(80,94)]))))))) (.B
  48 (.S1 59 60 (.F 6 7 101 (.D 100 46 (.S1 100 0 (.F 13 52 67 (.F 42 63 96 (.D 89 35 (.S1 89 0 (.F 24 25
  78 (.C [(11,65,44,76,77),(15,36,4,55,94)] [(30,31),(82,83)]) (.S1 36 0 (.D 94 55 (.D 65 44 (.S1 30 31
  (.S1 65 0 (.S1 82 83 (.E)))))))))) (.D 78 35 (.S1 78 0 (.M [(4,25),(11,65),(15,36),(44,76),(55,94)]))))
  (.S1 63 89 (.M [(4,25),(11,65),(15,36),(30,96),(44,76),(55,94),(82,83)]))))) (.D 89 63 (.S1 89 0 (.F 13
  52 67 (.S1 42 96 (.F 24 25 78 (.C [(11,65,44,76,77),(15,36,4,55,94)] [(30,31),(82,83)]) (.S1 36 0 (.D 94
  55 (.D 65 44 (.S1 30 31 (.S1 65 0 (.S1 82 83 (.E))))))))) (.M
  [(4,25),(11,65),(15,36),(30,96),(44,76),(55,94),(82,83)])))))) (.B 77 (.S1 24 25 (.F 13 27 52 (.F 42 74
  96 (.C [(89,35,49,100,46),(31,30,44,83,82),(60,6,7,69,59)] [(22,36),(47,101),(55,65),(80,94)]) (.D 89 46
  (.D 36 22 (.S1 36 0 (.S1 47 101 (.S1 89 0 (.M [(6,7),(44,65),(49,59),(55,69),(80,94)]))))))) (.D 49 35
  (.S1 49 0 (.D 74 60 (.S1 74 0 (.M
  [(7,46),(22,36),(30,44),(47,101),(55,65),(69,83),(80,94),(82,96)]))))))) (.F 11 25 65 (.B 101 (.S1 7 46
  (.F 15 36 94 (.F 49 59 63 (.S1 60 74 (.C [(42,52,31,30,96),(4,55,76,44,83),(13,27,78,24,67)] [(38,89)]))
  (.D 67 13 (.S1 52 78 (.S1 67 0 (.S1 74 0 (.M [(4,55),(30,96),(44,76),(82,83)])))))) (.D 76 44 (.S1 76 0
  (.D 83 82 (.S1 83 0 (.C [(96,30,31,52,42),(13,27,78,24,67),(38,59,49,63,89)] [(60,74)]))))))) (.F 22 36
  76 (.F 87 44 55 (.F 94 15 80 (.F 47 4 46 (.F 7 6 69 (.D 83 82 (.S1 83 0 (.F 30 31 96 (.F 60 59 74 (.F 42
  52 63 (.C [(13,27,78,24,67),(35,49,100,38,89)] []) (.S1 27 100 (.E))) (.D 89 63 (.S1 89 0 (.M
  [(13,52),(24,67)])))) (.D 60 59 (.S1 60 0 (.C [(13,27,78,24,67),(35,49,100,38,89)] [])))))) (.D 100 74
  (.S1 100 0 (.M [(13,52),(24,78),(63,89),(31,82),(35,67),(42,96)])))) (.D 69 59 (.S1 69 0 (.M
  [(6,27),(13,52),(24,38),(31,63),(35,49),(42,74),(82,96)])))) (.F 4 30 83 (.F 82 31 96 (.B 89 (.M
  [(6,60),(49,100),(13,52),(24,67),(42,74)]) (.B 78 (.S1 13 67 (.M [(6,38),(42,63),(49,100),(60,74)])) (.C
  [(67,13,27,100,46)] [(6,38),(24,63),(35,49),(42,52),(60,74)]))) (.C [(100,27,6,60,46)]
  [(13,67),(24,78),(38,89),(35,49)])) (.B 89 (.M [(6,60),(49,100),(13,52),(24,67),(42,74)]) (.B 78 (.S1 13
  67 (.M [(6,38),(42,63),(49,100),(60,74)])) (.C [(67,13,27,100,46)]
  [(6,38),(24,63),(35,49),(42,52),(60,74)]))))) (.S1 15 47 (.F 80 7 59 (.F 82 31 96 (.B 89 (.M
  [(6,60),(49,100),(13,52),(24,67),(42,74)]) (.B 78 (.S1 13 67 (.M [(6,38),(42,63),(49,100),(60,74)])) (.C
  [(67,13,27,100,46)] [(6,38),(24,63),(35,49),(42,52),(60,74)]))) (.C [(100,27,6,60,46)]
  [(13,67),(24,78),(38,89),(35,49)])) (.D 100 74 (.S1 100 0 (.M
  [(13,52),(24,78),(63,89),(31,82),(35,67),(42,96)])))))) (.S1 47 0 (.D 94 80 (.S1 94 0 (.F 7 6 69 (.D 83
  82 (.S1 83 0 (.F 30 31 96 (.F 60 59 74 (.F 42 52 63 (.S1 49 100 (.C [(89,27,78,24,38)] [(13,67)])) (.E))
  (.D 89 63 (.S1 89 0 (.M [(13,52),(24,67)])))) (.D 60 59 (.S1 49 100 (.S1 60 0 (.C [(89,27,78,24,38)]
  [(13,67)]))))))) (.D 89 63 (.D 100 74 (.S1 89 0 (.S1 100 0 (.M
  [(13,52),(24,67),(31,82),(42,96)]))))))))))) (.D 67 13 (.S1 36 0 (.S1 47 101 (.S1 67 0 (.D 94 80 (.S1 94
  0 (.F 7 6 69 (.D 83 82 (.S1 83 0 (.F 30 31 96 (.F 60 59 74 (.C [(89,27,78,52,38)] [(42,63),(49,100)])
  (.S1 52 78 (.E))) (.D 78 27 (.D 89 38 (.D 100 49 (.S1 59 60 (.E)))))))) (.D 78 52 (.D 89 63 (.D 100 74
  (.S1 31 82 (.E))))))))))))))))) (.F 96 30 42 (.F 101 69 80 (.F 83 4 44 (.F 36 15 37 (.D 94 55 (.D 65 11
  (.S1 65 0 (.S1 94 0 (.F 25 24 76 (.B 38 (.M [(13,67),(27,78),(31,63),(49,88)]) (.F 59 27 49 (.S1 48 74
  (.F 13 52 67 (.S1 31 63 (.S1 77 78 (.S1 88 89 (.E)))) (.E))) (.D 52 31 (.E)))) (.M
  [(13,27),(31,52),(48,74),(49,59),(88,89)])))))) (.D 59 49 (.S1 48 74 (.S1 31 52 (.S1 13 67 (.S1 24 78
  (.E))))))) (.S1 11 37 (.S1 15 94 (.M [(13,67),(27,59),(24,38),(31,74),(52,78),(48,49),(63,89)])))) (.D 36
  4 (.S1 36 0 (.C [(89,27,13,52,38)] [(11,25),(24,78),(31,74),(44,65),(49,63),(67,88),(76,77)])))) (.D 101
  80 (.S1 83 0 (.S1 101 0 (.F 13 27 67 (.F 36 15 37 (.D 94 55 (.D 65 11 (.S1 65 0 (.S1 94 0 (.F 25 24 76
  (.M [(38,48),(49,59),(77,78),(88,89)]) (.S1 48 49 (.S1 59 0 (.S1 88 89 (.E))))))))) (.S1 24 78 (.S1 48 49
  (.E)))) (.D 36 15 (.S1 36 0 (.S1 38 0 (.S1 49 0 (.D 94 55 (.D 65 11 (.E))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_4 : verify R2 cert_g2_4 0x31438d75aab893d478cb40a8d0 16 = true := by decide +kernel

private def cert_g2_5 : Cert :=
  .B 69 (.F 4 58 77 (.S1 11 65 (.D 98 44 (.S1 98 0 (.F 22 61 76 (.S1 29 80 (.S1 33 87 (.S1 40 94 (.F 27 6
  13 (.F 96 42 82 (.C [(74,31,52,9,35),(38,24,63,49,92)] [(71,103)]) (.S1 24 38 (.E))) (.C
  [(82,9,35,74,31)] [(24,63),(42,96),(71,103)]))))) (.D 96 42 (.D 74 31 (.S1 74 0 (.S1 80 94 (.S1 96 0 (.M
  [(6,27),(9,52),(13,92),(24,38),(49,63)])))))))))) (.S1 24 0 (.S1 33 65 (.S1 22 61 (.S1 29 80 (.S1 40 94
  (.M [(6,27),(9,82),(35,49),(13,52),(31,74),(42,96),(71,92)]))))))) (.B 70 (.S1 6 101 (.S1 18 61 (.F 13 52
  92 (.F 24 63 103 (.S1 42 74 (.D 35 9 (.S1 35 0 (.S1 82 83 (.F 30 29 40 (.F 94 15 55 (.F 98 59 77 (.F 11
  37 65 (.D 58 48 (.S1 22 76 (.S1 33 87 (.E)))) (.E)) (.D 48 22 (.E))) (.S1 11 37 (.S1 22 48 (.E)))) (.F 98
  59 77 (.F 11 37 65 (.D 58 48 (.S1 22 76 (.S1 33 87 (.E)))) (.E)) (.D 48 22 (.E)))))))) (.S1 11 65 (.S1 35
  74 (.M [(15,58),(29,83),(22,48),(33,87),(59,98),(40,94),(55,76)])))) (.S1 24 63 (.S1 35 74 (.C
  [(40,83,29,15,94),(11,37,76,22,65)] [(33,59),(48,58),(55,87),(77,98)])))))) (.B 48 (.S1 6 101 (.S1 35 61
  (.F 13 52 92 (.S1 71 103 (.S1 24 63 (.S1 42 96 (.F 18 4 44 (.F 31 30 82 (.F 37 11 76 (.C
  [(94,15,29,83,40)] [(33,59),(55,65),(77,98)]) (.S1 59 98 (.M [(15,29),(40,83)]))) (.C [(94,15,77,76,55)]
  [(11,37),(33,65),(59,98)])) (.S1 11 37 (.D 29 15 (.S1 29 0 (.S1 31 82 (.S1 33 59 (.E)))))))))) (.S1 24 63
  (.S1 96 0 (.C [(94,15,29,83,40)] [(4,18),(11,37),(33,59),(44,65),(55,76),(77,98)])))))) (.B 30 (.D 71 61
  (.S1 18 80 (.S1 71 0 (.S1 82 83 (.F 13 27 52 (.F 24 38 63 (.S1 42 74 (.F 6 49 101 (.S1 35 0 (.F 22 65 76
  (.F 11 37 77 (.M [(15,94),(58,59),(33,87),(55,98)]) (.S1 33 59 (.E))) (.D 94 15 (.S1 58 59 (.E))))) (.M
  [(11,37),(15,94),(77,98),(33,65),(55,76)]))) (.S1 11 65 (.D 74 35 (.D 98 55 (.D 94 15 (.S1 58 101 (.S1 22
  76 (.E)))))))) (.S1 24 63 (.D 49 35 (.S1 49 0 (.S1 74 0 (.F 11 65 77 (.D 98 55 (.D 94 15 (.S1 58 101 (.S1
  22 76 (.S1 33 87 (.E)))))) (.E))))))))))) (.F 96 42 82 (.F 74 31 35 (.B 77 (.S1 24 0 (.C
  [(9,52,13,92,71),(33,59,58,44,65)] [(6,49),(27,37),(18,61),(22,101),(29,55),(80,94),(40,83)])) (.F 11 37
  65 (.B 59 (.S1 6 101 (.C [(94,15,29,61,40)]
  [(4,18),(9,52),(13,92),(22,76),(24,63),(44,83),(55,87),(71,103)])) (.F 27 6 13 (.F 33 76 87 (.F 22 61 101
  (.F 40 83 94 (.F 15 29 58 (.D 80 18 (.S1 4 55 (.S1 44 98 (.S1 80 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)])))))) (.S1 18 0 (.S1 98 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)]))))) (.S1 18 0 (.S1 58 0 (.S1 98 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)])))))) (.S1 15 94 (.M [(4,55),(9,52),(24,103),(38,92),(44,83),(49,63)])))
  (.S1 98 0 (.F 18 4 80 (.D 58 15 (.S1 29 83 (.S1 40 94 (.S1 58 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)])))))) (.S1 15 0 (.S1 40 0 (.B 103 (.S1 9 63 (.E)) (.M
  [(9,52),(24,38),(49,63),(71,92)]))))))) (.C [(9,63,24,103,71),(22,61,18,44,76)]
  [(4,58),(55,98),(15,29),(33,87),(40,83),(80,94)]))) (.S1 24 0 (.D 98 59 (.S1 98 0 (.M
  [(4,18),(6,49),(9,52),(13,92),(15,29),(40,83),(61,71),(87,101)])))))) (.F 6 27 38 (.S1 13 92 (.S1 24 103
  (.S1 71 0 (.F 22 65 76 (.F 11 37 77 (.F 33 59 87 (.F 40 83 94 (.C [(80,18,4,55,29)] [(15,58),(44,98)])
  (.E)) (.D 18 4 (.S1 18 0 (.M [(15,29),(40,83)])))) (.S1 18 44 (.S1 33 59 (.M [(29,55),(40,83)])))) (.D 98
  59 (.S1 87 0 (.S1 98 0 (.C [(58,4,83,29,15)] [(18,80),(40,94)])))))))) (.S1 11 65 (.S1 22 76 (.S1 33 87
  (.S1 71 103 (.M [(4,18),(15,29),(40,83),(44,58),(55,98),(80,94)]))))))) (.S1 13 27 (.S1 24 38 (.S1 40 94
  (.S1 71 0 (.F 6 49 101 (.S1 35 0 (.F 22 65 76 (.C [(80,18,4,55,29),(11,37,58,15,77),(33,59,98,44,87)] [])
  (.D 98 59 (.S1 87 0 (.S1 98 0 (.M [(4,58),(18,80),(15,29)])))))) (.M
  [(4,18),(11,37),(15,29),(33,65),(44,76),(55,98)]))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_5 : verify R2 cert_g2_5 0xa5508d34e2ac93156ae944aa50 16 = true := by decide +kernel

private def cert_g2_6 : Cert :=
  .D 83 82 (.S1 83 0 (.F 18 72 80 (.F 71 70 85 (.F 94 15 55 (.B 38 (.S1 60 74 (.S1 42 63 (.D 49 35 (.D 67
  13 (.S1 27 78 (.S1 49 0 (.S1 67 0 (.F 11 25 65 (.F 58 7 101 (.C [(98,36,87,33,47)] [(22,76)]) (.E)) (.S1
  7 58 (.S1 36 0 (.S1 47 101 (.E)))))))))))) (.B 35 (.S1 24 63 (.D 100 27 (.S1 13 52 (.S1 42 0 (.S1 100 0
  (.F 6 7 60 (.B 33 (.S1 22 48 (.D 58 37 (.S1 11 77 (.E)))) (.C [(59,58,37,47,98),(11,65,22,76,77)]
  [(48,87)])) (.C [(87,48,22,76,77)] [(11,65),(37,47)]))))))) (.F 89 27 63 (.F 13 52 67 (.S1 42 74 (.F 24
  25 78 (.F 60 6 59 (.F 49 48 100 (.B 33 (.M [(11,37),(22,36),(58,101),(77,98)]) (.F 7 58 98 (.F 47 37 101
  (.C [(87,36,22,76,77)] [(11,65)]) (.E)) (.S1 11 65 (.S1 22 76 (.E))))) (.F 7 33 98 (.D 65 11 (.S1 36 37
  (.S1 65 0 (.S1 76 77 (.E))))) (.E))) (.S1 100 0 (.F 47 37 48 (.C [(87,36,22,76,77)] [(11,65)]) (.E))))
  (.F 36 22 37 (.D 65 33 (.S1 65 0 (.F 7 6 58 (.D 60 59 (.S1 60 0 (.C [(101,47,48,49,100)] []))) (.E))))
  (.D 100 49 (.S1 100 0 (.M [(6,7),(33,59)])))))) (.B 48 (.S1 100 101 (.M
  [(6,60),(7,98),(11,65),(25,76),(33,59),(36,37)])) (.F 74 60 100 (.F 49 6 59 (.C
  [(7,33,47,37,58),(11,25,76,22,65)] [(36,98),(87,101)]) (.D 47 37 (.S1 47 0 (.M
  [(11,65),(25,76),(22,36)])))) (.F 58 7 37 (.M [(11,65),(25,76),(22,36),(33,87),(47,98)]) (.E))))) (.S1 52
  0 (.S1 60 74 (.S1 67 0 (.C [(87,25,11,65,33)] [(7,58),(22,76),(36,98),(47,101)]))))))) (.S1 11 37 (.F 7 6
  33 (.F 22 48 101 (.F 60 59 74 (.F 42 52 63 (.M [(13,67),(27,78),(24,38),(35,89),(49,100)]) (.E)) (.D 89
  63 (.S1 89 0 (.M [(13,52),(24,67)])))) (.S1 59 60 (.D 89 63 (.S1 42 52 (.S1 13 67 (.E)))))) (.S1 22 48
  (.D 100 74 (.S1 100 0 (.M [(13,52),(24,78),(35,67),(42,63)]))))))) (.F 13 52 67 (.F 89 35 63 (.F 24 25 78
  (.F 74 48 100 (.F 94 15 55 (.C [(7,33,47,37,58),(11,65,22,76,77)] [(36,98),(87,101)]) (.S1 7 33 (.E)))
  (.M [(7,33),(11,37),(15,94),(36,98),(55,65),(76,77)])) (.D 94 55 (.S1 94 0 (.M
  [(7,33),(22,65),(36,37),(47,101),(48,58),(74,100)])))) (.S1 11 65 (.S1 100 0 (.M
  [(7,58),(33,87),(15,94),(47,98),(22,48),(55,76)])))) (.D 89 63 (.S1 89 0 (.F 74 48 100 (.F 94 15 55 (.C
  [(7,33,47,37,58),(11,25,76,22,65)] [(36,98),(87,101)]) (.S1 7 33 (.E))) (.M
  [(7,33),(11,25),(15,94),(36,98),(37,76),(55,65)])))))) (.D 47 15 (.D 85 42 (.S1 47 0 (.S1 60 74 (.S1 85 0
  (.B 77 (.D 52 13 (.S1 24 25 (.S1 52 0 (.S1 55 65 (.S1 22 36 (.M [(27,89),(35,49)])))))) (.C
  [(11,25,76,22,65),(13,27,78,24,67)] [(35,36),(38,52),(49,100),(63,89),(55,87)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_6 : verify R2 cert_g2_6 0x3442ad75ca9c93847a0b44a8c0 16 = true := by decide +kernel

private def cert_g2_7 : Cert :=
  .D 89 35 (.S1 89 0 (.F 67 13 24 (.F 78 52 92 (.B 72 (.S1 7 0 (.F 15 25 94 (.F 20 59 74 (.C
  [(31,70,96,42,85),(4,55,65,44,83)] [(9,60),(48,87),(22,101),(49,100)]) (.S1 9 0 (.D 96 70 (.S1 96 0 (.M
  [(4,55),(22,65),(44,83),(87,101)]))))) (.D 83 44 (.D 65 22 (.S1 65 0 (.S1 83 0 (.D 101 100 (.S1 101 0 (.F
  9 48 60 (.F 20 59 74 (.S1 49 70 (.S1 31 85 (.S1 42 96 (.E)))) (.E)) (.S1 20 0 (.S1 31 85 (.S1 42 96
  (.E))))))))))))) (.F 18 4 44 (.F 40 83 94 (.F 15 25 29 (.B 6 (.C [(100,9,82,31,74)]
  [(22,48),(33,87),(59,98),(42,96),(55,65),(70,71)]) (.F 7 33 98 (.F 55 65 87 (.F 22 48 101 (.B 70 (.M
  [(9,82),(20,59),(42,85),(74,100)]) (.C [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)])) (.M
  [(20,71),(59,60),(31,70),(42,85),(82,96)])) (.B 70 (.M [(9,82),(20,59),(42,85),(74,100)]) (.C
  [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)]))) (.C
  [(22,48,9,100,101),(60,70,71,20,74),(31,82,96,42,85)] []))) (.F 7 6 33 (.D 65 22 (.S1 65 0 (.D 101 100
  (.S1 101 0 (.B 70 (.M [(9,48),(20,82),(59,85),(42,74)]) (.F 49 48 59 (.C
  [(60,9,71,20,74),(31,82,96,42,85)] []) (.S1 31 82 (.S1 42 96 (.E))))))))) (.S1 22 48 (.M
  [(9,71),(31,70),(42,74),(82,96)])))) (.F 25 87 98 (.F 7 6 33 (.D 65 22 (.S1 65 0 (.D 101 100 (.S1 101 0
  (.F 96 42 70 (.F 31 74 85 (.C [(71,9,60,59,20)] [(48,49)]) (.E)) (.S1 9 48 (.E))))))) (.S1 22 48 (.M
  [(9,71),(31,70),(42,96),(74,100)]))) (.S1 22 65 (.C [(96,42,74,31,70)]
  [(6,20),(9,60),(49,100),(71,85)])))) (.D 29 15 (.S1 29 0 (.S1 40 94 (.F 7 6 33 (.F 22 48 101 (.C
  [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)]) (.D 60 59 (.S1 60 0 (.M
  [(20,71),(31,82),(42,85)])))) (.D 71 9 (.S1 22 48 (.S1 71 0 (.D 100 74 (.S1 31 82 (.E)))))))))))) (.D 96
  70 (.S1 96 0 (.C [(74,48,22,101,100),(85,6,7,33,59),(65,44,18,4,55),(83,29,15,94,40)]
  [(25,87),(72,98)])))) (.F 15 29 94 (.F 40 72 83 (.F 18 4 44 (.B 6 (.C [(100,9,82,31,74)]
  [(22,48),(33,87),(59,98),(42,96),(55,65),(70,71)]) (.F 7 33 98 (.F 55 65 87 (.F 22 48 101 (.B 70 (.M
  [(9,82),(20,59),(42,85),(74,100)]) (.C [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)])) (.M
  [(20,71),(59,60),(31,70),(42,85),(82,96)])) (.B 70 (.M [(9,82),(20,59),(42,85),(74,100)]) (.C
  [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)]))) (.C
  [(22,48,9,100,101),(60,70,71,20,74),(31,82,96,42,85)] []))) (.F 7 6 33 (.F 22 48 101 (.C
  [(71,9,60,59,20)] [(31,74),(42,85),(49,100),(82,96)]) (.D 60 59 (.S1 60 0 (.M
  [(20,71),(31,82),(42,85)])))) (.D 71 9 (.S1 22 48 (.S1 71 0 (.D 100 74 (.S1 31 82 (.E)))))))) (.S1 7 0
  (.C [(20,59,49,48,74),(22,65,55,87,101)] [(9,100),(60,70),(31,85),(42,96)]))) (.F 4 18 70 (.F 96 42 82
  (.F 31 74 85 (.F 71 9 20 (.F 60 6 59 (.C [(98,7,33,65,44)] [(22,48),(49,100),(87,101)]) (.S1 100 0 (.M
  [(22,48),(44,65)]))) (.S1 49 0 (.M [(7,33),(22,65),(44,98),(87,101)]))) (.S1 9 0 (.S1 49 0 (.M
  [(7,33),(22,65),(44,98),(87,101)])))) (.S1 71 0 (.F 60 6 59 (.C [(98,7,33,65,44)]
  [(22,48),(49,100),(87,101)]) (.S1 100 0 (.M [(22,48),(44,65)]))))) (.C [(98,7,6,20,59)]
  [(9,82),(48,74),(22,65),(33,87),(42,85),(100,101)])))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_7 : verify R2 cert_g2_7 0x3552ac45ca1893150aa354a2d0 16 = true := by decide +kernel

private def cert_g2_8 : Cert :=
  .S1 100 101 (.F 11 25 65 (.F 96 42 82 (.B 72 (.S1 7 0 (.F 15 36 94 (.C
  [(83,4,55,76,44),(78,24,63,20,52)] [(13,92),(31,85),(35,67),(89,103),(59,60)]) (.D 76 44 (.S1 76 0 (.S1
  83 0 (.C [(67,13,52,78,24),(20,59,85,31,63)] [(60,92),(89,103)])))))) (.F 18 4 44 (.F 40 83 94 (.F 15 29
  36 (.F 55 76 98 (.F 7 6 33 (.B 52 (.M [(24,63),(35,67),(59,60),(71,85)]) (.F 13 67 92 (.M
  [(20,71),(59,60),(24,63),(31,85),(35,78),(89,103)]) (.D 103 89 (.S1 103 0 (.M [(20,59),(31,63)]))))) (.M
  [(13,52),(24,78),(35,67),(71,92),(89,103),(31,63)])) (.B 52 (.M [(6,60),(24,63),(35,67),(71,85)]) (.F 13
  67 92 (.M [(6,60),(20,71),(24,63),(31,85),(35,78),(89,103)]) (.D 103 89 (.S1 103 0 (.M
  [(6,20),(31,63)])))))) (.D 76 33 (.D 7 6 (.S1 7 0 (.S1 76 0 (.F 67 13 24 (.F 78 52 92 (.C
  [(89,63,20,71,103)] [(31,85),(59,60)]) (.S1 59 85 (.E))) (.S1 31 85 (.D 71 20 (.S1 59 60 (.E))))))))))
  (.D 76 33 (.S1 76 0 (.F 7 6 98 (.D 36 35 (.S1 36 0 (.F 67 13 24 (.F 78 52 92 (.C [(89,63,20,71,103)]
  [(31,85),(59,60)]) (.S1 59 85 (.E))) (.S1 31 85 (.D 71 20 (.S1 59 60 (.E))))))) (.M
  [(13,52),(24,78),(35,67),(71,92),(89,103),(31,63)]))))) (.D 29 15 (.S1 29 0 (.S1 40 94 (.F 7 6 33 (.B 52
  (.M [(24,63),(35,67),(59,60),(71,85)]) (.F 13 67 92 (.M
  [(20,71),(59,60),(24,63),(31,85),(35,78),(89,103)]) (.D 103 89 (.S1 103 0 (.M [(20,59),(31,63)]))))) (.M
  [(13,52),(24,78),(35,67),(71,92),(89,103),(31,63)]))))))) (.S1 13 67 (.S1 24 78 (.D 89 35 (.S1 40 94 (.S1
  71 0 (.S1 89 0 (.F 6 7 60 (.C [(55,4,18,44,76)] [(15,29),(33,59),(36,98)]) (.M
  [(4,18),(15,36),(29,55),(44,76)]))))))))) (.D 7 6 (.S1 7 0 (.D 67 13 (.S1 18 72 (.S1 29 83 (.S1 36 0 (.S1
  40 94 (.S1 67 0 (.F 78 52 92 (.F 60 59 103 (.D 89 63 (.S1 89 0 (.C [(96,42,85,31,82)] [(20,71)]))) (.S1
  31 63 (.E))) (.S1 59 85 (.E))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_8 : verify R2 cert_g2_8 0xb5522c518a9890151aa314a8d0 16 = true := by decide +kernel

private def cert_g2_9 : Cert :=
  .F 11 25 65 (.F 22 36 76 (.F 33 47 87 (.F 40 83 94 (.F 80 18 29 (.F 4 55 58 (.S1 15 69 (.S1 44 98 (.F 96
  42 82 (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35 89 (.E)))) (.E)) (.S1 35 67
  (.E))) (.S1 89 103 (.M [(13,67),(24,78)]))) (.S1 13 67 (.S1 24 78 (.S1 35 89 (.E))))))) (.C
  [(96,42,52,9,82),(13,67,24,78,92)] [(31,63),(35,89),(74,100),(71,103)])) (.S1 58 0 (.S1 98 0 (.F 96 42 82
  (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35 89 (.E)))) (.E)) (.S1 35 67 (.E)))
  (.S1 89 103 (.M [(13,67),(24,78)]))) (.S1 13 67 (.S1 24 78 (.S1 35 89 (.E)))))))) (.S1 18 0 (.D 96 42
  (.S1 58 0 (.S1 96 0 (.S1 98 0 (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35 89
  (.E)))) (.E)) (.S1 35 67 (.E))) (.S1 89 103 (.M [(13,67),(24,78)]))))))))) (.S1 58 0 (.F 18 69 80 (.S1 29
  83 (.S1 40 94 (.F 96 42 82 (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35 89
  (.E)))) (.E)) (.S1 35 67 (.E))) (.S1 89 103 (.M [(13,67),(24,78)]))) (.S1 13 67 (.S1 24 78 (.S1 35 89
  (.E))))))) (.S1 40 0 (.F 96 42 82 (.F 100 9 74 (.F 31 52 63 (.F 13 67 92 (.S1 71 103 (.S1 24 78 (.S1 35
  89 (.E)))) (.E)) (.S1 35 67 (.E))) (.S1 89 103 (.M [(13,67),(24,78)]))) (.S1 13 67 (.S1 24 78 (.S1 35 89
  (.E))))))))) (.S1 47 0 (.S1 58 0 (.F 18 69 80 (.S1 29 83 (.S1 40 94 (.F 67 13 24 (.C
  [(78,52,9,71,92),(89,63,31,82,103)] [(42,96),(74,100)]) (.D 71 9 (.S1 71 0 (.D 100 74 (.S1 31 82 (.S1 42
  96 (.E))))))))) (.S1 40 0 (.F 67 13 24 (.C [(78,52,9,71,92),(89,63,31,82,103)] [(42,96),(74,100)]) (.D 71
  9 (.S1 71 0 (.D 100 74 (.S1 31 82 (.S1 42 96 (.E)))))))))))) (.D 67 13 (.S1 36 0 (.S1 47 0 (.S1 58 0 (.S1
  67 0 (.C [(94,40,83,29,80),(78,52,9,71,92),(89,63,31,82,103)] [(18,69),(42,96),(74,100)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_9 : verify R2 cert_g2_9 0x95528d54aa8490951aa344aa10 16 = true := by decide +kernel

private def cert_g2_10 : Cert :=
  .D 67 13 (.D 36 22 (.D 47 33 (.S1 36 0 (.S1 47 0 (.S1 67 0 (.F 65 44 55 (.F 58 7 72 (.F 18 69 80 (.S1 29
  83 (.S1 40 94 (.F 96 42 82 (.F 85 31 71 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9
  60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))) (.D 78 27 (.D 89 38 (.S1
  49 100 (.E))))) (.D 78 27 (.D 89 38 (.S1 49 100 (.E))))))) (.S1 40 0 (.F 96 42 82 (.F 85 31 71 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E))
  (.S1 27 78 (.S1 38 92 (.E))))) (.D 78 27 (.D 89 38 (.S1 49 100 (.E))))) (.D 78 27 (.D 89 38 (.S1 49 100
  (.E))))))) (.D 96 42 (.D 85 31 (.S1 83 0 (.S1 85 0 (.S1 94 0 (.S1 96 0 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E))
  (.S1 27 78 (.S1 38 92 (.E)))))))))))) (.S1 7 80 (.S1 40 72 (.F 96 42 82 (.F 85 31 71 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.C [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)])) (.D 78 27
  (.D 89 38 (.E)))) (.D 78 27 (.D 89 38 (.E))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_10 : verify R2 cert_g2_10 0x91522d45aa94929552a8542280 16 = true := by decide +kernel

private def cert_g2_tail : Cert :=
  .S1 11 65 (.D 96 42 (.S1 96 0 (.F 22 36 76 (.F 85 31 71 (.B 35 (.F 20 52 63 (.F 13 27 92 (.D 100 38 (.S1
  24 103 (.S1 60 0 (.S1 100 0 (.B 55 (.C [(83,40,72,18,44)] [(7,80),(33,47),(15,58)]) (.F 87 33 44 (.B 15
  (.M [(4,18),(7,80),(40,83),(72,98)]) (.F 47 4 98 (.C [(58,7,69,18,72),(29,80,94,40,83)] []) (.S1 29 80
  (.S1 40 94 (.E))))) (.S1 4 0 (.D 69 15 (.S1 29 80 (.S1 40 94 (.E))))))))))) (.S1 24 103 (.B 55 (.M
  [(7,33),(15,47),(18,80),(44,58),(40,72)]) (.F 87 33 44 (.B 15 (.M [(4,18),(7,80),(40,83),(72,98)]) (.C
  [(69,7,58,4,18)] [(29,72),(40,83),(47,98),(80,94)])) (.S1 4 0 (.D 69 15 (.S1 29 80 (.E)))))))) (.S1 27
  100 (.S1 60 92 (.B 55 (.M [(7,33),(15,47),(18,80),(44,58),(40,72)]) (.F 87 33 44 (.B 15 (.M
  [(4,18),(7,80),(40,83),(72,98)]) (.C [(69,7,58,4,18)] [(29,72),(40,83),(47,98),(80,94)])) (.S1 4 0 (.D 69
  15 (.S1 29 80 (.E))))))))) (.F 67 13 24 (.B 55 (.F 15 47 58 (.F 7 33 80 (.F 18 44 72 (.S1 40 83 (.B 52
  (.M [(27,89),(49,63),(60,92),(74,100)]) (.C [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)]))) (.B
  52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.C [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)])))
  (.S1 40 83 (.S1 44 0 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E)))))))) (.S1 18 80 (.S1 40 83 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.C [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)]))))) (.F 87
  33 44 (.B 15 (.F 4 18 83 (.D 80 7 (.S1 40 72 (.S1 80 0 (.S1 98 0 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E))
  (.S1 27 78 (.S1 38 92 (.E))))))))) (.S1 7 98 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.C
  [(103,49,63,9,60)] [(20,74),(27,100),(78,92),(38,89)])))) (.F 47 4 98 (.F 58 7 72 (.F 18 69 80 (.S1 29 83
  (.S1 40 94 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))))) (.S1 40 0 (.B 52 (.M
  [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E))
  (.S1 27 78 (.S1 38 92 (.E))))))) (.S1 83 0 (.S1 94 0 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F
  20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E)))))))) (.S1 29
  80 (.S1 40 94 (.S1 69 0 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E)))))))))) (.S1 4 0 (.D 69 15 (.S1 29 80
  (.S1 40 94 (.S1 69 0 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E)))))))))))) (.S1 20 74 (.D 60 9 (.S1 49
  100 (.S1 60 0 (.S1 89 0 (.B 55 (.C [(83,40,72,18,44)] [(7,80),(33,47),(15,58)]) (.F 87 33 44 (.B 15 (.M
  [(4,18),(7,80),(40,83),(72,98)]) (.F 47 4 98 (.C [(58,7,69,18,72),(29,80,94,40,83)] []) (.S1 29 80 (.S1
  40 94 (.E))))) (.S1 4 0 (.D 69 15 (.S1 29 80 (.S1 40 94 (.E)))))))))))))) (.S1 60 0 (.F 13 27 67 (.F 24
  38 78 (.D 89 35 (.S1 49 100 (.S1 89 0 (.F 40 83 94 (.B 7 (.M [(4,18),(15,47),(29,55),(44,87)]) (.F 33 47
  87 (.F 80 18 29 (.C [(69,15,58,4,55)] [(44,98)]) (.E)) (.D 69 18 (.S1 29 80 (.E))))) (.D 58 7 (.S1 18 0
  (.D 87 33 (.S1 47 98 (.E))))))))) (.S1 49 0 (.F 40 83 94 (.B 7 (.M [(4,18),(15,47),(29,55),(44,87)]) (.F
  33 47 87 (.F 80 18 29 (.C [(69,15,58,4,55)] [(44,98)]) (.E)) (.D 69 18 (.S1 29 80 (.E))))) (.D 58 7 (.S1
  18 0 (.D 87 33 (.S1 47 98 (.E)))))))) (.S1 38 0 (.S1 49 0 (.F 40 83 94 (.B 7 (.M
  [(4,18),(15,47),(29,55),(44,87)]) (.F 33 47 87 (.F 80 18 29 (.C [(69,15,58,4,55)] [(44,98)]) (.E)) (.D 69
  18 (.S1 29 80 (.E))))) (.D 58 7 (.S1 18 0 (.D 87 33 (.S1 47 98 (.E))))))))))) (.S1 47 0 (.F 58 7 72 (.F
  18 69 80 (.S1 29 83 (.S1 40 94 (.F 67 13 24 (.F 85 31 71 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)])
  (.F 20 63 74 (.F 9 60 100 (.C [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))) (.D 78
  27 (.D 89 38 (.S1 49 100 (.E))))) (.S1 49 100 (.S1 89 0 (.C [(85,31,74,20,71)] [(9,60)])))))) (.S1 40 0
  (.F 67 13 24 (.F 85 31 71 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))) (.D 78 27 (.D 89 38 (.S1 49 100
  (.E))))) (.S1 49 100 (.S1 89 0 (.C [(85,31,74,20,71)] [(9,60)])))))) (.D 85 31 (.S1 83 0 (.S1 85 0 (.S1
  94 0 (.F 67 13 24 (.B 52 (.M [(27,89),(49,63),(60,92),(74,100)]) (.F 20 63 74 (.F 9 60 100 (.C
  [(103,49,92,38,89)] [(27,78)]) (.E)) (.S1 27 78 (.S1 38 92 (.E))))) (.S1 20 74 (.D 60 9 (.S1 49 100
  (.E))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g2_tail : verify R2 cert_g2_tail 0x9552a955aa9492955aa954aa90 17 = true := by decide +kernel

private lemma P_g2 : P R2 0xfd57ad75eabe97d57aeb5eabf0 17 := by
  have hinv_0 : ∀ x : Fin 105, (0xfd57ad75eabe97d57aeb5eabf0 : ℕ).testBit (invG 2 x).val = (0xfd57ad75eabe97d57aeb5eabf0 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R2 (clrv R2 0xfd57ad75eabe97d57aeb5eabf0 5) 16 := by
    have heq : clrv R2 0xfd57ad75eabe97d57aeb5eabf0 5 = 0xec55ad3562b696c55a6b562b80 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_0
  have hrem_0 : rem2 0xfd57ad75eabe97d57aeb5eabf0 5 (invG 2 ⟨5, by omega⟩).val = 0xbd57ad75eabe97d57aeb5eabd0 := by decide +kernel
  have hinv_1 : ∀ x : Fin 105, (0xbd57ad75eabe97d57aeb5eabd0 : ℕ).testBit (invG 2 x).val = (0xbd57ad75eabe97d57aeb5eabd0 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R2 (clrv R2 0xbd57ad75eabe97d57aeb5eabd0 8) 16 := by
    have heq : clrv R2 0xbd57ad75eabe97d57aeb5eabd0 8 = 0x35472d71aab697547acb1aa850 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_1
  have hrem_1 : rem2 0xbd57ad75eabe97d57aeb5eabd0 8 (invG 2 ⟨8, by omega⟩).val = 0xb557ad75eabe97d57aeb5eaad0 := by decide +kernel
  have hinv_2 : ∀ x : Fin 105, (0xb557ad75eabe97d57aeb5eaad0 : ℕ).testBit (invG 2 x).val = (0xb557ad75eabe97d57aeb5eaad0 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R2 (clrv R2 0xb557ad75eabe97d57aeb5eaad0 50) 16 := by
    have heq : clrv R2 0xb557ad75eabe97d57aeb5eaad0 50 = 0x9555a9656aae91d46aca5aa250 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_2
  have hrem_2 : rem2 0xb557ad75eabe97d57aeb5eaad0 50 (invG 2 ⟨50, by omega⟩).val = 0xb557ad75eabc93d57aeb5eaad0 := by decide +kernel
  have hinv_3 : ∀ x : Fin 105, (0xb557ad75eabc93d57aeb5eaad0 : ℕ).testBit (invG 2 x).val = (0xb557ad75eabc93d57aeb5eaad0 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R2 (clrv R2 0xb557ad75eabc93d57aeb5eaad0 17) 16 := by
    have heq : clrv R2 0xb557ad75eabc93d57aeb5eaad0 17 = 0x9453a5756aac91d53a6358aa50 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_3
  have hrem_3 : rem2 0xb557ad75eabc93d57aeb5eaad0 17 (invG 2 ⟨17, by omega⟩).val = 0xb553ad75eabc93d57aeb5caad0 := by decide +kernel
  have hinv_4 : ∀ x : Fin 105, (0xb553ad75eabc93d57aeb5caad0 : ℕ).testBit (invG 2 x).val = (0xb553ad75eabc93d57aeb5caad0 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R2 (clrv R2 0xb553ad75eabc93d57aeb5caad0 19) 16 := by
    have heq : clrv R2 0xb553ad75eabc93d57aeb5caad0 19 = 0x31438d75aab893d478cb40a8d0 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_4
  have hrem_4 : rem2 0xb553ad75eabc93d57aeb5caad0 19 (invG 2 ⟨19, by omega⟩).val = 0xb552ad75eabc93d57aeb54aad0 := by decide +kernel
  have hinv_5 : ∀ x : Fin 105, (0xb552ad75eabc93d57aeb54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad75eabc93d57aeb54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R2 (clrv R2 0xb552ad75eabc93d57aeb54aad0 46) 16 := by
    have heq : clrv R2 0xb552ad75eabc93d57aeb54aad0 46 = 0xa5508d34e2ac93156ae944aa50 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_5
  have hrem_5 : rem2 0xb552ad75eabc93d57aeb54aad0 46 (invG 2 ⟨46, by omega⟩).val = 0xb552ad75ea9c93957aeb54aad0 := by decide +kernel
  have hinv_6 : ∀ x : Fin 105, (0xb552ad75ea9c93957aeb54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad75ea9c93957aeb54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R2 (clrv R2 0xb552ad75ea9c93957aeb54aad0 30) 16 := by
    have heq : clrv R2 0xb552ad75ea9c93957aeb54aad0 30 = 0x3442ad75ca9c93847a0b44a8c0 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_6
  have hrem_6 : rem2 0xb552ad75ea9c93957aeb54aad0 30 (invG 2 ⟨30, by omega⟩).val = 0xb552ad55ea9c93957aab54aad0 := by decide +kernel
  have hinv_7 : ∀ x : Fin 105, (0xb552ad55ea9c93957aab54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad55ea9c93957aab54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R2 (clrv R2 0xb552ad55ea9c93957aab54aad0 37) 16 := by
    have heq : clrv R2 0xb552ad55ea9c93957aab54aad0 37 = 0x3552ac45ca1893150aa354a2d0 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_7
  have hrem_7 : rem2 0xb552ad55ea9c93957aab54aad0 37 (invG 2 ⟨37, by omega⟩).val = 0xb552ad55aa9c93955aab54aad0 := by decide +kernel
  have hinv_8 : ∀ x : Fin 105, (0xb552ad55aa9c93955aab54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad55aa9c93955aab54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R2 (clrv R2 0xb552ad55aa9c93955aab54aad0 48) 16 := by
    have heq : clrv R2 0xb552ad55aa9c93955aab54aad0 48 = 0xb5522c518a9890151aa314a8d0 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_8
  have hrem_8 : rem2 0xb552ad55aa9c93955aab54aad0 48 (invG 2 ⟨48, by omega⟩).val = 0xb552ad55aa9492955aab54aad0 := by decide +kernel
  have hinv_9 : ∀ x : Fin 105, (0xb552ad55aa9492955aab54aad0 : ℕ).testBit (invG 2 x).val = (0xb552ad55aa9492955aab54aad0 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R2 (clrv R2 0xb552ad55aa9492955aab54aad0 6) 16 := by
    have heq : clrv R2 0xb552ad55aa9492955aab54aad0 6 = 0x95528d54aa8490951aa344aa10 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_9
  have hrem_9 : rem2 0xb552ad55aa9492955aab54aad0 6 (invG 2 ⟨6, by omega⟩).val = 0x9552ad55aa9492955aab54aa90 := by decide +kernel
  have hinv_10 : ∀ x : Fin 105, (0x9552ad55aa9492955aab54aa90 : ℕ).testBit (invG 2 x).val = (0x9552ad55aa9492955aab54aa90 : ℕ).testBit x.val := by decide +kernel
  have hin_10 : P R2 (clrv R2 0x9552ad55aa9492955aab54aa90 25) 16 := by
    have heq : clrv R2 0x9552ad55aa9492955aab54aa90 25 = 0x91522d45aa94929552a8542280 := by decide +kernel
    rw [heq]; exact verify_sound R2_symm R2_irrefl _ _ _ ok_g2_10
  have hrem_10 : rem2 0x9552ad55aa9492955aab54aa90 25 (invG 2 ⟨25, by omega⟩).val = 0x9552a955aa9492955aa954aa90 := by decide +kernel
  have htail : P R2 0x9552a955aa9492955aa954aa90 17 := verify_sound R2_symm R2_irrefl _ _ _ ok_g2_tail
  have hp_10 : P R2 0x9552ad55aa9492955aab54aa90 17 := P_sym_step (by omega) R2_inv2 _ 25 16 (by omega) hinv_10 hin_10 (by rw [hrem_10]; exact htail)
  have hp_9 : P R2 0xb552ad55aa9492955aab54aad0 17 := P_sym_step (by omega) R2_inv2 _ 6 16 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact hp_10)
  have hp_8 : P R2 0xb552ad55aa9c93955aab54aad0 17 := P_sym_step (by omega) R2_inv2 _ 48 16 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R2 0xb552ad55ea9c93957aab54aad0 17 := P_sym_step (by omega) R2_inv2 _ 37 16 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R2 0xb552ad75ea9c93957aeb54aad0 17 := P_sym_step (by omega) R2_inv2 _ 30 16 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R2 0xb552ad75eabc93d57aeb54aad0 17 := P_sym_step (by omega) R2_inv2 _ 46 16 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R2 0xb553ad75eabc93d57aeb5caad0 17 := P_sym_step (by omega) R2_inv2 _ 19 16 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R2 0xb557ad75eabc93d57aeb5eaad0 17 := P_sym_step (by omega) R2_inv2 _ 17 16 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R2 0xb557ad75eabe97d57aeb5eaad0 17 := P_sym_step (by omega) R2_inv2 _ 50 16 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R2 0xbd57ad75eabe97d57aeb5eabd0 17 := P_sym_step (by omega) R2_inv2 _ 8 16 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R2 0xfd57ad75eabe97d57aeb5eabf0 17 := P_sym_step (by omega) R2_inv2 _ 5 16 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Certificates for minimum cyclic gap `g = 3` (`cap = 16`, 16 spine steps). -/

private def cert_g3_0 : Cert :=
  .B 38 (.F 49 47 50 (.F 61 18 22 (.D 102 101 (.S1 102 0 (.F 80 78 90 (.F 27 25 53 (.C
  [(97,31,33,34,96),(68,58,15,16,67),(44,45,99,85,83)] [(20,74),(55,56),(72,86)]) (.S1 16 0 (.M
  [(20,34),(31,33),(44,45),(56,58),(72,86),(83,97)]))) (.S1 15 25 (.D 67 53 (.D 56 55 (.S1 56 0 (.S1 67 0
  (.C [(97,31,33,34,96)] [(20,74),(44,45),(72,86),(83,85)]))))))))) (.D 90 58 (.S1 83 85 (.S1 86 96 (.S1 90
  0 (.M [(15,25),(27,53),(31,74),(33,34),(55,56),(45,99),(67,68)])))))) (.D 22 20 (.S1 22 0 (.S1 25 27 (.D
  80 78 (.S1 80 0 (.S1 102 0 (.M [(16,55),(31,74),(34,44),(53,67),(56,99),(58,72),(83,85),(96,97)]))))))))
  (.B 99 (.D 77 34 (.S1 77 0 (.F 31 70 74 (.B 18 (.S1 40 83 (.M
  [(6,27),(12,22),(25,64),(36,68),(47,49),(53,55),(58,59),(86,96),(90,92)])) (.B 90 (.D 68 25 (.S1 68 0 (.M
  [(12,96),(22,61),(16,55),(27,53),(40,50),(44,83),(49,59),(72,86),(81,102)]))) (.F 28 27 49 (.F 25 64 68
  (.C [(6,16,59,58,72),(44,12,55,81,83),(22,36,50,40,61)] [(47,86),(53,96),(92,102)]) (.D 86 72 (.S1 86 0
  (.M [(12,22),(16,55),(40,61),(44,83),(53,92),(59,80),(81,102)])))) (.S1 16 55 (.S1 64 96 (.D 86 72 (.S1
  80 0 (.S1 86 0 (.M [(12,22),(36,102),(40,61),(44,83),(58,68)]))))))))) (.S1 6 90 (.D 28 18 (.S1 25 0 (.S1
  28 0 (.D 86 47 (.S1 55 81 (.D 83 40 (.D 50 36 (.S1 22 61 (.E))))))))))))) (.B 6 (.D 89 50 (.S1 89 0 (.F
  25 15 64 (.F 28 18 67 (.F 86 47 96 (.B 12 (.S1 31 70 (.S1 53 92 (.M
  [(34,36),(37,58),(40,61),(56,77),(59,80),(81,83)]))) (.F 22 36 61 (.F 37 58 80 (.C [(92,53,55,81,102)]
  [(31,74),(33,59),(34,44),(40,83),(56,70),(77,78)]) (.D 77 34 (.D 33 31 (.S1 33 0 (.D 83 40 (.D 55 53
  (.E))))))) (.D 33 31 (.S1 33 0 (.D 74 53 (.S1 74 0 (.D 92 78 (.D 77 56 (.D 58 44 (.S1 55 81 (.S1 58 0
  (.S1 70 80 (.E))))))))))))) (.S1 22 36 (.S1 31 74 (.M
  [(40,83),(44,58),(55,56),(59,80),(77,78),(81,102)])))) (.S1 40 83 (.D 92 78 (.S1 92 0 (.M
  [(12,74),(22,36),(31,70),(33,34),(37,47),(55,56),(58,59),(86,96)]))))) (.S1 37 80 (.S1 86 0 (.C
  [(22,12,33,59,61)] [(18,28),(31,70),(34,44),(40,83),(53,67),(55,56),(92,102)])))))) (.B 59 (.F 37 36 47
  (.F 22 12 101 (.F 86 72 96 (.F 40 50 83 (.C [(89,68,25,64,90),(15,77,34,55,81)]
  [(18,44),(28,67),(31,97),(53,74),(78,92),(56,70)]) (.M
  [(15,25),(28,67),(31,70),(34,55),(53,74),(56,77),(68,78),(90,92)])) (.S1 31 0 (.S1 44 83 (.S1 50 89 (.M
  [(15,25),(28,67),(55,81),(56,77),(68,78),(90,92)]))))) (.S1 34 77 (.S1 56 70 (.S1 31 97 (.S1 18 72 (.S1
  40 83 (.S1 86 0 (.M [(15,25),(53,92),(67,81),(64,90),(68,89)])))))))) (.S1 25 64 (.S1 89 0 (.M
  [(12,44),(18,28),(31,74),(70,96),(40,72),(53,55),(56,77),(67,81),(78,92),(83,97)])))) (.B 70 (.F 25 15 64
  (.F 89 50 90 (.F 40 61 83 (.C [(81,55,34,77,67),(28,18,20,22,101)]
  [(12,33),(36,37),(45,47),(53,74),(58,97),(78,92),(85,86)]) (.D 86 20 (.S1 86 0 (.M
  [(12,33),(28,101),(67,77),(34,36),(37,58),(45,55),(53,74),(78,92)])))) (.D 61 22 (.S1 37 0 (.S1 61 0 (.D
  97 83 (.S1 97 0 (.M [(12,33),(20,34),(45,55),(53,74),(67,81),(77,78),(85,86)]))))))) (.D 86 20 (.S1 37 0
  (.S1 45 55 (.D 34 33 (.S1 12 22 (.D 101 28 (.S1 34 0 (.D 67 53 (.S1 67 0 (.S1 86 0 (.S1 89 0 (.S1 92 0
  (.S1 101 0 (.M [(18,61),(40,83)]))))))))))))))) (.B 47 (.F 25 27 64 (.F 28 18 67 (.C
  [(80,78,12,55,81),(56,58,44,34,77),(96,53,74,31,97)] [(16,89),(20,22),(36,50),(40,72),(83,85),(92,102)])
  (.S1 40 83 (.D 58 56 (.S1 58 0 (.D 92 78 (.S1 89 0 (.S1 92 0 (.M
  [(12,85),(22,36),(31,74),(34,55)])))))))) (.D 80 18 (.S1 31 97 (.S1 80 0 (.S1 92 102 (.M
  [(12,55),(22,36),(16,67),(20,34),(40,72),(44,58),(56,77)])))))) (.B 18 (.S1 40 83 (.F 49 81 92 (.F 86 85
  96 (.C [(101,22,36,15,58),(56,55,12,78,77)] [(25,68),(27,37),(31,45),(33,34),(53,67),(64,74),(89,90)])
  (.S1 33 0 (.S1 55 56 (.S1 74 0 (.M [(15,25),(22,36),(27,37),(58,101),(68,78),(67,77),(89,90)]))))) (.D 89
  68 (.S1 25 64 (.S1 89 0 (.M [(12,74),(22,101),(31,33),(34,36),(37,58),(45,96),(85,86),(56,77)])))))) (.F
  61 22 40 (.B 58 (.F 25 27 64 (.C [(28,49,92,53,67),(80,78,12,55,81),(33,31,45,77,34)]
  [(16,89),(20,74),(36,50),(83,85),(86,96)]) (.D 86 20 (.S1 49 92 (.D 102 36 (.S1 80 0 (.S1 83 0 (.S1 86 0
  (.S1 102 0 (.M [(12,33),(16,55),(31,45),(34,77)]))))))))) (.F 56 55 77 (.B 64 (.C
  [(97,31,45,44,83),(20,34,33,72,86),(15,16,37,27,81),(49,28,67,53,92)] [(36,102),(68,89),(80,101)]) (.B 27
  (.C [(15,16,67,68,36),(49,50,101,102,92)]
  [(12,33),(20,34),(31,45),(44,83),(72,74),(80,90),(85,86),(96,97)]) (.F 25 15 68 (.B 85 (.S1 20 74 (.S1 33
  72 (.S1 44 45 (.S1 96 97 (.B 90 (.D 37 16 (.S1 37 0 (.S1 67 81 (.S1 49 50 (.E))))) (.M
  [(16,89),(28,49),(36,37),(50,101),(67,81),(78,80),(92,102)])))))) (.B 96 (.S1 20 74 (.S1 31 33 (.S1 44 83
  (.S1 72 0 (.B 90 (.D 37 16 (.S1 37 0 (.S1 67 81 (.S1 49 50 (.E))))) (.M
  [(16,89),(28,49),(36,37),(50,101),(67,81),(78,80),(92,102)])))))) (.F 45 31 44 (.D 97 83 (.S1 97 0 (.C
  [(92,49,28,67,53),(81,80,37,36,102),(34,20,74,12,33)] [(16,78),(50,101),(89,90),(72,86)]))) (.S1 20 86
  (.S1 72 0 (.M [(16,37),(28,101),(49,92),(36,50),(53,67),(78,80),(81,102),(89,90)])))))) (.S1 37 80 (.C
  [(50,49,92,102,101),(20,34,33,12,74)] [(28,90),(31,45),(44,83),(53,85),(72,86),(96,97)]))))) (.S1 44 83
  (.C [(20,74,31,85,86),(25,27,28,90,64)] [(33,72),(36,37),(49,50),(68,89),(80,101),(92,102),(96,97)]))))
  (.F 33 31 34 (.C [(44,45,55,56,58),(74,53,27,25,64),(37,16,15,81,80),(89,68,67,28,90)]
  [(49,92),(77,78),(85,86),(96,97)]) (.S1 56 58 (.S1 86 0 (.M
  [(15,16),(25,27),(28,49),(37,80),(53,67),(64,78),(68,89),(90,92)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_0 : verify R3 cert_g3_0 0x6b166b65592da6b1769a559040 16 = true := by decide +kernel

private def cert_g3_1 : Cert :=
  .B 88 (.F 11 25 50 (.F 60 58 61 (.D 68 47 (.S1 68 0 (.F 8 7 18 (.F 16 30 55 (.C
  [(44,23,96,97,83),(19,20,41,31,33)] [(27,93),(53,63),(71,72),(75,85),(80,101)]) (.S1 27 93 (.S1 63 0 (.S1
  80 101 (.S1 75 85 (.S1 19 33 (.D 72 71 (.E)))))))) (.S1 71 85 (.D 101 75 (.S1 83 93 (.S1 101 0 (.M
  [(23,55),(27,41),(30,31),(53,63)])))))))) (.S1 8 0 (.D 80 41 (.S1 20 30 (.S1 16 55 (.S1 27 53 (.E)))))))
  (.S1 8 47 (.D 80 41 (.S1 80 0 (.M
  [(16,30),(19,20),(31,85),(33,72),(44,58),(53,55),(61,63),(75,96),(83,97)]))))) (.B 20 (.F 8 7 47 (.F 56
  55 58 (.D 72 33 (.S1 72 0 (.C [(15,16,67,68,25),(60,50,49,75,61),(11,90,80,101,102),(23,44,45,31,85)]
  [(27,78),(53,96),(83,97)]))) (.D 102 11 (.S1 25 27 (.D 33 31 (.S1 33 0 (.D 50 49 (.S1 50 0 (.S1 61 75
  (.E))))))))) (.S1 11 25 (.D 56 55 (.S1 56 0 (.S1 60 0 (.S1 72 0 (.M
  [(16,67),(23,44),(27,53),(31,85),(75,96),(83,97)]))))))) (.B 58 (.F 83 85 93 (.F 86 47 96 (.F 30 16 31
  (.C [(33,23,22,8,34),(74,53,63,49,75)] [(11,102),(25,27),(18,50),(41,67),(45,55),(61,71),(78,80)]) (.D 34
  8 (.D 53 27 (.S1 34 0 (.S1 53 0 (.S1 80 0 (.M [(11,102),(22,61),(23,25),(49,75),(50,71)]))))))) (.S1 22 0
  (.D 74 31 (.D 71 50 (.S1 63 102 (.S1 11 25 (.S1 71 0 (.S1 74 0 (.M
  [(16,67),(18,80),(27,78),(41,55)]))))))))) (.D 22 8 (.D 25 11 (.S1 22 0 (.S1 25 0 (.S1 33 47 (.S1 49 63
  (.D 102 18 (.S1 74 0 (.S1 102 0 (.M [(16,30),(41,55),(45,96),(78,80)]))))))))))) (.F 56 30 55 (.B 18 (.C
  [(7,33,23,85,86),(11,25,15,47,90),(34,60,74,53,96),(68,67,41,27,78)]
  [(22,101),(31,63),(45,71),(49,75),(83,93)]) (.B 47 (.S1 19 85 (.S1 22 23 (.F 16 67 78 (.F 25 11 27 (.C
  [(44,34,96,97,83)] [(7,102),(50,60),(31,93),(41,80),(53,63),(74,75),(71,72)]) (.S1 7 80 (.D 63 31 (.S1 63
  0 (.M [(34,44),(60,74),(71,72),(75,96),(83,97)]))))) (.D 25 11 (.S1 25 0 (.M
  [(7,50),(31,63),(34,44),(60,74),(71,72),(75,96),(83,97)])))))) (.F 90 11 80 (.B 85 (.S1 44 45 (.S1 96 97
  (.C [(33,7,8,74,72),(22,61,60,50,101),(93,27,25,68,67)] [(15,41),(16,78),(49,63)]))) (.F 19 33 45 (.B 61
  (.C [(8,34,44,23,74),(15,16,67,68,25)] [(27,78),(31,41),(49,50),(53,96),(72,86),(101,102),(83,97)]) (.B
  74 (.S1 22 101 (.C [(102,7,50,49,63)] [(15,16),(25,27),(34,44),(41,67),(68,78),(71,97),(83,93),(86,96)]))
  (.B 93 (.D 41 15 (.S1 16 78 (.D 68 25 (.S1 41 0 (.S1 68 0 (.S1 71 97 (.C [(102,7,8,22,23)]
  [(34,44),(49,63),(53,96),(60,86),(75,101)]))))))) (.F 72 71 86 (.F 60 34 50 (.F 7 8 102 (.C
  [(22,23,49,75,101),(63,31,41,27,53)] [(15,25),(16,78),(44,83),(96,97),(67,68)]) (.S1 44 83 (.S1 49 75 (.M
  [(15,16),(25,27),(31,41),(53,67),(68,78),(96,97)])))) (.S1 22 23 (.D 102 63 (.S1 75 0 (.S1 83 97 (.S1 31
  41 (.S1 102 0 (.M [(15,16),(25,27),(53,67),(68,78)])))))))) (.D 83 44 (.D 34 8 (.S1 34 0 (.S1 83 0 (.C
  [(102,23,49,75,101),(31,41,27,53,63)] [(15,25),(16,78),(67,68)]))))))))) (.D 86 60 (.D 97 83 (.S1 86 0
  (.S1 97 0 (.C [(8,22,61,75,74),(49,50,101,102,63)] [(15,41),(16,78),(25,68),(27,93),(53,67)]))))))) (.S1
  15 16 (.D 68 67 (.S1 68 0 (.F 27 53 93 (.C
  [(8,22,23,33,34),(19,45,44,83,85),(49,63,31,74,75),(60,61,71,72,86)] [(96,97)]) (.D 75 49 (.D 86 60 (.D
  97 71 (.S1 75 0 (.S1 86 0 (.S1 97 0 (.M [(8,22),(19,45),(33,34),(23,44)])))))))))))))) (.F 15 25 47 (.F
  27 78 93 (.S1 67 68 (.F 83 85 97 (.F 19 18 33 (.C [(90,11,50,7,80),(8,22,61,60,74),(49,63,102,101,75)]
  [(71,72)]) (.S1 11 90 (.S1 22 101 (.D 63 49 (.D 86 60 (.E)))))) (.M
  [(7,8),(11,50),(22,61),(33,72),(49,63),(60,74),(80,90),(101,102)]))) (.D 90 11 (.S1 90 0 (.M
  [(7,8),(18,97),(19,33),(22,101),(49,75),(63,102),(60,74),(71,85)])))) (.S1 22 0 (.S1 63 102 (.S1 67 93
  (.S1 78 80 (.S1 7 50 (.S1 60 74 (.S1 75 85 (.D 19 18 (.S1 19 0 (.D 72 71 (.E)))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_1 : verify R3 cert_g3_1 0x6325694d98b5a6b206cadd8980 16 = true := by decide +kernel

private def cert_g3_2 : Cert :=
  .B 102 (.F 19 33 58 (.F 22 12 61 (.F 25 15 64 (.F 37 47 80 (.S1 86 96 (.C
  [(71,28,67,93,50),(41,31,30,56,55)] [(34,77),(44,83),(52,78),(53,74),(75,89)])) (.C [(71,28,67,93,50)]
  [(30,96),(31,74),(34,77),(44,83),(52,53),(55,56),(75,89)])) (.D 71 28 (.S1 37 80 (.S1 71 0 (.S1 75 89
  (.S1 86 0 (.M [(30,31),(34,44),(52,53),(55,56),(67,93)]))))))) (.S1 34 77 (.D 56 30 (.S1 28 67 (.S1 37 80
  (.D 89 50 (.D 64 25 (.S1 15 41 (.S1 31 52 (.E)))))))))) (.S1 22 61 (.S1 25 64 (.S1 83 93 (.S1 86 96 (.D
  30 28 (.S1 30 0 (.D 71 50 (.S1 71 0 (.D 89 75 (.D 74 53 (.D 55 41 (.S1 52 78 (.S1 55 0 (.S1 67 77
  (.E)))))))))))))))) (.B 23 (.F 11 12 50 (.F 64 63 78 (.F 52 31 53 (.C
  [(75,36,15,47,61),(59,58,19,18,80),(56,30,28,67,88),(40,41,92,93,83)] [(34,48),(71,81),(86,100)]) (.C
  [(100,34,36,75,61)] [(15,81),(47,86),(18,19),(28,71),(40,83),(48,58),(56,88),(59,80)])) (.D 75 36 (.D 59
  58 (.D 56 30 (.S1 56 0 (.S1 59 0 (.S1 75 0 (.M
  [(15,47),(18,19),(28,67),(34,48),(40,41),(83,93),(86,100),(71,81)])))))))) (.D 75 61 (.S1 75 0 (.D 83 81
  (.S1 83 0 (.M [(15,41),(19,58),(28,67),(30,31),(34,100),(47,86),(53,92),(59,80),(56,88)])))))) (.B 88 (.D
  100 61 (.S1 100 0 (.F 25 11 64 (.F 36 50 75 (.D 77 63 (.S1 77 0 (.F 47 33 48 (.C
  [(96,12,55,81,30),(28,18,19,92,71),(40,41,31,93,83)] [(44,58),(52,53),(59,80)]) (.S1 52 53 (.D 96 30 (.S1
  96 0 (.M [(18,28),(40,41),(44,83),(55,81),(71,92)]))))))) (.S1 28 30 (.D 47 33 (.S1 47 0 (.M
  [(12,44),(19,58),(31,63),(41,92),(53,55),(59,80),(81,83)]))))) (.S1 36 75 (.C
  [(47,33,19,58,48),(52,31,30,92,53)] [(18,44),(28,71),(40,41),(83,93),(55,81),(59,80)]))))) (.B 61 (.D 89
  50 (.S1 86 96 (.S1 89 0 (.F 28 30 67 (.C
  [(83,44,12,55,81),(56,58,37,11,77),(19,33,31,41,92),(52,53,74,64,78)] [(15,25),(34,36),(48,80)]) (.S1 52
  78 (.S1 83 0 (.M [(11,12),(15,36),(25,64),(19,33),(34,55),(37,58),(48,74)]))))))) (.B 50 (.D 22 12 (.D 25
  15 (.S1 22 0 (.S1 25 0 (.F 28 30 67 (.F 83 44 81 (.C [(19,33,31,41,92),(78,77,63,37,80)]
  [(34,100),(55,56),(47,86),(53,74),(58,59),(75,96)]) (.D 59 33 (.S1 56 77 (.S1 59 0 (.S1 78 92 (.D 41 31
  (.S1 41 0 (.M [(37,47),(53,63),(74,75),(86,96)])))))))) (.D 55 34 (.D 63 37 (.S1 55 0 (.S1 63 0 (.D 75 74
  (.S1 75 0 (.S1 78 80 (.S1 83 0 (.D 100 86 (.D 47 33 (.E)))))))))))))))) (.F 89 63 75 (.B 81 (.D 28 18
  (.S1 28 0 (.S1 40 41 (.F 25 11 64 (.F 56 58 77 (.D 59 33 (.S1 59 0 (.C
  [(37,36,22,48,47),(44,12,74,100,34)] [(31,93),(52,78),(53,92),(86,96)]))) (.D 36 22 (.S1 36 0 (.M
  [(12,33),(31,52),(47,86),(53,96),(74,100),(92,93)])))) (.S1 56 58 (.D 59 33 (.D 44 34 (.D 36 22 (.S1 36 0
  (.S1 44 0 (.D 48 47 (.S1 48 0 (.S1 59 0 (.S1 86 100 (.M [(31,52),(53,92)]))))))))))))))) (.F 71 28 92 (.B
  34 (.D 22 12 (.S1 22 0 (.D 86 47 (.S1 86 0 (.C [(11,25,15,58,37),(18,19,40,41,80),(64,74,31,52,78)]
  [(30,56),(53,67),(83,93)]))))) (.F 100 74 86 (.B 58 (.S1 18 80 (.D 36 22 (.D 47 33 (.S1 36 0 (.S1 47 0
  (.C [(96,12,11,25,64)] [(30,31),(40,41),(52,78),(53,55),(67,77),(83,93)])))))) (.F 59 33 80 (.F 18 19 44
  (.F 48 22 47 (.F 36 15 37 (.C [(25,11,12,78,64),(52,31,30,96,53)] [(40,41),(55,56),(67,77),(83,93)]) (.M
  [(12,96),(55,56),(30,31),(40,83),(52,53),(64,78),(67,93)])) (.C [(96,30,31,52,53)]
  [(11,25),(40,41),(55,56),(64,78),(67,77),(83,93)])) (.F 22 36 48 (.C [(96,53,52,78,64)]
  [(11,25),(15,41),(31,93),(37,47),(55,56),(67,77)]) (.M
  [(11,25),(31,41),(52,53),(55,56),(64,96),(67,93),(77,78)]))) (.S1 22 36 (.S1 52 53 (.S1 55 56 (.M
  [(11,25),(15,77),(30,40),(44,83),(64,96),(67,93)])))))) (.S1 22 36 (.S1 52 78 (.C
  [(25,11,37,58,15),(33,19,18,80,59)] [(30,40),(41,55),(44,83),(56,77),(67,93)]))))) (.D 52 31 (.S1 40 83
  (.S1 52 0 (.B 34 (.D 22 12 (.S1 22 0 (.D 86 47 (.S1 56 58 (.S1 15 25 (.S1 11 37 (.E))))))) (.F 44 12 58
  (.S1 55 56 (.C [(100,74,48,47,86)] [(11,25),(15,77),(33,59),(37,80),(64,96),(22,36)])) (.E)))))))) (.S1
  11 25 (.S1 22 48 (.S1 52 78 (.C [(86,47,33,34,100),(59,58,15,41,80),(18,19,40,30,28),(67,81,71,92,93)]
  [(44,83),(55,56)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_2 : verify R3 cert_g3_2 0x51334b6c89adb59336d2cc9800 16 = true := by decide +kernel

private def cert_g3_3 : Cert :=
  .B 88 (.F 28 27 30 (.F 25 23 68 (.C [(92,8,47,33,19),(77,63,12,85,75),(20,41,55,16,59)]
  [(31,97),(44,83),(58,72),(53,96),(61,100),(80,81)]) (.S1 12 63 (.S1 16 59 (.S1 53 92 (.S1 8 81 (.S1 19 20
  (.D 80 41 (.S1 31 97 (.E))))))))) (.S1 8 47 (.D 68 58 (.D 72 33 (.S1 19 85 (.S1 68 0 (.S1 72 0 (.S1 80 0
  (.S1 83 97 (.M [(12,55),(23,77),(61,63)])))))))))) (.B 59 (.F 19 81 92 (.F 22 12 23 (.C
  [(78,68,25,15,77),(56,30,31,41,55),(44,34,96,97,83)] [(28,67),(37,47),(53,63),(72,86),(74,75),(90,100)])
  (.D 56 30 (.S1 34 100 (.S1 53 67 (.S1 28 90 (.D 68 47 (.S1 15 41 (.S1 31 97 (.E))))))))) (.S1 28 0 (.S1
  56 77 (.M [(12,22),(23,25),(31,97),(34,44),(37,63),(47,86),(68,100),(72,74),(75,96)])))) (.B 23 (.D 75 61
  (.S1 75 0 (.F 12 63 78 (.F 56 30 58 (.S1 72 86 (.C [(16,15,41,27,100),(20,19,81,8,34)]
  [(28,67),(31,45),(47,68),(53,92),(80,90),(83,97)])) (.D 80 41 (.S1 45 47 (.E)))) (.M
  [(8,34),(15,41),(19,45),(28,30),(47,86),(56,58),(67,81),(83,97),(90,100)])))) (.B 34 (.F 22 12 61 (.D 75
  74 (.S1 75 0 (.F 56 30 58 (.S1 72 86 (.C [(19,45,31,41,92),(63,37,16,67,53)]
  [(15,25),(27,81),(28,90),(47,68),(78,80),(83,97)])) (.S1 25 27 (.S1 45 47 (.E)))))) (.D 86 72 (.S1 86 0
  (.M [(15,16),(19,45),(25,68),(27,28),(30,56),(31,41),(37,58),(53,67),(80,81),(83,97),(90,92)])))) (.B 81
  (.S1 25 68 (.S1 28 90 (.F 56 58 77 (.F 44 12 45 (.C [(97,31,63,53,96)]
  [(16,78),(37,47),(20,22),(33,72),(41,92),(61,75),(74,100),(85,86)]) (.D 37 16 (.S1 37 0 (.S1 53 92 (.D 41
  20 (.E)))))) (.S1 16 100 (.M [(12,96),(20,22),(41,92),(31,33),(47,61),(53,74),(85,86)]))))) (.B 12 (.S1
  83 97 (.C [(8,47,15,41,92),(25,27,28,67,68),(31,30,20,19,45)]
  [(16,37),(56,58),(61,100),(75,77),(72,86),(80,90)])) (.B 47 (.D 22 20 (.S1 22 0 (.S1 25 27 (.C
  [(100,16,30,31,74)] [(19,92),(58,72),(28,67),(41,55),(44,83),(53,63),(56,77),(75,85),(78,80),(96,97)]))))
  (.B 58 (.S1 25 27 (.D 33 31 (.S1 33 0 (.S1 83 85 (.M
  [(8,92),(16,30),(20,22),(41,80),(28,67),(45,55),(53,63),(61,75),(74,100),(77,78),(86,96)]))))) (.B 53
  (.S1 8 22 (.M
  [(15,41),(16,78),(19,20),(25,68),(28,30),(31,33),(37,80),(44,45),(56,77),(61,75),(72,86),(83,97),(90,100)]))
  (.B 31 (.S1 44 83 (.S1 72 86 (.D 96 75 (.S1 96 0 (.M
  [(8,22),(15,16),(19,20),(25,27),(28,67),(37,80),(55,56),(61,100),(68,78),(90,92)]))))) (.F 33 19 72 (.C
  [(97,83,44,30,96),(45,55,16,15,77),(25,27,28,67,68),(37,63,20,41,80),(22,8,74,75,61)]
  [(78,92),(85,86),(90,100)]) (.S1 8 22 (.M
  [(15,16),(25,27),(28,30),(37,63),(41,55),(44,83),(56,77),(61,75),(67,68),(78,80),(90,100),(96,97)]))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_3 : verify R3 cert_g3_3 0x13156b6d18ada0b226dad99100 16 = true := by decide +kernel

private def cert_g3_4 : Cert :=
  .F 72 33 40 (.B 90 (.D 101 75 (.S1 101 0 (.F 7 8 61 (.S1 60 81 (.C
  [(78,12,44,23,77),(15,16,37,27,25),(83,85,53,96,97)] [(31,45),(48,49),(55,56),(67,68)])) (.C
  [(78,12,44,23,77),(15,16,37,27,25),(83,85,53,96,97)] [(31,45),(48,49),(55,56),(67,68)])))) (.B 49 (.D 8 7
  (.S1 8 0 (.S1 60 61 (.D 101 80 (.S1 101 0 (.F 56 55 77 (.B 78 (.D 67 53 (.S1 67 0 (.S1 89 0 (.C
  [(37,11,25,15,36)] [(31,45),(44,83),(96,97)])))) (.C [(11,12,85,64,25),(15,16,67,68,36),(31,45,44,83,97)]
  [(27,37),(53,96)])) (.S1 44 83 (.M [(25,27),(31,85),(36,37),(64,96),(68,89)])))))))) (.B 78 (.D 48 47
  (.S1 48 0 (.D 56 55 (.S1 56 0 (.F 8 7 81 (.F 11 25 37 (.S1 15 36 (.F 60 28 61 (.D 67 53 (.S1 67 0 (.S1
  100 101 (.M [(23,89),(44,83),(31,45),(75,85),(96,97)])))) (.D 89 23 (.S1 89 0 (.M
  [(31,45),(44,83),(53,85),(96,97)]))))) (.D 89 75 (.S1 89 0 (.M
  [(28,67),(60,61),(31,45),(44,83),(53,85),(100,101),(96,97)])))) (.S1 100 101 (.M
  [(11,25),(23,44),(31,45),(36,37),(75,89),(53,85),(96,97)]))))))) (.B 23 (.S1 11 12 (.S1 56 88 (.S1 64 0
  (.F 31 45 97 (.D 83 81 (.S1 83 0 (.B 47 (.D 80 7 (.S1 36 75 (.S1 80 0 (.M
  [(16,67),(27,100),(28,60),(53,92)])))) (.C [(8,7,28,60,92),(15,16,67,68,36)]
  [(27,53),(48,80),(61,75),(100,101)])))) (.C [(92,8,7,28,60),(53,27,48,16,67),(61,75,36,68,100)]
  [(15,81),(80,101)]))))) (.B 27 (.C [(11,12,44,45,77),(31,85,64,96,97),(55,16,15,88,56)]
  [(7,8),(36,75),(47,61),(60,92),(80,101),(67,68)]) (.B 47 (.D 100 16 (.S1 36 75 (.D 89 88 (.S1 89 0 (.S1
  100 0 (.C [(92,53,55,81,60)] [(7,80),(28,67),(11,12),(25,64),(31,85),(44,83),(56,77),(96,97)])))))) (.F
  48 16 80 (.B 75 (.D 64 25 (.S1 64 0 (.D 100 68 (.S1 100 0 (.M
  [(7,8),(11,37),(12,44),(15,81),(28,60),(31,45),(83,97),(53,92),(55,56),(67,88)]))))) (.F 89 68 88 (.F 36
  15 37 (.F 25 11 64 (.C [(56,55,53,67,77),(92,8,7,28,60),(12,44,45,31,85)] [(61,100),(81,83),(96,97)]) (.D
  56 55 (.S1 56 0 (.M [(7,8),(28,101),(60,92),(31,97),(44,45),(53,67),(61,100),(81,83)])))) (.D 56 55 (.S1
  56 0 (.C [(96,12,44,83,97)] [(7,8),(28,101),(60,92),(31,45),(53,67),(61,100),(64,85)])))) (.D 77 11 (.D
  101 28 (.S1 77 0 (.S1 101 0 (.M [(7,8),(12,44),(31,85),(53,92),(55,81),(60,61),(64,96),(83,97)])))))))
  (.S1 8 92 (.S1 28 60 (.S1 61 75 (.S1 36 68 (.M
  [(11,12),(25,64),(31,45),(44,83),(53,85),(56,77),(96,97)])))))))))))) (.S1 44 45 (.D 97 96 (.S1 97 0 (.B
  27 (.S1 60 92 (.M [(11,77),(15,16),(36,68),(49,75),(55,56),(64,85),(67,88),(80,90)])) (.B 90 (.D 37 16
  (.S1 37 0 (.S1 48 49 (.S1 60 81 (.D 101 75 (.D 85 53 (.S1 55 56 (.S1 85 0 (.S1 101 0 (.M
  [(15,25),(67,68),(77,78)])))))))))) (.B 16 (.M
  [(11,25),(28,60),(49,88),(36,68),(53,92),(56,77),(75,101),(64,85),(80,81)]) (.F 48 49 80 (.C
  [(89,68,25,15,88),(11,37,36,75,77),(64,78,92,53,85)] [(28,60),(55,56),(67,81),(100,101)]) (.S1 60 0 (.D
  89 68 (.D 36 15 (.S1 36 0 (.S1 89 0 (.M [(11,25),(53,55),(56,77),(64,85)])))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_4 : verify R3 cert_g3_4 0x33172b691931a3b1329a819980 16 = true := by decide +kernel

private def cert_g3_5 : Cert :=
  .D 56 30 (.S1 56 0 (.F 11 12 90 (.F 64 63 78 (.F 52 31 53 (.B 61 (.D 45 19 (.S1 45 0 (.S1 72 86 (.D 97
  83 (.S1 97 0 (.C [(92,8,81,15,41)] [(16,48),(27,28),(34,36),(67,68),(80,101)])))))) (.F 75 36 101 (.B 81
  (.D 97 18 (.D 28 7 (.S1 28 0 (.S1 97 0 (.M
  [(16,48),(34,100),(40,41),(45,59),(47,68),(72,86),(92,93)]))))) (.B 8 (.S1 19 45 (.C [(97,71,72,93,83)]
  [(15,16),(27,28),(41,67),(48,80),(60,86),(68,100)])) (.B 27 (.S1 34 60 (.C [(86,7,80,18,72)]
  [(15,16),(19,40),(45,47),(67,68),(71,92),(83,97)])) (.B 18 (.S1 7 86 (.M
  [(15,41),(34,48),(40,83),(45,47),(59,60),(67,93),(68,100),(71,92)])) (.F 97 71 83 (.B 16 (.S1 34 60 (.D
  28 7 (.S1 28 0 (.D 80 41 (.D 68 47 (.D 45 19 (.S1 40 72 (.S1 45 0 (.S1 68 0 (.S1 80 0 (.S1 86 0 (.S1 92
  93 (.E))))))))))))) (.C [(15,41,67,68,47),(28,7,80,59,60)] [(19,45),(40,72),(34,48),(86,100),(92,93)]))
  (.S1 19 0 (.M [(7,80),(15,16),(34,48),(41,67),(47,68),(59,60),(86,100)]))))))) (.C
  [(86,7,8,18,72),(48,16,67,41,27),(40,19,92,93,83)] [(45,59),(60,81),(71,97)]))) (.F 83 40 81 (.D 19 18
  (.S1 19 0 (.F 72 71 86 (.B 61 (.S1 8 34 (.S1 28 101 (.D 68 36 (.S1 15 16 (.E))))) (.C
  [(75,36,15,47,101),(28,7,8,34,60)] [(16,48),(59,80),(68,100)])) (.D 68 36 (.S1 15 16 (.S1 68 0 (.S1 75
  101 (.M [(8,34),(48,80)])))))))) (.D 59 16 (.S1 18 28 (.S1 7 86 (.S1 59 0 (.M
  [(34,36),(47,48),(68,100),(75,101)]))))))) (.F 48 34 47 (.C
  [(97,18,8,40,83),(7,28,71,72,86),(19,45,59,60,81)] [(15,41),(36,75),(67,93),(100,101)]) (.S1 7 28 (.S1 59
  0 (.S1 75 0 (.M [(18,19),(40,41),(67,81),(71,72),(83,93)])))))) (.D 68 67 (.S1 68 0 (.D 101 75 (.S1 101 0
  (.F 52 31 53 (.B 61 (.D 45 19 (.S1 45 0 (.S1 72 86 (.D 97 83 (.S1 97 0 (.M
  [(8,34),(15,81),(16,48),(27,41)])))))) (.C [(86,7,8,18,72),(34,48,16,59,60),(15,41,40,19,81)]
  [(27,93),(45,71),(83,97)])) (.K [] [(59,60,61)] []
  [(7,8),(15,16),(18,19),(34,48),(40,83),(72,86),(71,81)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_5 : verify R3 cert_g3_5 0x32344b4999b931a314d80d9980 16 = true := by decide +kernel

private def cert_g3_6 : Cert :=
  .D 52 31 (.S1 52 0 (.B 47 (.S1 7 80 (.C [(11,12,44,34,77),(60,74,72,71,92)]
  [(16,67),(18,19),(22,36),(30,40),(63,64),(75,96),(83,97),(55,56)])) (.F 68 36 67 (.F 15 16 77 (.F 11 12
  90 (.F 56 30 55 (.B 61 (.S1 49 92 (.S1 80 101 (.M [(8,34),(19,33),(44,45),(64,74),(72,86),(83,97)]))) (.F
  22 8 101 (.F 63 49 64 (.F 75 74 96 (.F 80 7 18 (.C [(92,19,33,34,60)] [(40,83),(72,86),(44,45),(71,97)])
  (.S1 34 60 (.S1 40 83 (.E)))) (.S1 71 92 (.M [(7,80),(18,44),(19,33),(40,83)]))) (.C [(80,7,33,19,18)]
  [(34,44),(40,72),(45,71),(60,86),(83,97)])) (.S1 49 63 (.S1 60 86 (.S1 64 96 (.M
  [(19,33),(44,45),(71,72),(83,97)])))))) (.S1 83 97 (.C [(19,18,8,7,33),(49,63,64,74,75)]
  [(22,61),(60,86),(71,72),(80,101)]))) (.D 56 30 (.S1 49 75 (.S1 56 0 (.S1 101 0 (.M
  [(7,8),(18,19),(34,60),(40,61),(45,71),(72,86),(83,97)])))))) (.S1 49 92 (.C [(97,71,61,40,83)]
  [(7,8),(12,44),(22,101),(19,33),(60,74),(64,96),(72,86),(80,90)]))) (.S1 11 12 (.D 101 80 (.S1 101 0 (.C
  [(49,63,61,60,92),(55,45,44,30,56),(64,74,72,86,96),(7,8,18,19,33)] [(40,83),(71,97)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_6 : verify R3 cert_g3_6 0x2314492d99b192b116c04d9980 16 = true := by decide +kernel

private def cert_g3_7 : Cert :=
  .F 7 28 80 (.F 22 12 36 (.F 11 25 77 (.F 56 30 55 (.F 59 16 60 (.C
  [(89,63,31,74,75),(52,53,96,64,78),(67,41,40,72,93),(19,18,97,71,92)] [(34,100),(44,83)]) (.S1 19 40 (.D
  41 31 (.S1 41 0 (.S1 44 83 (.S1 52 53 (.S1 63 64 (.D 93 72 (.S1 71 97 (.E)))))))))) (.D 19 18 (.S1 19 0
  (.S1 52 78 (.S1 59 60 (.S1 67 93 (.D 100 74 (.D 64 63 (.S1 64 0 (.D 72 71 (.S1 72 0 (.S1 75 89
  (.E))))))))))))) (.D 89 16 (.S1 59 60 (.D 100 74 (.S1 89 0 (.S1 100 0 (.C [(55,41,31,52,53)]
  [(18,19),(30,40),(44,83),(71,72),(92,93),(96,97)]))))))) (.D 89 16 (.S1 25 64 (.S1 59 60 (.S1 89 0 (.S1
  100 0 (.C [(92,19,18,72,71)] [(30,31),(40,41),(52,53),(56,77),(67,93),(83,97)]))))))) (.C
  [(19,40,72,93,92),(22,12,44,34,36)]
  [(11,25),(16,55),(31,52),(53,63),(56,77),(64,96),(74,100),(75,89),(83,97)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_7 : verify R3 cert_g3_7 0x1332096d8999b01314d24d1880 16 = true := by decide +kernel

private def cert_g3_8 : Cert :=
  .S1 56 77 (.F 52 31 53 (.F 68 25 36 (.F 11 12 90 (.F 22 8 101 (.C
  [(63,49,75,74,64),(28,7,33,34,60),(44,45,19,40,83),(86,72,71,97,96)] [(41,80),(92,93)]) (.S1 41 0 (.S1 49
  63 (.S1 60 86 (.S1 64 96 (.M [(19,33),(44,45),(71,72),(83,93)])))))) (.D 41 40 (.S1 19 45 (.S1 41 0 (.S1
  49 75 (.S1 101 0 (.M [(7,8),(34,60),(71,97),(72,86),(83,93)]))))))) (.C [(41,40,8,7,80),(19,33,12,44,45)]
  [(28,101),(49,63),(60,74),(71,72),(83,97),(86,96),(92,93)])) (.S1 19 40 (.D 83 44 (.S1 83 0 (.M
  [(7,86),(8,22),(11,12),(36,68),(25,64),(28,49),(34,60),(71,72),(75,101),(80,90)])))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_8 : verify R3 cert_g3_8 0x2334492d919132331692481980 16 = true := by decide +kernel

private def cert_g3_9 : Cert :=
  .D 56 30 (.S1 56 0 (.F 15 25 41 (.F 22 12 101 (.F 11 37 90 (.F 86 7 72 (.C
  [(93,31,52,53,67),(40,19,18,97,83),(28,49,59,45,71)] [(63,64),(68,89),(78,80),(74,75)]) (.S1 19 45 (.D 59
  49 (.S1 59 0 (.S1 75 89 (.S1 83 97 (.M [(31,52),(53,63),(64,78),(67,68)]))))))) (.S1 7 86 (.C
  [(78,52,53,67,68)] [(18,19),(31,45),(40,72),(49,59),(71,97),(74,75),(83,93)]))) (.S1 7 86 (.S1 37 0 (.S1
  49 59 (.S1 64 90 (.D 89 68 (.S1 89 0 (.C [(83,40,19,18,97)] [(31,45),(52,53),(67,93),(71,72)]))))))))
  (.S1 37 63 (.C [(86,7,28,18,72)]
  [(12,78),(22,101),(19,45),(49,59),(52,53),(71,97),(74,75),(83,93),(89,90)]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_9 : verify R3 cert_g3_9 0x2226494d9989322320d24c9880 16 = true := by decide +kernel

private def cert_g3_10 : Cert :=
  .F 48 22 80 (.F 8 40 59 (.F 19 33 45 (.F 44 12 83 (.C [(56,55,41,15,77),(11,25,64,63,37)]
  [(31,97),(52,78),(36,68),(53,96),(72,93),(86,100),(75,89)]) (.D 64 25 (.D 37 36 (.S1 37 0 (.D 53 52 (.S1
  31 41 (.S1 15 77 (.S1 53 0 (.S1 56 0 (.S1 64 0 (.S1 72 86 (.D 100 68 (.E))))))))))))) (.D 41 15 (.S1 41 0
  (.S1 56 0 (.D 93 83 (.S1 86 100 (.S1 93 0 (.S1 97 0 (.M
  [(11,25),(36,37),(52,53),(63,64),(68,78),(75,89)]))))))))) (.D 44 12 (.D 93 31 (.S1 44 0 (.S1 93 0 (.D 97
  96 (.S1 86 100 (.S1 97 0 (.M [(11,25),(15,36),(37,63),(52,53),(55,56),(64,78),(68,89),(75,77)])))))))))
  (.M
  [(11,25),(15,77),(19,33),(31,97),(40,72),(44,45),(83,93),(52,53),(55,56),(63,64),(68,89),(75,96),(86,100)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_10 : verify R3 cert_g3_10 0x132249691189b1333282489900 16 = true := by decide +kernel

private def cert_g3_11 : Cert :=
  .D 37 36 (.S1 37 0 (.S1 48 49 (.F 7 8 86 (.D 60 59 (.S1 60 0 (.F 52 31 53 (.F 30 40 56 (.F 19 18 45 (.C
  [(97,71,72,93,83)] [(15,25),(41,67),(64,90),(68,89),(75,77),(100,101)]) (.S1 83 93 (.M
  [(15,25),(41,67),(64,90),(68,89),(75,101)]))) (.S1 15 25 (.S1 18 97 (.S1 45 71 (.S1 64 90 (.D 93 67 (.S1
  93 0 (.M [(68,89),(75,101)])))))))) (.D 83 40 (.D 19 18 (.S1 19 0 (.S1 56 77 (.S1 15 25 (.S1 64 90 (.S1
  71 72 (.S1 83 0 (.M [(68,89),(75,101)])))))))))))) (.S1 19 45 (.S1 71 97 (.D 101 75 (.S1 83 93 (.S1 101 0
  (.M [(15,25),(30,31),(41,67),(52,53),(56,77),(64,90),(68,89)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_11 : verify R3 cert_g3_11 0x322648299919332330c20c8180 16 = true := by decide +kernel

private def cert_g3_12 : Cert :=
  .S1 71 72 (.C [(44,18,8,40,83),(37,11,25,15,36),(22,48,49,75,101),(53,55,56,77,67)]
  [(7,86),(59,60),(64,78),(68,89),(90,100)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_12 : verify R3 cert_g3_12 0x300648699919a31130024c8980 16 = true := by decide +kernel

private def cert_g3_13 : Cert :=
  .S1 11 25 (.S1 48 49 (.D 89 63 (.S1 64 78 (.S1 52 53 (.S1 89 0 (.D 101 100 (.S1 101 0 (.C
  [(56,30,40,41,55),(60,59,8,7,86),(33,19,45,71,72)] [(18,44),(67,93),(83,97)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_13 : verify R3 cert_g3_13 0x322248418999b33302420c0980 16 = true := by decide +kernel

private def cert_g3_14 : Cert :=
  .D 33 19 (.S1 33 0 (.S1 48 49 (.S1 60 86 (.C [(15,25,68,67,41),(11,37,63,64,90)]
  [(30,56),(44,45),(52,78),(53,55),(71,97),(75,89),(83,93),(100,101)]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_14 : verify R3 cert_g3_14 0x322648489991b3322242088800 16 = true := by decide +kernel

private def cert_g3_15 : Cert :=
  .D 33 7 (.S1 18 97 (.D 56 30 (.S1 33 0 (.S1 56 0 (.S1 60 86 (.M
  [(11,37),(15,25),(22,48),(40,41),(83,93),(49,63),(75,101),(52,53),(64,78),(67,68),(89,90)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_15 : verify R3 cert_g3_15 0x22264848199133032242448880 16 = true := by decide +kernel

private def cert_g3_tail : Cert :=
  .D 37 11 (.S1 37 0 (.S1 71 97 (.C [(7,33,59,60,86),(15,25,68,67,41)]
  [(18,44),(19,40),(22,101),(48,49),(30,56),(83,93),(75,89),(52,78),(53,55),(64,90)])))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g3_tail : verify R3 cert_g3_tail 0x222648489919b31322424c8880 17 = true := by decide +kernel

private lemma P_g3 : P R3 0x7b376b6dd9bdb7b376dadd9bc0 17 := by
  have hinv_0 : ∀ x : Fin 105, (0x7b376b6dd9bdb7b376dadd9bc0 : ℕ).testBit (invG 3 x).val = (0x7b376b6dd9bdb7b376dadd9bc0 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R3 (clrv R3 0x7b376b6dd9bdb7b376dadd9bc0 9) 16 := by
    have heq : clrv R3 0x7b376b6dd9bdb7b376dadd9bc0 9 = 0x6b166b65592da6b1769a559040 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_0
  have hrem_0 : rem2 0x7b376b6dd9bdb7b376dadd9bc0 9 (invG 3 ⟨9, by omega⟩).val = 0x73376b6dd9bdb7b376dadd99c0 := by decide +kernel
  have hinv_1 : ∀ x : Fin 105, (0x73376b6dd9bdb7b376dadd99c0 : ℕ).testBit (invG 3 x).val = (0x73376b6dd9bdb7b376dadd99c0 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R3 (clrv R3 0x73376b6dd9bdb7b376dadd99c0 38) 16 := by
    have heq : clrv R3 0x73376b6dd9bdb7b376dadd99c0 38 = 0x6325694d98b5a6b206cadd8980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_1
  have hrem_1 : rem2 0x73376b6dd9bdb7b376dadd99c0 38 (invG 3 ⟨38, by omega⟩).val = 0x73376b6d99bdb7b336dadd99c0 := by decide +kernel
  have hinv_2 : ∀ x : Fin 105, (0x73376b6d99bdb7b336dadd99c0 : ℕ).testBit (invG 3 x).val = (0x73376b6d99bdb7b336dadd99c0 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R3 (clrv R3 0x73376b6d99bdb7b336dadd99c0 6) 16 := by
    have heq : clrv R3 0x73376b6d99bdb7b336dadd99c0 6 = 0x51334b6c89adb59336d2cc9800 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_2
  have hrem_2 : rem2 0x73376b6d99bdb7b336dadd99c0 6 (invG 3 ⟨6, by omega⟩).val = 0x33376b6d99bdb7b336dadd9980 := by decide +kernel
  have hinv_3 : ∀ x : Fin 105, (0x33376b6d99bdb7b336dadd9980 : ℕ).testBit (invG 3 x).val = (0x33376b6d99bdb7b336dadd9980 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R3 (clrv R3 0x33376b6d99bdb7b336dadd9980 50) 16 := by
    have heq : clrv R3 0x33376b6d99bdb7b336dadd9980 50 = 0x13156b6d18ada0b226dad99100 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_3
  have hrem_3 : rem2 0x33376b6d99bdb7b336dadd9980 50 (invG 3 ⟨50, by omega⟩).val = 0x33376b6d99b9b3b336dadd9980 := by decide +kernel
  have hinv_4 : ∀ x : Fin 105, (0x33376b6d99b9b3b336dadd9980 : ℕ).testBit (invG 3 x).val = (0x33376b6d99b9b3b336dadd9980 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R3 (clrv R3 0x33376b6d99b9b3b336dadd9980 20) 16 := by
    have heq : clrv R3 0x33376b6d99b9b3b336dadd9980 20 = 0x33172b691931a3b1329a819980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_4
  have hrem_4 : rem2 0x33376b6d99b9b3b336dadd9980 20 (invG 3 ⟨20, by omega⟩).val = 0x33366b6d99b9b3b336dacd9980 := by decide +kernel
  have hinv_5 : ∀ x : Fin 105, (0x33366b6d99b9b3b336dacd9980 : ℕ).testBit (invG 3 x).val = (0x33366b6d99b9b3b336dacd9980 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R3 (clrv R3 0x33366b6d99b9b3b336dacd9980 23) 16 := by
    have heq : clrv R3 0x33366b6d99b9b3b336dacd9980 23 = 0x32344b4999b931a314d80d9980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_5
  have hrem_5 : rem2 0x33366b6d99b9b3b336dacd9980 23 (invG 3 ⟨23, by omega⟩).val = 0x33364b6d99b9b3b336da4d9980 := by decide +kernel
  have hinv_6 : ∀ x : Fin 105, (0x33364b6d99b9b3b336da4d9980 : ℕ).testBit (invG 3 x).val = (0x33364b6d99b9b3b336da4d9980 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R3 (clrv R3 0x33364b6d99b9b3b336da4d9980 27) 16 := by
    have heq : clrv R3 0x33364b6d99b9b3b336da4d9980 27 = 0x2314492d99b192b116c04d9980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_6
  have hrem_6 : rem2 0x33364b6d99b9b3b336da4d9980 27 (invG 3 ⟨27, by omega⟩).val = 0x3336496d99b9b3b336d24d9980 := by decide +kernel
  have hinv_7 : ∀ x : Fin 105, (0x3336496d99b9b3b336d24d9980 : ℕ).testBit (invG 3 x).val = (0x3336496d99b9b3b336d24d9980 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R3 (clrv R3 0x3336496d99b9b3b336d24d9980 47) 16 := by
    have heq : clrv R3 0x3336496d99b9b3b336d24d9980 47 = 0x1332096d8999b01314d24d1880 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_7
  have hrem_7 : rem2 0x3336496d99b9b3b336d24d9980 47 (invG 3 ⟨47, by omega⟩).val = 0x3336496d9999b33336d24d9980 := by decide +kernel
  have hinv_8 : ∀ x : Fin 105, (0x3336496d9999b33336d24d9980 : ℕ).testBit (invG 3 x).val = (0x3336496d9999b33336d24d9980 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R3 (clrv R3 0x3336496d9999b33336d24d9980 16) 16 := by
    have heq : clrv R3 0x3336496d9999b33336d24d9980 16 = 0x2334492d919132331692481980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_8
  have hrem_8 : rem2 0x3336496d9999b33336d24d9980 16 (invG 3 ⟨16, by omega⟩).val = 0x3326496d9999b33336d24c9980 := by decide +kernel
  have hinv_9 : ∀ x : Fin 105, (0x3326496d9999b33336d24c9980 : ℕ).testBit (invG 3 x).val = (0x3326496d9999b33336d24c9980 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R3 (clrv R3 0x3326496d9999b33336d24c9980 34) 16 := by
    have heq : clrv R3 0x3326496d9999b33336d24c9980 34 = 0x2226494d9989322320d24c9880 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_9
  have hrem_9 : rem2 0x3326496d9999b33336d24c9980 34 (invG 3 ⟨34, by omega⟩).val = 0x332649699999b33332d24c9980 := by decide +kernel
  have hinv_10 : ∀ x : Fin 105, (0x332649699999b33332d24c9980 : ℕ).testBit (invG 3 x).val = (0x332649699999b33332d24c9980 : ℕ).testBit x.val := by decide +kernel
  have hin_10 : P R3 (clrv R3 0x332649699999b33332d24c9980 28) 16 := by
    have heq : clrv R3 0x332649699999b33332d24c9980 28 = 0x132249691189b1333282489900 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_10
  have hrem_10 : rem2 0x332649699999b33332d24c9980 28 (invG 3 ⟨28, by omega⟩).val = 0x332648699999b33332c24c9980 := by decide +kernel
  have hinv_11 : ∀ x : Fin 105, (0x332648699999b33332c24c9980 : ℕ).testBit (invG 3 x).val = (0x332648699999b33332c24c9980 : ℕ).testBit x.val := by decide +kernel
  have hin_11 : P R3 (clrv R3 0x332648699999b33332c24c9980 12) 16 := by
    have heq : clrv R3 0x332648699999b33332c24c9980 12 = 0x322648299919332330c20c8180 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_11
  have hrem_11 : rem2 0x332648699999b33332c24c9980 12 (invG 3 ⟨12, by omega⟩).val = 0x322648699999b33332c24c8980 := by decide +kernel
  have hinv_12 : ∀ x : Fin 105, (0x322648699999b33332c24c8980 : ℕ).testBit (invG 3 x).val = (0x322648699999b33332c24c8980 : ℕ).testBit x.val := by decide +kernel
  have hin_12 : P R3 (clrv R3 0x322648699999b33332c24c8980 31) 16 := by
    have heq : clrv R3 0x322648699999b33332c24c8980 31 = 0x300648699919a31130024c8980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_12
  have hrem_12 : rem2 0x322648699999b33332c24c8980 31 (invG 3 ⟨31, by omega⟩).val = 0x322648499999b33332424c8980 := by decide +kernel
  have hinv_13 : ∀ x : Fin 105, (0x322648499999b33332424c8980 : ℕ).testBit (invG 3 x).val = (0x322648499999b33332424c8980 : ℕ).testBit x.val := by decide +kernel
  have hin_13 : P R3 (clrv R3 0x322648499999b33332424c8980 36) 16 := by
    have heq : clrv R3 0x322648499999b33332424c8980 36 = 0x322248418999b33302420c0980 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_13
  have hrem_13 : rem2 0x322648499999b33332424c8980 36 (invG 3 ⟨36, by omega⟩).val = 0x322648489999b33322424c8980 := by decide +kernel
  have hinv_14 : ∀ x : Fin 105, (0x322648489999b33322424c8980 : ℕ).testBit (invG 3 x).val = (0x322648489999b33322424c8980 : ℕ).testBit x.val := by decide +kernel
  have hin_14 : P R3 (clrv R3 0x322648489999b33322424c8980 8) 16 := by
    have heq : clrv R3 0x322648489999b33322424c8980 8 = 0x322648489991b3322242088800 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_14
  have hrem_14 : rem2 0x322648489999b33322424c8980 8 (invG 3 ⟨8, by omega⟩).val = 0x222648489999b33322424c8880 := by decide +kernel
  have hinv_15 : ∀ x : Fin 105, (0x222648489999b33322424c8880 : ℕ).testBit (invG 3 x).val = (0x222648489999b33322424c8880 : ℕ).testBit x.val := by decide +kernel
  have hin_15 : P R3 (clrv R3 0x222648489999b33322424c8880 45) 16 := by
    have heq : clrv R3 0x222648489999b33322424c8880 45 = 0x22264848199133032242448880 := by decide +kernel
    rw [heq]; exact verify_sound R3_symm R3_irrefl _ _ _ ok_g3_15
  have hrem_15 : rem2 0x222648489999b33322424c8880 45 (invG 3 ⟨45, by omega⟩).val = 0x222648489919b31322424c8880 := by decide +kernel
  have htail : P R3 0x222648489919b31322424c8880 17 := verify_sound R3_symm R3_irrefl _ _ _ ok_g3_tail
  have hp_15 : P R3 0x222648489999b33322424c8880 17 := P_sym_step (by omega) R3_inv3 _ 45 16 (by omega) hinv_15 hin_15 (by rw [hrem_15]; exact htail)
  have hp_14 : P R3 0x322648489999b33322424c8980 17 := P_sym_step (by omega) R3_inv3 _ 8 16 (by omega) hinv_14 hin_14 (by rw [hrem_14]; exact hp_15)
  have hp_13 : P R3 0x322648499999b33332424c8980 17 := P_sym_step (by omega) R3_inv3 _ 36 16 (by omega) hinv_13 hin_13 (by rw [hrem_13]; exact hp_14)
  have hp_12 : P R3 0x322648699999b33332c24c8980 17 := P_sym_step (by omega) R3_inv3 _ 31 16 (by omega) hinv_12 hin_12 (by rw [hrem_12]; exact hp_13)
  have hp_11 : P R3 0x332648699999b33332c24c9980 17 := P_sym_step (by omega) R3_inv3 _ 12 16 (by omega) hinv_11 hin_11 (by rw [hrem_11]; exact hp_12)
  have hp_10 : P R3 0x332649699999b33332d24c9980 17 := P_sym_step (by omega) R3_inv3 _ 28 16 (by omega) hinv_10 hin_10 (by rw [hrem_10]; exact hp_11)
  have hp_9 : P R3 0x3326496d9999b33336d24c9980 17 := P_sym_step (by omega) R3_inv3 _ 34 16 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact hp_10)
  have hp_8 : P R3 0x3336496d9999b33336d24d9980 17 := P_sym_step (by omega) R3_inv3 _ 16 16 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R3 0x3336496d99b9b3b336d24d9980 17 := P_sym_step (by omega) R3_inv3 _ 47 16 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R3 0x33364b6d99b9b3b336da4d9980 17 := P_sym_step (by omega) R3_inv3 _ 27 16 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R3 0x33366b6d99b9b3b336dacd9980 17 := P_sym_step (by omega) R3_inv3 _ 23 16 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R3 0x33376b6d99b9b3b336dadd9980 17 := P_sym_step (by omega) R3_inv3 _ 20 16 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R3 0x33376b6d99bdb7b336dadd9980 17 := P_sym_step (by omega) R3_inv3 _ 50 16 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R3 0x73376b6d99bdb7b336dadd99c0 17 := P_sym_step (by omega) R3_inv3 _ 6 16 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R3 0x73376b6dd9bdb7b376dadd99c0 17 := P_sym_step (by omega) R3_inv3 _ 38 16 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R3 0x7b376b6dd9bdb7b376dadd9bc0 17 := P_sym_step (by omega) R3_inv3 _ 9 16 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Certificates for minimum cyclic gap `g = 4` (`cap = 16`, 10 spine steps). -/

private def cert_g4_0 : Cert :=
  .B 59 (.K [] [(13,64,67),(28,29,31),(86,87,89),(94,96,97)] [(15,17,68,42,81),(65,22,24,34,44)]
  [(37,40),(46,72),(50,101),(53,74),(76,90),(78,92)]) (.B 24 (.B 42 (.S1 53 92 (.M
  [(13,15),(17,20),(29,31),(33,65),(37,69),(46,49),(57,89),(61,64),(72,98),(80,94),(87,101)])) (.K []
  [(13,15,16),(28,29,31)] [(57,89,68,17,96),(20,46,44,76,74),(49,81,80,94,92),(65,33,87,61,64)]
  [(37,40),(53,85),(69,72),(98,101)])) (.B 17 (.B 76 (.D 65 64 (.S1 65 67 (.S1 57 89 (.S1 69 72 (.S1 98 0
  (.M [(13,34),(28,29),(40,42),(45,46),(53,85),(61,87),(80,81),(92,94)])))))) (.F 22 61 65 (.K []
  [(13,64,67),(42,44,45),(78,80,81),(85,86,87)] []
  [(28,29),(33,34),(37,69),(40,50),(46,72),(53,74),(57,89),(92,94),(97,98)]) (.D 98 72 (.D 69 37 (.S1 69 0
  (.S1 98 0 (.K [] [(78,80,81)] [] [(13,92),(34,85),(28,94),(42,74),(45,46),(50,53),(57,89)]))))))) (.B 67
  (.D 56 42 (.S1 56 0 (.F 15 29 94 (.F 49 50 92 (.K [] [(31,33,34),(37,38,40),(85,86,87),(96,97,98)]
  [(89,27,78,76,90)] [(20,22),(44,45),(72,74),(80,101)]) (.S1 27 37 (.S1 80 0 (.K []
  [(31,33,34),(85,86,87),(96,97,98)] [] [(20,22),(44,45),(72,74)])))) (.D 45 44 (.S1 45 0 (.S1 49 0 (.D 78
  76 (.D 74 20 (.S1 22 101 (.S1 74 0 (.S1 78 0 (.D 86 87 (.S1 33 34 (.S1 37 38 (.S1 85 86
  (.E)))))))))))))))) (.B 89 (.F 49 28 81 (.K [] [(31,33,34),(42,44,45),(94,96,97)] [(85,53,56,13,64)]
  [(15,29),(20,74),(22,65),(37,76),(40,61),(69,72),(78,80),(98,101)]) (.K [] [(96,97,98)] []
  [(13,34),(20,22),(33,65),(37,40),(44,45),(53,56),(61,64),(69,72),(74,76)])) (.B 42 (.F 57 31 78 (.C
  [(92,13,15,69,90),(38,37,76,50,64),(34,20,22,65,33)]
  [(27,53),(29,61),(46,49),(87,101),(72,86),(80,94),(97,98)]) (.D 94 15 (.S1 13 86 (.S1 20 22 (.D 38 37
  (.S1 38 0 (.S1 49 50 (.S1 53 0 (.S1 61 87 (.S1 65 0 (.D 90 69 (.E)))))))))))) (.B 64 (.K []
  [(27,28,29),(31,33,34),(44,45,46)] [(98,72,40,94,97)]
  [(15,16),(20,22),(37,76),(49,81),(53,92),(56,57),(86,87),(80,101),(68,69)]) (.B 76 (.D 16 13 (.D 16 15
  (.S1 16 0 (.S1 65 68 (.K [] [(27,28,29),(31,34,85)] []
  [(20,46),(38,40),(45,96),(49,81),(53,92),(56,57),(61,87),(69,72),(80,94),(98,101)]))))) (.B 29 (.K []
  [(37,38,40),(44,45,46),(85,86,87),(94,96,97)] []
  [(13,16),(20,74),(22,65),(33,34),(49,81),(53,56),(57,78),(69,90),(98,101)]) (.B 13 (.K []
  [(37,38,40),(78,80,81)] []
  [(20,22),(28,90),(31,85),(33,65),(44,46),(49,50),(53,74),(57,96),(61,87),(68,94),(69,101),(72,98)]) (.B
  46 (.K [] [(31,33,34),(37,38,40)] []
  [(15,16),(22,61),(27,28),(50,53),(57,96),(65,68),(69,90),(80,81),(86,87),(92,94),(98,101)]) (.F 56 53 57
  (.B 94 (.K [] [(27,78,81),(31,33,34),(85,86,87)] []
  [(16,37),(20,74),(22,61),(44,45),(49,50),(69,72),(98,101)]) (.B 87 (.K [] [(27,78,81),(37,38,40)] []
  [(15,16),(20,34),(22,65),(28,31),(49,50),(68,69),(72,74),(45,96)]) (.F 61 22 40 (.F 50 49 101 (.K []
  [(27,78,81),(31,33,34),(96,97,98)] []
  [(15,16),(20,74),(28,38),(37,80),(69,72),(44,45),(65,68),(90,92),(85,86)]) (.S1 15 16 (.D 38 37 (.S1 27
  78 (.S1 38 0 (.D 68 65 (.S1 68 0 (.S1 90 0 (.K [] [(31,33,34)] []
  [(20,74),(44,45),(72,86),(96,97)]))))))))) (.D 33 31 (.S1 33 34 (.S1 74 0 (.S1 85 86 (.D 97 96 (.D 45 44
  (.S1 45 0 (.S1 97 98 (.K [] [(27,78,81)] [] [(15,16),(28,49),(68,69),(80,90)])))))))))))) (.D 45 44 (.S1
  45 0 (.K [] [(37,38,40)] []
  [(15,16),(20,22),(28,49),(33,34),(61,87),(65,68),(69,90),(72,86),(80,81),(94,97),(98,101)]))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_0 : verify R4 cert_g4_0 0x2756e3553b2b267566b953a000 16 = true := by decide +kernel

private def cert_g4_1 : Cert :=
  .B 50 (.K [] [(17,19,20),(35,37,38),(41,42,44),(78,80,81)] [(98,59,8,74,72)]
  [(22,61),(28,94),(31,63),(33,65),(46,85),(57,96),(68,69),(87,90)]) (.B 59 (.K []
  [(17,68,71),(28,29,31),(40,41,42),(87,89,90),(93,94,96)] []
  [(19,81),(22,65),(24,78),(35,101),(37,76),(44,46),(48,74),(72,82),(53,63)]) (.B 71 (.K []
  [(35,37,38),(40,41,42),(46,48,49),(87,89,90),(93,94,96)] [(8,22,101,80,29)]
  [(19,98),(33,76),(24,78),(31,82),(44,65),(53,63)]) (.B 42 (.S1 53 0 (.D 94 80 (.S1 94 0 (.F 65 22 33 (.K
  [] [(17,19,20),(35,37,38),(46,48,49),(87,89,90)] [(82,31,57,60,61)] [(8,29),(24,78),(69,72),(98,101)])
  (.S1 29 0 (.S1 82 0 (.S1 98 0 (.M [(17,38),(37,69),(46,49),(57,60),(89,90)])))))))) (.B 31 (.S1 53 96 (.K
  [] [(19,20,22),(35,37,38),(46,48,49),(78,80,81),(87,89,90)] []
  [(8,40),(44,76),(65,68),(60,61),(69,101),(72,98)])) (.B 38 (.K [] [(19,20,22),(60,61,63),(93,94,96)] []
  [(8,29),(33,65),(44,98),(46,49),(53,74),(57,78),(68,69),(72,82),(76,90),(80,101),(85,87)]) (.B 80 (.F 24
  22 63 (.K [] [(17,19,20)] []
  [(8,40),(28,49),(33,76),(35,89),(44,98),(46,85),(53,74),(57,60),(61,87),(65,68),(69,72),(93,96)]) (.S1 28
  0 (.S1 40 72 (.D 74 35 (.S1 33 87 (.D 85 46 (.S1 44 98 (.E)))))))) (.B 61 (.K [] [(17,19,20),(46,48,49)]
  [] [(8,81),(24,78),(28,90),(33,65),(37,76),(69,101),(41,44),(53,85),(57,89),(68,94),(72,74),(96,98)]) (.B
  20 (.K [] [(87,89,90)] []
  [(8,29),(24,78),(28,49),(33,76),(35,101),(37,40),(44,65),(48,69),(53,85),(57,96),(60,81),(68,94),(72,98)])
  (.F 41 40 44 (.B 90 (.K [] [(46,48,49)] []
  [(8,22),(19,29),(33,35),(37,63),(53,74),(57,60),(65,68),(72,82),(78,81),(94,96),(98,101)]) (.B 68 (.K []
  [(46,48,49)] []
  [(8,81),(22,76),(19,33),(24,63),(28,60),(35,37),(53,74),(57,96),(72,93),(85,87),(98,101)]) (.B 72 (.M
  [(8,81),(22,65),(17,19),(24,78),(63,89),(28,49),(35,101),(37,76),(48,87),(53,85),(57,60),(94,96)]) (.S2
  93 94 96 (.K [] [(46,48,49)] [(69,37,76,22,101),(17,19,29,28,60),(24,63,89,35,78),(53,74,8,87,85)]
  [(33,65),(81,82)]))))) (.S1 33 35 (.M
  [(17,49),(22,24),(28,29),(48,74),(69,101),(53,63),(57,60),(68,78),(81,82),(89,90),(93,96)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_1 : verify R4 cert_g4_1 0x2566a755b2ba27576ab15a0100 16 = true := by decide +kernel

private def cert_g4_2 : Cert :=
  .B 59 (.K [] [(34,35,37),(41,42,44),(65,67,68),(72,74,75)] []
  [(12,63),(15,81),(17,19),(22,23),(28,31),(46,78),(86,87),(90,92),(94,97)]) (.B 35 (.D 57 31 (.S1 57 0 (.B
  19 (.S1 8 87 (.S1 23 44 (.S1 46 72 (.D 75 65 (.S1 75 0 (.M
  [(12,63),(15,94),(27,28),(41,42),(68,69),(80,90)])))))) (.K [] [(15,16,17),(20,22,23),(41,42,44)] []
  [(8,87),(12,63),(27,28),(46,72),(65,68),(69,90),(75,85),(80,81),(92,94)])))) (.B 42 (.K []
  [(17,19,20),(31,33,34)] [(98,72,75,65,97),(23,22,12,38,37),(15,69,90,80,94)]
  [(8,92),(27,78),(46,67),(61,87)]) (.B 31 (.D 56 46 (.S1 56 0 (.K [] [(19,20,22),(27,78,81),(65,67,68)] []
  [(8,87),(12,15),(16,37),(23,44),(38,92),(61,75),(69,90),(72,86),(80,94)]))) (.B 20 (.D 45 44 (.S1 45 0
  (.S1 56 57 (.K [] [(27,78,81),(65,67,68)] []
  [(8,92),(12,15),(16,37),(28,38),(33,72),(61,75),(69,90),(80,94),(97,98),(85,87)])))) (.B 78 (.D 56 17
  (.S1 56 0 (.K [] [(85,86,87)] []
  [(8,22),(15,41),(19,98),(33,34),(23,37),(28,38),(44,45),(61,63),(65,67),(69,90),(72,74),(94,97)]))) (.F
  57 56 67 (.B 44 (.D 97 94 (.S1 97 0 (.K [] [(15,16,17),(72,74,75)] []
  [(8,22),(19,33),(27,28),(37,38),(61,63),(68,69),(80,81),(85,86),(90,92)]))) (.F 45 19 46 (.F 98 72 97 (.K
  [] [(15,16,17),(38,41,92),(85,86,87)] [(27,28,90,69,37),(34,8,22,12,33)]
  [(23,74),(61,63),(65,75),(68,94),(80,81)]) (.D 68 17 (.S1 68 0 (.K [] [(38,41,92)] []
  [(8,34),(12,22),(15,81),(16,37),(23,85),(27,28),(61,63),(80,90)])))) (.M
  [(8,34),(12,15),(23,37),(27,28),(38,41),(61,63),(65,68),(69,90),(74,75),(80,94),(86,87)]))) (.S1 27 37
  (.K [] [(72,74,75),(85,86,87)] []
  [(8,22),(12,15),(19,45),(33,34),(23,44),(38,92),(61,63),(80,90),(94,97)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_2 : verify R4 cert_g4_2 0x654e34d3aab00766e98db9100 16 = true := by decide +kernel

private def cert_g4_3 : Cert :=
  .B 78 (.K [] [(19,20,22),(37,38,40),(69,71,72),(86,87,89)] []
  [(8,11),(15,94),(23,44),(42,56),(48,49),(53,67),(60,61),(98,101)]) (.B 89 (.K []
  [(19,20,22),(64,65,67),(69,71,72)] []
  [(8,11),(12,15),(24,56),(37,76),(40,94),(42,44),(48,49),(60,61),(80,81),(98,101)]) (.B 22 (.F 11 37 90
  (.K [] [(67,68,69)] []
  [(15,16),(27,53),(35,56),(38,64),(40,42),(44,46),(49,75),(60,81),(71,92),(72,98),(80,94),(86,87)]) (.M
  [(15,81),(42,44),(46,67),(49,75),(53,56),(60,86),(68,94),(71,72)])) (.B 81 (.C [(90,11,12,44,76)]
  [(16,37),(20,23),(24,56),(35,61),(40,94),(72,98),(46,48),(53,92),(64,65),(68,69),(75,101),(86,87)]) (.B
  37 (.K [] [(46,48,49),(64,65,67)] []
  [(8,87),(12,15),(19,92),(20,86),(24,90),(42,44),(53,56),(60,61),(68,71),(72,75),(98,101)]) (.B 67 (.S1 27
  48 (.D 56 42 (.S1 56 0 (.C [(98,19,20,23,44)]
  [(8,11),(12,15),(38,40),(49,75),(60,61),(71,72),(76,86),(80,90),(87,101),(92,94)])))) (.B 92 (.M
  [(11,12),(15,16),(20,23),(24,27),(35,56),(40,42),(44,98),(46,72),(48,69),(61,64),(65,68),(75,76),(86,87),(80,101)])
  (.F 53 27 56 (.B 86 (.K [] [(46,48,49),(68,69,71)] []
  [(8,11),(12,15),(16,42),(19,98),(23,44),(38,40),(61,64),(75,101),(80,90)]) (.F 60 46 61 (.K []
  [(68,69,71)] [(94,15,12,38,40),(8,11,65,44,87),(35,49,48,80,101)]
  [(16,42),(19,20),(23,24),(75,76),(64,90),(72,98)]) (.S1 8 11 (.S1 23 24 (.D 38 12 (.S1 38 0 (.S1 65 68
  (.D 42 16 (.S1 19 98 (.S1 42 0 (.S1 76 90 (.E)))))))))))) (.K [] [(68,69,71)]
  [(16,15,94,40,19),(8,11,12,44,87)]
  [(20,23),(38,64),(49,75),(60,61),(65,86),(72,98),(76,90),(80,101)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_3 : verify R4 cert_g4_3 0x2456c359bb3123556809d99900 16 = true := by decide +kernel

private def cert_g4_4 : Cert :=
  .B 38 (.D 45 42 (.D 45 44 (.S1 45 0 (.S1 49 75 (.K [] [(65,67,68)] [(11,8,29,80,90)]
  [(15,16),(27,53),(33,76),(72,98),(56,57),(60,61),(69,101),(85,87),(94,97)]))))) (.B 67 (.D 56 42 (.S1 56
  0 (.K [] [(87,89,90)] [(92,8,29,15,94)]
  [(11,12),(27,37),(33,76),(40,72),(44,45),(48,49),(75,85),(80,101),(97,98),(60,61)]))) (.B 87 (.S1 64 65
  (.D 98 72 (.S1 98 0 (.K [] [(27,28,29)] [(76,37,35,49,75)]
  [(11,12),(15,16),(24,45),(40,42),(53,56),(57,60),(68,69),(80,81),(92,94)])))) (.B 90 (.K [] [(42,44,45)]
  [(101,35,33,65,75)]
  [(8,29),(12,15),(16,37),(27,48),(40,72),(49,81),(53,85),(56,57),(60,61),(68,94),(97,98)]) (.B 35 (.S1 57
  60 (.K [] [(27,28,29)] []
  [(8,40),(11,65),(12,15),(16,42),(24,75),(72,98),(44,76),(48,69),(53,92),(68,94),(80,81),(64,85)])) (.B 42
  (.M
  [(8,11),(12,15),(24,27),(29,72),(61,64),(33,65),(37,69),(48,49),(53,92),(57,60),(75,89),(76,97),(80,94),(98,101)])
  (.B 75 (.D 33 12 (.S1 33 0 (.S1 64 0 (.K [] [(27,28,29)] []
  [(8,11),(15,16),(37,40),(44,45),(48,69),(53,56),(57,60),(68,94),(80,81),(97,98)])))) (.B 27 (.D 16 15
  (.S1 16 0 (.D 45 44 (.S1 45 0 (.S1 49 92 (.S1 56 57 (.S1 60 61 (.M
  [(8,11),(12,33),(40,72),(64,65),(68,69),(76,97),(80,94),(98,101)])))))))) (.B 94 (.M
  [(8,11),(12,33),(16,89),(37,76),(24,45),(29,61),(44,65),(48,49),(53,56),(57,60),(64,85),(69,72),(98,101)])
  (.C [(24,45,44,65,97),(56,53,92,60,57),(76,33,12,11,37),(89,16,15,29,68)]
  [(8,81),(40,61),(28,49),(48,69),(64,85),(72,98),(80,101)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_4 : verify R4 cert_g4_4 0x2656a3193b3323356a39019900 16 = true := by decide +kernel

private def cert_g4_5 : Cert :=
  .B 35 (.D 23 22 (.S1 23 24 (.K [] [(69,71,72)] []
  [(8,29),(11,12),(15,17),(19,98),(27,53),(46,48),(92,94),(57,60),(64,65),(75,76),(80,82),(87,90)]))) (.B
  22 (.K [] [(69,71,72)] []
  [(11,37),(15,94),(17,90),(27,29),(33,34),(38,64),(46,67),(49,75),(53,92),(57,60),(80,82),(86,87),(97,98)])
  (.B 92 (.S1 57 67 (.M
  [(11,12),(15,17),(23,24),(27,29),(33,34),(37,69),(46,48),(61,64),(65,75),(72,98),(86,87),(76,97),(80,101)]))
  (.F 53 27 67 (.F 57 60 71 (.B 87 (.M
  [(11,12),(15,94),(17,38),(19,29),(23,24),(34,37),(64,65),(46,49),(75,76),(69,72),(80,82)]) (.B 72 (.D 19
  17 (.S1 19 0 (.S1 61 64 (.D 101 80 (.S1 101 0 (.M
  [(8,11),(12,38),(15,94),(23,24),(34,37),(48,49),(65,97),(76,90)])))))) (.K [] [(46,48,49)]
  [(86,24,23,33,65),(34,8,29,80,37),(11,12,15,17,90)] [(19,98),(38,64),(61,82),(75,76),(69,101),(94,97)])))
  (.D 82 80 (.D 94 15 (.S1 82 0 (.S1 94 0 (.M
  [(8,11),(12,33),(19,29),(23,24),(37,38),(48,49),(64,65),(75,76),(87,90),(98,101)])))))) (.D 38 12 (.S1 15
  94 (.S1 38 0 (.M [(8,11),(19,33),(23,49),(34,60),(61,71),(72,75),(76,86),(80,82),(87,90),(97,98)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_5 : verify R4 cert_g4_5 0x2654c519ab3223406e29ca9900 16 = true := by decide +kernel

private def cert_g4_6 : Cert :=
  .B 72 (.S1 27 53 (.S1 56 57 (.K [] [(60,61,63)] []
  [(8,11),(15,16),(19,45),(22,101),(23,44),(34,85),(65,68),(76,90),(80,94),(87,97)]))) (.B 85 (.D 16 15
  (.S1 16 0 (.D 45 44 (.S1 45 0 (.S1 49 63 (.S1 56 57 (.M
  [(8,11),(22,101),(61,93),(27,29),(33,65),(60,74),(68,69),(76,90),(80,94),(97,98)]))))))) (.B 61 (.S1 27
  53 (.D 57 56 (.S1 57 0 (.K [] [(44,45,46)] []
  [(8,34),(11,90),(15,16),(19,33),(23,49),(65,68),(69,101),(74,76),(80,94),(97,98)])))) (.B 65 (.M
  [(8,29),(15,16),(19,45),(23,49),(27,53),(34,60),(46,56),(57,71),(69,90),(74,76),(80,82),(87,101),(93,94)])
  (.F 11 8 90 (.K [] [(44,45,46),(68,69,71),(74,75,76)] [(34,33,87,86,60),(93,27,29,15,94)]
  [(16,19),(22,101),(23,49),(53,63),(56,57),(80,82),(97,98)]) (.S1 27 53 (.D 86 60 (.D 63 49 (.S1 63 0 (.S1
  75 101 (.S1 86 0 (.K [] [(44,45,46)] [] [(15,16),(19,98),(56,57),(68,71),(94,97),(23,33)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_6 : verify R4 cert_g4_6 0x2664e51db2b322700628c98900 16 = true := by decide +kernel

private def cert_g4_7 : Cert :=
  .F 52 49 53 (.F 57 56 60 (.B 90 (.K [] [(34,35,37),(72,74,75)] []
  [(12,15),(23,44),(27,41),(46,48),(61,63),(65,86),(68,82),(94,97)]) (.B 37 (.K [] [(72,74,75)] []
  [(8,87),(12,15),(24,86),(28,101),(41,44),(46,48),(61,64),(65,97),(68,82),(93,94)]) (.B 74 (.S1 11 65 (.M
  [(15,41),(24,27),(28,82),(34,44),(46,97),(61,63),(68,69),(80,101),(86,87),(93,94)])) (.D 64 63 (.F 23 24
  44 (.C [(101,28,27,41,80),(64,61,35,86,65),(75,72,46,97,76)]
  [(8,87),(11,12),(15,69),(34,48),(68,82),(93,94)]) (.S1 8 11 (.D 64 61 (.S1 35 101 (.S1 64 0 (.M
  [(15,69),(28,82),(48,80),(68,94),(72,93)])))))))))) (.M
  [(8,11),(12,15),(23,37),(27,41),(44,87),(48,69),(64,65),(90,93),(68,94),(72,75),(76,97),(80,101)])) (.S1
  57 60 (.C [(101,69,15,41,80)]
  [(8,11),(12,44),(24,34),(37,76),(61,64),(65,68),(72,82),(86,87),(90,93),(94,97)]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_7 : verify R4 cert_g4_7 0x2264c51d33b333522c19809900 16 = true := by decide +kernel

private def cert_g4_8 : Cert :=
  .S1 52 53 (.S1 57 60 (.F 98 44 72 (.K []
  [(15,16,17),(22,23,24),(27,28,29),(63,64,65),(80,81,82),(92,93,94)] [(87,8,11,12,85)]
  [(40,41),(46,48),(68,69),(75,76)]) (.D 11 8 (.S1 11 0 (.D 85 64 (.D 63 24 (.S1 22 48 (.D 16 15 (.S1 16 17
  (.S1 63 0 (.S1 68 94 (.E))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_8 : verify R4 cert_g4_8 0x470a719339231530039c39900 16 = true := by decide +kernel

private def cert_g4_9 : Cert :=
  .S1 57 60 (.F 52 49 53 (.B 82 (.S1 64 65 (.S1 93 94 (.M
  [(8,87),(11,12),(15,29),(17,101),(33,76),(37,69),(40,41),(44,98),(46,48)]))) (.B 15 (.S1 28 101 (.D 68 65
  (.S1 68 0 (.M [(8,11),(33,76),(72,98),(37,40),(44,46),(48,80),(61,64),(85,87),(92,93)])))) (.K []
  [(92,93,94)] [(76,33,12,11,37),(16,17,68,69,48),(28,29,8,87,101)]
  [(40,41),(44,65),(46,85),(61,64),(72,98),(80,81)]))) (.C [(98,44,12,33,72)]
  [(8,11),(15,16),(29,61),(37,76),(40,41),(80,82),(64,65),(68,69),(87,101),(93,94)]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_9 : verify R4 cert_g4_9 0x2470a711333233532230039900 16 = true := by decide +kernel

private def cert_g4_tail : Cert :=
  .D 45 46 (.D 64 63 (.F 45 44 48 (.F 52 49 53 (.F 57 56 60 (.F 64 61 65 (.B 37 (.K [] [(92,93,94)] []
  [(8,22),(12,15),(17,68),(28,29),(33,72),(75,101),(81,82),(86,87),(97,98)]) (.F 11 8 12 (.D 34 33 (.D 23
  22 (.S1 23 0 (.S1 34 0 (.B 94 (.D 41 27 (.S1 29 72 (.S1 41 0 (.S1 69 101 (.D 17 16 (.S1 17 0 (.S1 75 76
  (.S1 81 82 (.S1 86 87 (.E)))))))))) (.K [] [(15,16,17),(27,28,29),(80,81,82)]
  [(40,41,92,93,72),(75,76,86,87,101)] [(68,69),(97,98)])))))) (.S1 23 0 (.M
  [(16,82),(17,101),(27,28),(41,80),(68,69),(72,75),(76,86),(93,94),(97,98)])))) (.S1 12 15 (.S1 23 37 (.D
  34 8 (.S1 16 17 (.S1 34 0 (.S1 76 0 (.M [(27,28),(41,80),(69,72),(92,94),(98,101)])))))))) (.S1 64 65 (.F
  16 15 37 (.F 11 8 12 (.C [(93,27,29,68,94)] [(22,23),(33,87),(40,72),(41,80),(69,101),(75,76),(97,98)])
  (.S1 23 0 (.M [(27,41),(68,69),(72,75),(76,97),(80,94),(98,101)]))) (.S1 68 0 (.D 93 72 (.S1 33 87
  (.E))))))) (.S1 57 60 (.C [(64,61,29,68,65),(93,72,69,15,94),(86,76,22,8,87),(11,12,33,34,37)]
  [(16,82),(40,41),(80,101),(97,98)]))) (.S1 33 72 (.S1 52 53 (.D 86 60 (.D 57 56 (.S1 57 0 (.D 64 61 (.S1
  64 0 (.S1 75 101 (.S1 86 0 (.D 93 92 (.S1 93 94 (.S1 97 0 (.M
  [(8,11),(15,17),(28,29),(37,40),(68,82)])))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g4_tail : verify R4 cert_g4_tail 0x2670c71933b333732638c39900 17 = true := by decide +kernel

private lemma P_g4 : P R4 0x3776e75dbbbb37776eb9dbbb00 17 := by
  have hinv_0 : ∀ x : Fin 105, (0x3776e75dbbbb37776eb9dbbb00 : ℕ).testBit (invG 4 x).val = (0x3776e75dbbbb37776eb9dbbb00 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R4 (clrv R4 0x3776e75dbbbb37776eb9dbbb00 9) 16 := by
    have heq : clrv R4 0x3776e75dbbbb37776eb9dbbb00 9 = 0x2756e3553b2b267566b953a000 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_0
  have hrem_0 : rem2 0x3776e75dbbbb37776eb9dbbb00 9 (invG 4 ⟨9, by omega⟩).val = 0x2776e75dbbbb37776eb9dbb900 := by decide +kernel
  have hinv_1 : ∀ x : Fin 105, (0x2776e75dbbbb37776eb9dbb900 : ℕ).testBit (invG 4 x).val = (0x2776e75dbbbb37776eb9dbb900 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R4 (clrv R4 0x2776e75dbbbb37776eb9dbb900 13) 16 := by
    have heq : clrv R4 0x2776e75dbbbb37776eb9dbb900 13 = 0x2566a755b2ba27576ab15a0100 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_1
  have hrem_1 : rem2 0x2776e75dbbbb37776eb9dbb900 13 (invG 4 ⟨13, by omega⟩).val = 0x2676e75dbbbb37776eb9db9900 := by decide +kernel
  have hinv_2 : ∀ x : Fin 105, (0x2676e75dbbbb37776eb9db9900 : ℕ).testBit (invG 4 x).val = (0x2676e75dbbbb37776eb9db9900 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R4 (clrv R4 0x2676e75dbbbb37776eb9db9900 50) 16 := by
    have heq : clrv R4 0x2676e75dbbbb37776eb9db9900 50 = 0x654e34d3aab00766e98db9100 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_2
  have hrem_2 : rem2 0x2676e75dbbbb37776eb9db9900 50 (invG 4 ⟨50, by omega⟩).val = 0x2676e75dbbb333776eb9db9900 := by decide +kernel
  have hinv_3 : ∀ x : Fin 105, (0x2676e75dbbb333776eb9db9900 : ℕ).testBit (invG 4 x).val = (0x2676e75dbbb333776eb9db9900 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R4 (clrv R4 0x2676e75dbbb333776eb9db9900 31) 16 := by
    have heq : clrv R4 0x2676e75dbbb333776eb9db9900 31 = 0x2456c359bb3123556809d99900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_3
  have hrem_3 : rem2 0x2676e75dbbb333776eb9db9900 31 (invG 4 ⟨31, by omega⟩).val = 0x2676e71dbbb333776e39db9900 := by decide +kernel
  have hinv_4 : ∀ x : Fin 105, (0x2676e71dbbb333776e39db9900 : ℕ).testBit (invG 4 x).val = (0x2676e71dbbb333776e39db9900 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R4 (clrv R4 0x2676e71dbbb333776e39db9900 20) 16 := by
    have heq : clrv R4 0x2676e71dbbb333776e39db9900 20 = 0x2656a3193b3323356a39019900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_4
  have hrem_4 : rem2 0x2676e71dbbb333776e39db9900 20 (invG 4 ⟨20, by omega⟩).val = 0x2674e71dbbb333776e39cb9900 := by decide +kernel
  have hinv_5 : ∀ x : Fin 105, (0x2674e71dbbb333776e39cb9900 : ℕ).testBit (invG 4 x).val = (0x2674e71dbbb333776e39cb9900 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P R4 (clrv R4 0x2674e71dbbb333776e39cb9900 42) 16 := by
    have heq : clrv R4 0x2674e71dbbb333776e39cb9900 42 = 0x2654c519ab3223406e29ca9900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_5
  have hrem_5 : rem2 0x2674e71dbbb333776e39cb9900 42 (invG 4 ⟨42, by omega⟩).val = 0x2674e71db3b333736e39cb9900 := by decide +kernel
  have hinv_6 : ∀ x : Fin 105, (0x2674e71db3b333736e39cb9900 : ℕ).testBit (invG 4 x).val = (0x2674e71db3b333736e39cb9900 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P R4 (clrv R4 0x2674e71db3b333736e39cb9900 38) 16 := by
    have heq : clrv R4 0x2674e71db3b333736e39cb9900 38 = 0x2664e51db2b322700628c98900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_6
  have hrem_6 : rem2 0x2674e71db3b333736e39cb9900 38 (invG 4 ⟨38, by omega⟩).val = 0x2674e71d33b333732e39cb9900 := by decide +kernel
  have hinv_7 : ∀ x : Fin 105, (0x2674e71d33b333732e39cb9900 : ℕ).testBit (invG 4 x).val = (0x2674e71d33b333732e39cb9900 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P R4 (clrv R4 0x2674e71d33b333732e39cb9900 19) 16 := by
    have heq : clrv R4 0x2674e71d33b333732e39cb9900 19 = 0x2264c51d33b333522c19809900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_7
  have hrem_7 : rem2 0x2674e71d33b333732e39cb9900 19 (invG 4 ⟨19, by omega⟩).val = 0x2670e71d33b333732e39c39900 := by decide +kernel
  have hinv_8 : ∀ x : Fin 105, (0x2670e71d33b333732e39c39900 : ℕ).testBit (invG 4 x).val = (0x2670e71d33b333732e39c39900 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P R4 (clrv R4 0x2670e71d33b333732e39c39900 35) 16 := by
    have heq : clrv R4 0x2670e71d33b333732e39c39900 35 = 0x470a719339231530039c39900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_8
  have hrem_8 : rem2 0x2670e71d33b333732e39c39900 35 (invG 4 ⟨35, by omega⟩).val = 0x2670e71933b333732639c39900 := by decide +kernel
  have hinv_9 : ∀ x : Fin 105, (0x2670e71933b333732639c39900 : ℕ).testBit (invG 4 x).val = (0x2670e71933b333732639c39900 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P R4 (clrv R4 0x2670e71933b333732639c39900 24) 16 := by
    have heq : clrv R4 0x2670e71933b333732639c39900 24 = 0x2470a711333233532230039900 := by decide +kernel
    rw [heq]; exact verify_sound R4_symm R4_irrefl _ _ _ ok_g4_9
  have hrem_9 : rem2 0x2670e71933b333732639c39900 24 (invG 4 ⟨24, by omega⟩).val = 0x2670c71933b333732638c39900 := by decide +kernel
  have htail : P R4 0x2670c71933b333732638c39900 17 := verify_sound R4_symm R4_irrefl _ _ _ ok_g4_tail
  have hp_9 : P R4 0x2670e71933b333732639c39900 17 := P_sym_step (by omega) R4_inv4 _ 24 16 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact htail)
  have hp_8 : P R4 0x2670e71d33b333732e39c39900 17 := P_sym_step (by omega) R4_inv4 _ 35 16 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P R4 0x2674e71d33b333732e39cb9900 17 := P_sym_step (by omega) R4_inv4 _ 19 16 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P R4 0x2674e71db3b333736e39cb9900 17 := P_sym_step (by omega) R4_inv4 _ 38 16 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P R4 0x2674e71dbbb333776e39cb9900 17 := P_sym_step (by omega) R4_inv4 _ 42 16 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P R4 0x2676e71dbbb333776e39db9900 17 := P_sym_step (by omega) R4_inv4 _ 20 16 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P R4 0x2676e75dbbb333776eb9db9900 17 := P_sym_step (by omega) R4_inv4 _ 31 16 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R4 0x2676e75dbbbb37776eb9db9900 17 := P_sym_step (by omega) R4_inv4 _ 50 16 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R4 0x2776e75dbbbb37776eb9dbb900 17 := P_sym_step (by omega) R4_inv4 _ 13 16 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R4 0x3776e75dbbbb37776eb9dbbb00 17 := P_sym_step (by omega) R4_inv4 _ 9 16 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Certificates for minimum cyclic gap `g = 5` (`cap = 16`, 5 spine steps). -/

private def cert_g5_0 : Cert :=
  .K [(25,27,28,29),(57,60,58,61),(68,70,69,72)]
  [(11,12,13),(33,35,36),(38,40,42),(45,47,49),(55,94,98),(75,76,77),(80,81,83),(85,87,88)] []
  [(50,53),(64,65),(90,92)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_0 : verify R5 cert_g5_0 0x655ab397336a6a55a3a003800 16 = true := by decide +kernel

private def cert_g5_1 : Cert :=
  .K [(45,46,47,49),(57,60,58,61),(72,74,75,76),(82,85,83,86)]
  [(13,23,27),(25,29,68),(55,65,69),(93,94,97)] []
  [(11,50),(16,30),(18,80),(22,88),(33,87),(53,63),(98,99)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_1 : verify R5 cert_g5_1 0xe61ed1d32b6a6e0026ac52800 16 = true := by decide +kernel

private def cert_g5_2 : Cert :=
  .K [(57,60,58,61),(82,85,83,86)]
  [(11,12,13),(22,24,25),(27,29,30),(33,34,36),(40,41,42),(55,65,69),(74,76,77),(93,94,97)] []
  [(16,18),(64,68),(98,99)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_2 : verify R5 cert_g5_2 0xe60ed3433368007166b453800 16 = true := by decide +kernel

private def cert_g5_3 : Cert :=
  .B 55 (.K [(82,85,83,86)] [(36,40,50),(60,70,74)] []
  [(13,17),(18,80),(30,33),(42,63),(75,77),(88,92),(93,97)]) (.F 58 60 97 (.K [(80,82,81,83)]
  [(12,13,16),(30,33,34),(36,40,50),(41,42,45),(74,75,77),(85,86,88),(92,93,94)] []
  [(17,18),(52,53),(63,65),(69,70)]) (.D 69 30 (.S1 69 0 (.K [] [(40,41,42)] []
  [(12,16),(33,36),(45,47),(52,53),(75,77),(80,82),(85,88)]))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_3 : verify R5 cert_g5_3 0xa716f2c6294b4a71640073000 16 = true := by decide +kernel

private def cert_g5_4 : Cert :=
  .B 55 (.S1 22 88 (.K [] [(13,17,27),(74,75,77)] [] [(28,30),(33,35),(42,63),(68,70),(80,83),(97,99)]))
  (.F 57 58 83 (.B 13 (.K [] [(65,68,69),(77,80,81)] [] [(22,88),(28,30),(33,35),(41,42),(70,74),(94,98)])
  (.B 77 (.K [] [(27,28,30),(65,68,69)] [] [(12,22),(16,17),(33,35),(41,42),(92,94),(97,99),(86,88)]) (.K
  [] [(27,28,30),(33,34,35),(41,42,45),(65,68,69),(86,87,88),(94,97,98)] []
  [(12,63),(16,17),(22,23),(70,74),(80,81)]))) (.K []
  [(12,13,16),(23,74,77),(27,28,30),(33,34,35),(41,42,45)] [] [(22,88),(92,94),(98,99),(63,65)]))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_4 : verify R5 cert_g5_4 0xe51cb2c728680260e58c33000 16 = true := by decide +kernel

private def cert_g5_tail : Cert :=
  .K [(27,29,28,30),(33,34,35,36),(74,75,76,77),(80,81,82,83)]
  [(11,12,13),(16,17,18),(22,23,24),(40,41,42),(45,46,47),(52,53,55),(63,64,65),(68,69,70),(86,87,88),(92,93,94),(97,98,99)]
  [] [(57,58)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_g5_tail : verify R5 cert_g5_tail 0xe71cf3c7386b0e71e79c73800 17 = true := by decide +kernel

private lemma P_g5 : P R5 0xe75ef3d73b6b6e75e7bd73800 17 := by
  have hinv_0 : ∀ x : Fin 105, (0xe75ef3d73b6b6e75e7bd73800 : ℕ).testBit (invG 5 x).val = (0xe75ef3d73b6b6e75e7bd73800 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P R5 (clrv R5 0xe75ef3d73b6b6e75e7bd73800 20) 16 := by
    have heq : clrv R5 0xe75ef3d73b6b6e75e7bd73800 20 = 0x655ab397336a6a55a3a003800 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_0
  have hrem_0 : rem2 0xe75ef3d73b6b6e75e7bd73800 20 (invG 5 ⟨20, by omega⟩).val = 0xe71ef3d73b6b6e75e7bc73800 := by decide +kernel
  have hinv_1 : ∀ x : Fin 105, (0xe71ef3d73b6b6e75e7bc73800 : ℕ).testBit (invG 5 x).val = (0xe71ef3d73b6b6e75e7bc73800 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P R5 (clrv R5 0xe71ef3d73b6b6e75e7bc73800 38) 16 := by
    have heq : clrv R5 0xe71ef3d73b6b6e75e7bc73800 38 = 0xe61ed1d32b6a6e0026ac52800 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_1
  have hrem_1 : rem2 0xe71ef3d73b6b6e75e7bc73800 38 (invG 5 ⟨38, by omega⟩).val = 0xe71ef3c73b6b6e71e7bc73800 := by decide +kernel
  have hinv_2 : ∀ x : Fin 105, (0xe71ef3c73b6b6e71e7bc73800 : ℕ).testBit (invG 5 x).val = (0xe71ef3c73b6b6e71e7bc73800 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P R5 (clrv R5 0xe71ef3c73b6b6e71e7bc73800 49) 16 := by
    have heq : clrv R5 0xe71ef3c73b6b6e71e7bc73800 49 = 0xe60ed3433368007166b453800 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_2
  have hrem_2 : rem2 0xe71ef3c73b6b6e71e7bc73800 49 (invG 5 ⟨49, by omega⟩).val = 0xe71ef3c7396b4e71e7bc73800 := by decide +kernel
  have hinv_3 : ∀ x : Fin 105, (0xe71ef3c7396b4e71e7bc73800 : ℕ).testBit (invG 5 x).val = (0xe71ef3c7396b4e71e7bc73800 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P R5 (clrv R5 0xe71ef3c7396b4e71e7bc73800 25) 16 := by
    have heq : clrv R5 0xe71ef3c7396b4e71e7bc73800 25 = 0xa716f2c6294b4a71640073000 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_3
  have hrem_3 : rem2 0xe71ef3c7396b4e71e7bc73800 25 (invG 5 ⟨25, by omega⟩).val = 0xe71cf3c7396b4e71e79c73800 := by decide +kernel
  have hinv_4 : ∀ x : Fin 105, (0xe71cf3c7396b4e71e79c73800 : ℕ).testBit (invG 5 x).val = (0xe71cf3c7396b4e71e79c73800 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P R5 (clrv R5 0xe71cf3c7396b4e71e79c73800 50) 16 := by
    have heq : clrv R5 0xe71cf3c7396b4e71e79c73800 50 = 0xe51cb2c728680260e58c33000 := by decide +kernel
    rw [heq]; exact verify_sound R5_symm R5_irrefl _ _ _ ok_g5_4
  have hrem_4 : rem2 0xe71cf3c7396b4e71e79c73800 50 (invG 5 ⟨50, by omega⟩).val = 0xe71cf3c7386b0e71e79c73800 := by decide +kernel
  have htail : P R5 0xe71cf3c7386b0e71e79c73800 17 := verify_sound R5_symm R5_irrefl _ _ _ ok_g5_tail
  have hp_4 : P R5 0xe71cf3c7396b4e71e79c73800 17 := P_sym_step (by omega) R5_inv5 _ 50 16 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact htail)
  have hp_3 : P R5 0xe71ef3c7396b4e71e7bc73800 17 := P_sym_step (by omega) R5_inv5 _ 25 16 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P R5 0xe71ef3c73b6b6e71e7bc73800 17 := P_sym_step (by omega) R5_inv5 _ 49 16 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P R5 0xe71ef3d73b6b6e75e7bc73800 17 := P_sym_step (by omega) R5_inv5 _ 38 16 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P R5 0xe75ef3d73b6b6e75e7bd73800 17 := P_sym_step (by omega) R5_inv5 _ 20 16 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

private lemma mem_mask2 : ∀ x : Fin 105,
    x ≠ 0 → x ≠ ⟨2, by omega⟩ → (R2 0).testBit x.val = false → (R2 2).testBit x.val = false →
    (0xfd57ad75eabe97d57aeb5eabf0 : ℕ).testBit x.val = true := by decide +kernel

private lemma mem_mask3 : ∀ x : Fin 105,
    x ≠ 0 → x ≠ ⟨3, by omega⟩ → (R3 0).testBit x.val = false → (R3 3).testBit x.val = false →
    (0x7b376b6dd9bdb7b376dadd9bc0 : ℕ).testBit x.val = true := by decide +kernel

private lemma mem_mask4 : ∀ x : Fin 105,
    x ≠ 0 → x ≠ ⟨4, by omega⟩ → (R4 0).testBit x.val = false → (R4 4).testBit x.val = false →
    (0x3776e75dbbbb37776eb9dbbb00 : ℕ).testBit x.val = true := by decide +kernel

private lemma mem_mask5 : ∀ x : Fin 105,
    x ≠ 0 → x ≠ ⟨5, by omega⟩ → (R5 0).testBit x.val = false → (R5 5).testBit x.val = false →
    (0xe75ef3d73b6b6e75e7bd73800 : ℕ).testBit x.val = true := by decide +kernel

/-- Pigeonhole on `ℤ/105ℤ`: any 19-element subset has two distinct vertices at cyclic distance `≤ 5`. -/
private lemma exists_cdist_le_five (s : Finset (Fin 105)) (hs : 19 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ cdist a b ≤ 5 := by
  by_contra! hall
  let ball : Fin 105 → Finset (Fin 105) := fun a =>
    (Finset.range 6).image (fun t => ⟨(a.val + t) % 105, Nat.mod_lt _ (by omega)⟩)
  have hcard : ∀ a : Fin 105, (ball a).card = 6 := by
    intro a
    rw [card_image_of_injOn, card_range]
    intro t1 ht1 t2 ht2 heq
    rw [mem_coe, mem_range] at ht1 ht2
    have hv := congrArg Fin.val heq
    dsimp only at hv
    have ha := a.isLt
    omega
  have hdisj : Set.PairwiseDisjoint (s : Set (Fin 105)) ball := by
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
      simp only [cdist, sub105]
      have ha' := a.isLt; have hb' := b.isLt
      omega
    omega
  have htot := card_biUnion hdisj
  have hle105 : (s.biUnion ball).card ≤ 105 := by
    simpa [Fintype.card_fin] using card_le_univ (s.biUnion ball)
  rw [htot] at hle105
  have hsum : ∑ a ∈ s, (ball a).card = s.card * 6 := by
    simp [hcard, sum_const, smul_eq_mul]
  omega

/-- Main independence bound: every independent set of `G` has size at most 18. -/
private lemma indep_le_18 (s : Finset (Fin 105)) (hind : G.IsIndepSet (s : Set (Fin 105))) :
    s.card ≤ 18 := by
  by_contra! hgt
  have h19 : 19 ≤ s.card := by omega
  obtain ⟨a0, ha0, b0, hb0, hab0, hcd0⟩ := exists_cdist_le_five s h19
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
    rw [← h1g]; simp only [cdist, sub105]
    have hne : a1.val ≠ b1.val := fun h => hab1 (Fin.ext h)
    have ha' := a1.isLt; have hb' := b1.isLt
    omega
  -- Pick oriented pair (a, b) in s with sub105 b.val a.val = g
  have horient : ∃ a ∈ s, ∃ b ∈ s, sub105 b.val a.val = g := by
    have hmin : min (sub105 a1.val b1.val) (sub105 b1.val a1.val) = g := h1g
    rcases min_choice (sub105 a1.val b1.val) (sub105 b1.val a1.val) with h | h
    · exact ⟨b1, hb1, a1, ha1, h.symm.trans hmin⟩
    · exact ⟨a1, ha1, b1, hb1, h.symm.trans hmin⟩
  obtain ⟨a, ha, b, hb, hba⟩ := horient
  let s' := s.image (shift a)
  have hs'_card : s'.card = s.card := card_image_of_injective s (shift_inj a)
  have h0_mem : (0 : Fin 105) ∈ s' := by
    rw [mem_image]; exact ⟨a, ha, Fin.ext (sub105_self a.val a.isLt)⟩
  let gFin : Fin 105 := ⟨g, by omega⟩
  have hg_mem' : gFin ∈ s' := by
    rw [mem_image]; exact ⟨b, hb, Fin.ext hba⟩
  have h0g_ne : (0 : Fin 105) ≠ gFin := fun h => by
    have := congrArg Fin.val h; dsimp [gFin] at this; omega
  have hs'_ind : IndepR R2 s' := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    have huv : u ≠ v := fun h => hne (congrArg _ h)
    change t2 (shift a u) (shift a v) = false
    rw [shift_adj]
    exact Bool.eq_false_iff.mpr (hind hu hv huv)
  have hs'_gap : ∀ x ∈ s', ∀ y ∈ s', x ≠ y → g ≤ cdist x y := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    rw [shift_cdist]
    exact hg_min u hu v hv (fun h => hne (congrArg _ h))
  have hg_not1 : g ≠ 1 := by
    intro hg1
    have h0g := hs'_ind 0 h0_mem gFin hg_mem' h0g_ne
    have : gFin = ⟨1, by omega⟩ := Fin.ext hg1
    rw [this] at h0g; change t2 0 ⟨1, by omega⟩ = false at h0g
    rw [adj_of_one] at h0g; cases h0g
  let rem := (s'.erase 0).erase gFin
  have hrem_card : 17 ≤ rem.card := by
    have h1 := card_erase_add_one h0_mem
    have h2 := card_erase_add_one (mem_erase.mpr ⟨h0g_ne.symm, hg_mem'⟩)
    change 17 ≤ ((s'.erase 0).erase gFin).card
    omega
  have hrem_sub : rem ⊆ s' := (erase_subset _ _).trans (erase_subset _ _)
  have hrem_ne0 : ∀ x ∈ rem, x ≠ 0 := fun x hx => (mem_erase.mp (mem_of_mem_erase hx)).1
  have hrem_neg : ∀ x ∈ rem, x ≠ gFin := fun x hx => (mem_erase.mp hx).1
  have hg_cases : g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by omega
  rcases hg_cases with hg2 | hg3 | hg4 | hg5
  · have hgFin : gFin = ⟨2, by omega⟩ := Fin.ext hg2
    have hmem : ∀ x ∈ rem, (0xfd57ad75eabe97d57aeb5eabf0 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask2 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hs'_ind 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hs'_ind gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g2 rem hmem (indepR_mono hrem_sub hs'_ind); omega
  · have hgFin : gFin = ⟨3, by omega⟩ := Fin.ext hg3
    have hind3 : IndepR R3 s' := by
      intro x hx y hy hne
      by_contra! htr
      rcases R3_imp x y (by simpa using htr) with h1 | ⟨_, hcd⟩
      · have := hs'_ind x hx y hy hne; change t2 x y = false at this; rw [h1] at this; cases this
      · have := hs'_gap x hx y hy hne; omega
    have hmem : ∀ x ∈ rem, (0x7b376b6dd9bdb7b376dadd9bc0 : ℕ).testBit x.val = true := fun x hx =>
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
      · have := hs'_ind x hx y hy hne; change t2 x y = false at this; rw [h1] at this; cases this
      · have := hs'_gap x hx y hy hne; omega
    have hmem : ∀ x ∈ rem, (0x3776e75dbbbb37776eb9dbbb00 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask4 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hind4 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hind4 gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g4 rem hmem (indepR_mono hrem_sub hind4); omega
  · have hgFin : gFin = ⟨5, by omega⟩ := Fin.ext hg5
    have hind5 : IndepR R5 s' := by
      intro x hx y hy hne
      by_contra! htr
      rcases R5_imp x y (by simpa using htr) with h1 | ⟨_, hcd⟩
      · have := hs'_ind x hx y hy hne; change t2 x y = false at this; rw [h1] at this; cases this
      · have := hs'_gap x hx y hy hne; omega
    have hmem : ∀ x ∈ rem, (0xe75ef3d73b6b6e75e7bd73800 : ℕ).testBit x.val = true := fun x hx =>
      mem_mask5 x (hrem_ne0 x hx) (hgFin ▸ hrem_neg x hx)
        (hind5 0 h0_mem x (hrem_sub hx) (hrem_ne0 x hx).symm)
        (by
          have h := hind5 gFin hg_mem' x (hrem_sub hx) (hrem_neg x hx).symm
          rwa [hgFin] at h)
    have hlt := P_g5 rem hmem (indepR_mono hrem_sub hind5); omega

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

private theorem H_le_18_of_le_105 {n : ℕ} (hn : n ≤ 105) : Erdos151.H n ≤ 18 := by
  let e := Fin.castLEEmb hn
  let F := G.comap e
  have hF : F.CliqueFree 3 := triangle_free.comap (SimpleGraph.Embedding.comap e G).isContained
  obtain ⟨s, hI⟩ := H_attained F hF
  have hi : G.IsIndepSet ((s.map e : Finset (Fin 105)) : Set (Fin 105)) := by
    intro x hx y hy hne hab
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg e h)) hab
  simpa [hI.card_eq] using indep_le_18 (s.map e) hi

private theorem R319_ge_106 (n : ℕ) (hH : Erdos151.H n = 19) : 106 ≤ n := by
  by_contra hlt
  have hle := H_le_18_of_le_105 (n := n) (by omega)
  omega

end R319Witness



open Finset SimpleGraph
open scoped Classical

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H n = 19` on the three orders
`106 ≤ n ≤ 108` (below the known non-Cayley lower bound `R(3, 19) ≥ 109`). -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 19 → 106 ≤ n → n ≤ 108 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 19) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 19 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    cliqueTransversalNumber G ≤ n - 19

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H n = 19` at the single remaining order
`n = 109` (all `n ≤ 105` closed by `R(3, 19) ≥ 106` and all `n ≥ 110` closed by `Threshold19`). -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 109)),
    Erdos151.H 109 = 19 →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 19) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin 109), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H 108 = 19 → ∀ v, ¬ ∃ R : SimpleGraph (Fin 109), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ 109 → (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
      t0 * (109 : ℕ).choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    cliqueTransversalNumber G ≤ 109 - 19

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h106_108 h109 n hEq19 G h4 hdeg hcod hcovered hfolk htau2 hkns _hpeel
  have h106 : 106 ≤ n := R319Witness.R319_ge_106 n hEq19
  by_cases h110 : 110 ≤ n
  · rw [hEq19]
    by_contra hfail
    have halpha : Threshold19.AllHaveTriangle G := by
      intro U hU
      by_contra hfree
      push Not at hfree
      have htr := Threshold19.transversal_of_free U
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => hfree a ha b hb c hc hab hac hbc)
        (fun a _ b _ hab => hcovered a b hab)
      rw [hU] at htr
      exact hfail htr
    have hdeg18 : ∀ v, (univ.filter (G.Adj v)).card ≤ 18 := fun v => by
      have := hdeg v; omega
    have hkns19 : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
        t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card := fun m0 t0 hm3 hmn ht0 =>
      hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega))
    exact Threshold19.threshold_bound19 h110 h4 hdeg18 halpha hkns19
  · by_cases h108 : n ≤ 108
    · rw [hEq19]
      exact h106_108 n hEq19 h106 h108 G h4
        (fun v => by have := hdeg v; omega) hcod hcovered hfolk
        (fun h => htau2 (by omega))
        (fun m0 t0 hm3 hmn ht0 => hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega)))
    · have hn109 : n = 109 := by omega
      subst hn109
      rw [hEq19]
      exact h109 G hEq19 h4
        (fun v => by have := hdeg v; omega) hcod hcovered hfolk
        (fun h => htau2 (by change Erdos151.H 108 = Erdos151.H 109; omega))
        (fun m0 t0 hm3 hmn ht0 => hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega)))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
