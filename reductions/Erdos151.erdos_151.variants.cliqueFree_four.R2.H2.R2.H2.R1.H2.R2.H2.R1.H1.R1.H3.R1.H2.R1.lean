import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Complete Closure of Pure-Triangle `H(n) = 18`

Unconditionally eliminates the entire threshold `Erdos151.H n = 18` from the pure-triangle
(no-lone-edge) branch `...R1.H1.R1.H3.R1.H2` (`18 ≤ Erdos151.H n`), reducing it to:
- `H1`: pure-triangle `K_4`-free graphs at `Erdos151.H n = 19`,
- `H2`: pure-triangle `K_4`-free graphs at `20 ≤ Erdos151.H n`.

All orders at `Erdos151.H n = 18` are ruled out unconditionally:
1. `n ≤ 98`: ruled out by a compact (~99 KiB), order-24-stabilizer symmetry-reduced, pure-kernel
   proof of `R(3, 18) ≥ 99` via a 98-vertex 17-regular triangle-free Cayley graph on
   `ℤ/2ℤ × ℤ/7ℤ × ℤ/7ℤ ≅ ℤ/14ℤ × ℤ/7ℤ`.
2. `n ≥ 117`: ruled out directly by the parent Full-Link Peeling hypothesis at `k = 17`
   (`2 * (n - 1) * (n - 17) ≤ 272 * max (308 - 2 * n) 84`).
3. `99 ≤ n ≤ 116`: ruled out by combining:
   - parity-sharpened inductive Ramsey bounds `R(3, 6) ≤ 19`, `R(4, 5) ≤ 31`, `R(4, 6) ≤ 50`,
     `R(3, 7) ≤ 26`, `R(4, 7) ≤ 75`;
   - a Ramsey-bipartite zero-neighbor outsider bound `|U₀| ≤ {0, 1, 3, 5, 8, 11, 17}` for
     `r = 18 - d ∈ {1..7}` (via a maximum independent set `I₁ ⊆ U₀`, bounding `|U₀| ≤ R(4, |I₁|+1) - 1`
     and `|U₀ \ I₁| ≤ R(4, r - |I₁|) - 1`);
   - a simultaneous two-neighbor and single-neighbor swap `2 * |B| + |U₁| ≤ d * (18 - d)`
     (replacing `p ∈ N(w)` by `B(p) ∪ U₁(p)` preserves triangle-freeness);
   - `2 * E(z) + 22 ≤ 13 * kz(z)` and `60 * t ≤ ∑ S + 30 * ∑ d`, giving per-vertex
     `60 * T + 2 * S + 60 * d ≤ 4741`, contradicting KNS `27/7/6` (`m0 = 35, t0 = 41`,
     `480 * t > 4741 * n`) on all `99 ≤ n ≤ 116`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1



section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold18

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


end Threshold18

end


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Threshold18

private abbrev NoTriangle {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private abbrev AllHaveTriangle {m : ℕ} (G : SimpleGraph (Fin m)) : Prop :=
  ∀ U : Finset (Fin m), U.card = 18 →
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

private noncomputable abbrev twiceEdges {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : ℕ :=
  ∑ x ∈ S, (S.filter (G.Adj x)).card

/-- Parity-sharpened Ramsey step: if `a` and `b` are both even, a `(a-1)`-regular graph on
`a + b - 1` vertices is impossible, giving `R(3, 6) ≤ 19`, `R(4, 5) ≤ 31`, `R(4, 7) ≤ 75`. -/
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
    {U : Finset (Fin m)} (halpha : AllHaveTriangle G) (hU : NoTriangle G U) : U.card ≤ 17 := by
  by_contra! h
  obtain ⟨V, hVU, hV⟩ := le_card_iff_exists_subset_card.mp (show 18 ≤ U.card by omega)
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

/-- Simultaneous two-neighbor + single-neighbor swap: replacing `p ∈ N` by BOTH the
two-neighbor edge-block outsiders `B(p)` AND the single-neighbor outsiders `U₁(p)` preserves
triangle-freeness, giving `2 * |B| + |U₁| ≤ d * (18 - d)`. -/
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
    2 * B.card + U₁.card ≤ N.card * (18 - N.card) := by
  have hrow : ∀ p ∈ N, ((B ∪ U₁).filter (G.Adj p)).card ≤ 18 - N.card := by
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
    _ ≤ N.card * (18 - N.card) := by
        simpa only [sum_const, smul_eq_mul] using sum_le_sum hrow

/-- Ramsey-bipartite zero-neighbor outsider bound using a maximum independent set `I₁ ⊆ U₀`:
`|U₀| ≤ R(4, |I₁| + 1) - 1` and `|U₀ \ I₁| ≤ R(4, r - |I₁|) - 1` (since `I₁ ∪ I₂` is bipartite,
hence triangle-free), yielding `|U₀| ≤ {0, 1, 3, 5, 8, 11, 17}` for `r = 1..7`. -/
private def u0Cap18 (r : ℕ) : ℕ :=
  match r with
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 3
  | 4 => 5
  | 5 => 8
  | 6 => 11
  | _ => 17

private lemma zero_nbr_ramsey_bipartite_le {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N R : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R)
    (hdlo : 11 ≤ N.card) (hdhi : N.card ≤ 17) :
    (R.filter (fun z => (N.filter (G.Adj z)).card = 0)).card ≤ u0Cap18 (18 - N.card) := by
  let U₀ := R.filter (fun z => (N.filter (G.Adj z)).card = 0)
  let r := 18 - N.card
  change U₀.card ≤ u0Cap18 r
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
  have hU₀_eq : (U₀ \ I₁).card + I₁.card = U₀.card := card_sdiff_add_card_eq_card hI₁sub
  -- Ramsey upper bounds on U₀ (no indep of size I₁.card + 1) and U₀ \ I₁ (no indep of size r - I₁.card)
  have hR1 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 1) → S.card < 1 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_1 G S hge; have := h J hJ hJi; omega
  have hR2 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 2) → S.card < 4 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_2 hG S hge; have := h J hJ hJi; omega
  have hR3 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 3) → S.card < 9 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_3 hG S hge; have := h J hJ hJi; omega
  have hR4 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 4) → S.card < 18 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_4 hG S hge; have := h J hJ hJi; omega
  have hB1_0 : I₁.card = 0 → U₀.card = 0 := fun ha => by
    have := hR1 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
  have hB1_1 : I₁.card = 1 → U₀.card ≤ 3 := fun ha => by
    have := hR2 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
  have hB1_2 : I₁.card = 2 → U₀.card ≤ 8 := fun ha => by
    have := hR3 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
  have hB1_3 : I₁.card = 3 → U₀.card ≤ 17 := fun ha => by
    have := hR4 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
  have hB2_1 : r - I₁.card = 1 → (U₀ \ I₁).card = 0 := fun hr => by
    have := hR1 (U₀ \ I₁) (fun J hJ hJi => by have := hNoBig2 J hJ hJi; omega); omega
  have hB2_2 : r - I₁.card = 2 → (U₀ \ I₁).card ≤ 3 := fun hr => by
    have := hR2 (U₀ \ I₁) (fun J hJ hJi => by have := hNoBig2 J hJ hJi; omega); omega
  have hB2_3 : r - I₁.card = 3 → (U₀ \ I₁).card ≤ 8 := fun hr => by
    have := hR3 (U₀ \ I₁) (fun J hJ hJi => by have := hNoBig2 J hJ hJi; omega); omega
  have hr1 : 1 ≤ r := by omega
  have hr7 : r ≤ 7 := by omega
  have ha6 : I₁.card ≤ 6 := by omega
  generalize hr_eq : r = rr at hr1 hr7 hI₁le hB2_1 hB2_2 hB2_3 ⊢
  generalize ha_eq : I₁.card = aa at ha6 hI₁le hU₀_eq hB1_0 hB1_1 hB1_2 hB1_3 hB2_1 hB2_2 hB2_3 ⊢
  interval_cases rr <;> interval_cases aa <;>
    (try have := hB1_0 rfl) <;> (try have := hB1_1 rfl) <;> (try have := hB1_2 rfl) <;> (try have := hB1_3 rfl) <;>
    (try have := hB2_1 rfl) <;> (try have := hB2_2 rfl) <;> (try have := hB2_3 rfl) <;>
    simp only [u0Cap18] at * <;> omega

private lemma local_count_arith {m d T S aCard bCard u0 u1 pos sumA sumRA : ℕ}
    (hm : 99 ≤ m) (hd11 : 11 ≤ d) (hd17 : d ≤ 17)
    (hMantelT : 2 * T ≤ d * d) (hEvenT : Even T)
    (hcross : sumA + sumRA + T ≤ 16 * d)
    (hA11 : d = 11 → 13 ≤ aCard) (hA12 : d = 12 → 37 ≤ aCard)
    (hA13 : d = 13 → 55 ≤ aCard) (hA14 : d = 14 → 67 ≤ aCard)
    (hA15 : d = 15 → 75 ≤ aCard) (hA16 : d = 16 → 79 ≤ aCard) (hA17 : d = 17 → 81 ≤ aCard)
    (hU11 : d = 11 → u0 ≤ 17) (hU12 : d = 12 → u0 ≤ 11)
    (hU13 : d = 13 → u0 ≤ 8) (hU14 : d = 14 → u0 ≤ 5)
    (hU15 : d = 15 → u0 ≤ 3) (hU16 : d = 16 → u0 ≤ 1) (hU17 : d = 17 → u0 ≤ 0)
    (hSwap : 2 * bCard + u1 ≤ d * (18 - d))
    (hA_charge : 3 * aCard ≤ sumA + bCard)
    (hPosCard : pos + aCard + u0 = m - 1 - d)
    (hPosCharge : 2 * pos ≤ sumRA + u1)
    (hPos1 : pos ≤ sumRA)
    (hA2 : 2 * aCard ≤ sumA) :
    T ≤ 60 ∧ (2 * S + 22 * aCard ≤ 13 * sumA → 60 * T + 2 * S + 60 * d ≤ 4741) := by
  obtain ⟨qT, hqT⟩ := hEvenT
  have hT : T ≤ 60 := by
    interval_cases d
    · have := hA11 rfl; have := hU11 rfl; omega
    · have := hA12 rfl; have := hU12 rfl; omega
    · have := hA13 rfl; have := hU13 rfl; omega
    · have := hA14 rfl; have := hU14 rfl; omega
    · have := hA15 rfl; have := hU15 rfl; omega
    · have := hA16 rfl; have := hU16 rfl; omega
    · have := hA17 rfl; have := hU17 rfl; omega
  refine ⟨hT, fun htotal => ?_⟩
  interval_cases d
  · have := hA11 rfl; have := hU11 rfl; omega
  · have := hA12 rfl; have := hU12 rfl; omega
  · have := hA13 rfl; have := hU13 rfl; omega
  · have := hA14 rfl; have := hU14 rfl; omega
  · have := hA15 rfl; have := hU15 rfl; omega
  · have := hA16 rfl; have := hU16 rfl; omega
  · have := hA17 rfl; have := hU17 rfl; omega

private lemma local_count {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 99 ≤ m)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 17)
    (halpha : AllHaveTriangle G) (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let T := twiceEdges G N
    let S := ∑ z ∈ (univ.erase w) \ N, twiceEdges G (N.filter (G.Adj z))
    60 * T + 2 * S + 60 * N.card ≤ 4741 := by
  have hsetup := local_peeling_setup_gen (k := 17) (by omega) hG hdegree halpha w
  dsimp only at hsetup ⊢
  let N := univ.filter (G.Adj w)
  let R := (univ.erase w) \ N
  let T := twiceEdges G N
  let E : Fin m → ℕ := fun z => twiceEdges G (N.filter (G.Adj z))
  let kz : Fin m → ℕ := fun z => (N.filter (G.Adj z)).card
  let S := ∑ z ∈ R, E z
  let A := R.filter (fun z => 0 < E z)
  let d := N.card
  change 60 * T + 2 * S + 60 * d ≤ 4741
  change (2 * T ≤ d * d) ∧ Even T ∧ (S = ∑ z ∈ A, E z) ∧ Even S ∧
    ((∑ z ∈ R, kz z) + T ≤ 16 * d) ∧ (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * E z ≤ kz z * kz z) ∧ (∀ z ∈ R, E z ≤ T) ∧
    (∀ z ∈ R, Even (E z)) ∧ _ at hsetup
  obtain ⟨hMantelT, hEvenT, hS, _, hcross, hmin, hMantelE, hEt, _, hRam⟩ := hsetup
  change ∀ r4 : ℕ, (∀ U : Finset (Fin m), r4 ≤ U.card →
    ∃ I ⊆ U, I.card = (18 : ℕ) - d ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
    m ≤ d + A.card + r4 at hRam
  have hd : d ≤ 17 := hdegree w
  have hkz : ∀ z, kz z ≤ d := fun z => card_le_card (filter_subset _ _)
  by_cases hd10 : d ≤ 10
  · have hd2 : d * d ≤ 100 := Nat.mul_le_mul hd10 hd10
    have hT : T ≤ 50 := by omega
    have hpoint : ∀ z ∈ R, 2 * E z ≤ 10 * kz z := fun z hz =>
      (hMantelE z hz).trans (Nat.mul_le_mul_right _ ((hkz z).trans hd10))
    have hSbound : 2 * S ≤ 10 * ∑ z ∈ R, kz z := by
      simp only [S, mul_sum]; exact sum_le_sum hpoint
    omega
  · have hA : (d = 11 → 13 ≤ A.card) ∧ (d = 12 → 37 ≤ A.card) ∧
        (d = 13 → 55 ≤ A.card) ∧ (d = 14 → 67 ≤ A.card) ∧
        (d = 15 → 75 ≤ A.card) ∧ (d = 16 → 79 ≤ A.card) ∧ (d = 17 → 81 ≤ A.card) := by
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
    change 2 * B.card + U₁.card ≤ d * (18 - d) at hSwap
    have hA_charge : 3 * A.card ≤ (∑ z ∈ A, kz z) + B.card := by
      have hpt : ∀ z ∈ A, 3 ≤ kz z + if kz z = 2 then 1 else 0 := fun z hz => by
        have := hmin z hz; split <;> omega
      have h := sum_le_sum hpt
      simp only [sum_const, smul_eq_mul, sum_add_distrib] at h
      rw [← card_filter] at h
      simpa [B, mul_comm] using h
    let U₀ := R.filter (fun z => kz z = 0)
    have hU₀ : U₀.card ≤ u0Cap18 (18 - d) :=
      zero_nbr_ramsey_bipartite_le hG halpha hN disjoint_sdiff_self_right (by omega) hd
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
      have hU₁sub : (R \ (A ∪ U₀)).filter (fun z => kz z = 1) ⊆ U₁ :=
        filter_subset_filter _ hPosSub
      have hU₁le := card_le_card hU₁sub
      have hSumle : ∑ z ∈ R \ (A ∪ U₀), kz z ≤ ∑ z ∈ R \ A, kz z :=
        sum_le_sum_of_subset hPosSub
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
    have hU₀_cases : (d = 11 → U₀.card ≤ 17) ∧ (d = 12 → U₀.card ≤ 11) ∧
        (d = 13 → U₀.card ≤ 8) ∧ (d = 14 → U₀.card ≤ 5) ∧
        (d = 15 → U₀.card ≤ 3) ∧ (d = 16 → U₀.card ≤ 1) ∧ (d = 17 → U₀.card ≤ 0) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intro he; rw [he] at hU₀; exact hU₀)
    obtain ⟨hU11, hU12, hU13, hU14, hU15, hU16, hU17⟩ := hU₀_cases
    obtain ⟨hA11, hA12, hA13, hA14, hA15, hA16, hA17⟩ := hA
    have harith := local_count_arith hm (by omega) hd hMantelT hEvenT (by omega)
      hA11 hA12 hA13 hA14 hA15 hA16 hA17 hU11 hU12 hU13 hU14 hU15 hU16 hU17
      hSwap hA_charge hPosCard hPosCharge hPos1 hA2 (S := S)
    have hTmax : T ≤ 60 := harith.1
    have hptE : ∀ z ∈ A, 2 * E z + 22 ≤ 13 * kz z := by
      intro z hz
      have hzR := (mem_filter.mp hz).1
      have hmantel := hMantelE z hzR
      have hlo := hmin z hz
      have hle := hEt z hzR
      have hkd := hkz z
      by_cases hsmall : kz z ≤ 11
      · interval_cases kz z <;> omega
      · omega
    have htotal : 2 * S + 22 * A.card ≤ 13 * ∑ z ∈ A, kz z := by
      calc 2 * S + 22 * A.card = ∑ z ∈ A, (2 * E z + 22) := by
            rw [hS, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm A.card 22]
        _ ≤ 13 * ∑ z ∈ A, kz z := by rw [mul_sum]; exact sum_le_sum hptE
    exact harith.2 htotal

private lemma triangle_lower_bound {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 99 ≤ m) (hn : m ≤ 116)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) :
    4741 * m < 480 * (G.cliqueFinset 3).card := by
  have h := hcount 35 41 (by omega) (by omega) (fun t ht => by omega)
  have h35 : (35 : ℕ).choose 3 = 6545 := by decide
  have h99 : (99 : ℕ).choose 3 = 156849 := by decide
  have h100 : (100 : ℕ).choose 3 = 161700 := by decide
  have h101 : (101 : ℕ).choose 3 = 166650 := by decide
  have h102 : (102 : ℕ).choose 3 = 171700 := by decide
  have h103 : (103 : ℕ).choose 3 = 176851 := by decide
  have h104 : (104 : ℕ).choose 3 = 182104 := by decide
  have h105 : (105 : ℕ).choose 3 = 187460 := by decide
  have h106 : (106 : ℕ).choose 3 = 192920 := by decide
  have h107 : (107 : ℕ).choose 3 = 198485 := by decide
  have h108 : (108 : ℕ).choose 3 = 204156 := by decide
  have h109 : (109 : ℕ).choose 3 = 209934 := by decide
  have h110 : (110 : ℕ).choose 3 = 215820 := by decide
  have h111 : (111 : ℕ).choose 3 = 221815 := by decide
  have h112 : (112 : ℕ).choose 3 = 227920 := by decide
  have h113 : (113 : ℕ).choose 3 = 234136 := by decide
  have h114 : (114 : ℕ).choose 3 = 240464 := by decide
  have h115 : (115 : ℕ).choose 3 = 246905 := by decide
  have h116 : (116 : ℕ).choose 3 = 253460 := by decide
  interval_cases m
  · rw [h99, h35] at h; omega
  · rw [h100, h35] at h; omega
  · rw [h101, h35] at h; omega
  · rw [h102, h35] at h; omega
  · rw [h103, h35] at h; omega
  · rw [h104, h35] at h; omega
  · rw [h105, h35] at h; omega
  · rw [h106, h35] at h; omega
  · rw [h107, h35] at h; omega
  · rw [h108, h35] at h; omega
  · rw [h109, h35] at h; omega
  · rw [h110, h35] at h; omega
  · rw [h111, h35] at h; omega
  · rw [h112, h35] at h; omega
  · rw [h113, h35] at h; omega
  · rw [h114, h35] at h; omega
  · rw [h115, h35] at h; omega
  · rw [h116, h35] at h; omega

private lemma threshold_bound {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 99 ≤ m) (hn : m ≤ 116)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 17)
    (halpha : AllHaveTriangle G)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hLower := triangle_lower_bound hm hn hcount
  have hT := sum_link_ordered_edges_eq_six_tri G
  have hS := sum_twoS_lower_r5 hG
  have hUpper : (∑ w : Fin m, (60 * twiceEdges G (univ.filter (G.Adj w)) +
      2 * (∑ z ∈ (univ.erase w) \ univ.filter (G.Adj w),
        twiceEdges G ((univ.filter (G.Adj w)).filter (G.Adj z))) +
      60 * (univ.filter (G.Adj w)).card)) ≤ 4741 * m := by
    calc _ ≤ ∑ _w : Fin m, (4741 : ℕ) := sum_le_sum fun w _ => local_count hm hG hdegree halpha w
      _ = 4741 * m := by simp [mul_comm]
  simp_rw [sum_add_distrib, ← mul_sum] at hUpper
  dsimp only [twiceEdges] at hUpper
  dsimp only at hT hS
  omega

end Threshold18

end



namespace R318Witness

open Finset SimpleGraph
open scoped Classical

private def S_mask : ℕ := 0x404020501086080844006018

private def rows : Array ℕ := #[
  0x404020501086080844006018, 0x808040a0200e1010880080b0, 0x101008100c01c202100210160,
  0x2020102010138404200420241, 0xc0204020270808400840403, 0x1014080404e1010011080806,
  0x2028100808c206002210100c, 0x201028084310042200300c02, 0x402050100720084400405804,
  0x804080600e4010801080b008, 0x1008100809c80210021012090, 0x20102010138024200420201a0,
  0xa0402027004800884040340, 0x140804046109001108080601, 0x81404218808110018060101,
  0x1028080390102200202c0202, 0x204030072020400840580404, 0x4080404e4040801080904808,
  0x8100809c018100210100d010, 0x102010138020204420201a020, 0x20402023084040884040300c0,
  0xa0210c40402800c03008084, 0x140401c80805001016010108, 0x20180390100804202c020210,
  0x402027202010084048240420, 0x80404e00c020108080680840, 0x100809c010140210100d01001,
  0x2010118420280420201806002, 0x1010862020102060180404220, 0x20200e4040204080b00808440,
  0xc01c8080408101601010801, 0x101390100810202412021002, 0x202700601020404034042004,
  0x404e0080a040808068080088, 0x808c210140810100c0300110, 0x84310100814100c020211001,
  0x1007202010280058040422002, 0x200e4040204020b0080840084, 0x9c808040804120901080108,
  0x138030081008201a02100210, 0x270040502010403404004420, 0x461080a04020806018008840,
  0x218808040a0206010108800c0, 0x390100814040c02021100101, 0x720201020181804042004202,
  0xe40402040203048084008404, 0x1c018040804040d0108010808, 0x38020281008081a0200221010,
  0x3084050201010300c00442020, 0x10108800c030202010280843, 0x202110010160404020501007,
  0x4042004202c080804080600e, 0x80840084048301008100809c, 0x1010801080806060102010138,
  0x202002210100c080a04020270, 0xc0044202018101408040461, 0x84400601804100814042188,
  0x10880080b008201028080390, 0x210021016010402040300720, 0x420042024120804080404e40,
  0x840084040341008100809c01, 0x1001108080680050201013802, 0x2002210100c020a0402023084,
  0x2200300c0202040a0210c404, 0x44004058040408140401c808, 0x801080b00808102018039010,
  0x1002101209010204020272020, 0x200420201a0204080404e00c0, 0x884040340408100809c0101,
  0x110808060181020101184202, 0x1001806010108050108620201, 0x200202c0202100a0200e40402,
  0x84058040420100c01c80804, 0x108090480840201013901008, 0x210100d01080402027006010,
  0x420201a0200280404e0080a0, 0x84040300c00500808c210140, 0xc0300808440808431010081,
  0x101601010881010072020102, 0x202c020210020600e4040204, 0x4048240420040809c8080408,
  0x808068084008101380300810, 0x10100d0100110202700405020, 0x202018060022040461080a040,
  0x20180404220024218808040a0, 0xb0080844004803901008140, 0x160101080109007202010201,
  0x24120210021004e404020402, 0x40340420042009c018040804, 0x806808008840138020281008,
  0x100c030011080230840502010, 0xc020211001810c4040205010, 0x18040422002021c808040a020,
  0x30080840084043901008100c0, 0x2090108010808720201020101, 0x1a0210021010e00c02040202,
  0x340400442021c01014080404, 0x601800884041842028100808
]

private def R (v : ℕ) : ℕ := rows[v]?.getD 0

private def t (i j : Fin 98) : Bool := (R i.val).testBit j.val

private def sub98 (a b : ℕ) : ℕ :=
  49 * ((a / 49 + 2 - b / 49) % 2) +
  7 * (((a / 7) % 7 + 7 - (b / 7) % 7) % 7) +
  (a % 7 + 7 - b % 7) % 7

private def add98 (a b : ℕ) : ℕ :=
  49 * ((a / 49 + b / 49) % 2) +
  7 * (((a / 7) % 7 + (b / 7) % 7) % 7) +
  (a % 7 + b % 7) % 7

private lemma sub98_lt (a b : ℕ) : sub98 a b < 98 := by
  unfold sub98; omega

private lemma add_sub_mod (x y m : ℕ) (hx : x < m) (hy : y < m) :
    ((x + m - y) % m + y) % m = x := by
  by_cases h : y ≤ x
  · have h1 : (x + m - y) % m = x - y := by
      rw [show x + m - y = (x - y) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show x - y + y = x by omega, Nat.mod_eq_of_lt hx]
  · have h1 : (x + m - y) % m = x + m - y := Nat.mod_eq_of_lt (by omega)
    rw [h1, show x + m - y + y = x + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma add98_sub98 (a d : ℕ) (ha : a < 98) (hd : d < 98) :
    add98 (sub98 a d) d = a := by
  unfold add98 sub98
  have hdiv49 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → (49 * p + 7 * u + w) / 49 = p := fun _ _ _ _ _ _ => by omega
  have hmid7 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → ((49 * p + 7 * u + w) / 7) % 7 = u := fun _ _ _ _ _ _ => by omega
  have hmod7 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → (49 * p + 7 * u + w) % 7 = w := fun _ _ _ _ _ _ => by omega
  rw [hdiv49 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmid7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmod7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      add_sub_mod (a / 49) (d / 49) 2 (by omega) (by omega),
      add_sub_mod ((a / 7) % 7) ((d / 7) % 7) 7 (by omega) (by omega),
      add_sub_mod (a % 7) (d % 7) 7 (by omega) (by omega)]
  omega

private lemma sub_mod_sub_mod (x y d m : ℕ) (hx : x < m) (hy : y < m) (hd : d < m) :
    ((x + m - d) % m + m - (y + m - d) % m) % m = (x + m - y) % m := by
  by_cases hxd : d ≤ x <;> by_cases hyd : d ≤ y
  · have h1 : (x + m - d) % m = x - d := by rw [show x + m - d = (x - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (y + m - d) % m = y - d := by rw [show y + m - d = (y - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]; congr 1; omega
  · have h1 : (x + m - d) % m = x - d := by rw [show x + m - d = (x - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (y + m - d) % m = y + m - d := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, show x - d + m - (y + m - d) = x - y by omega, show x + m - y = (x - y) + m by omega, Nat.add_mod_right]
  · have h1 : (x + m - d) % m = x + m - d := Nat.mod_eq_of_lt (by omega)
    have h2 : (y + m - d) % m = y - d := by rw [show y + m - d = (y - d) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2, show x + m - d + m - (y - d) = (x + m - y) + m by omega, Nat.add_mod_right]
  · have h1 : (x + m - d) % m = x + m - d := Nat.mod_eq_of_lt (by omega)
    have h2 : (y + m - d) % m = y + m - d := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; congr 1; omega

private lemma sub98_sub98 (a b d : ℕ) (ha : a < 98) (hb : b < 98) (hd : d < 98) :
    sub98 (sub98 a d) (sub98 b d) = sub98 a b := by
  unfold sub98
  have hdiv49 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → (49 * p + 7 * u + w) / 49 = p := fun _ _ _ _ _ _ => by omega
  have hmid7 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → ((49 * p + 7 * u + w) / 7) % 7 = u := fun _ _ _ _ _ _ => by omega
  have hmod7 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → (49 * p + 7 * u + w) % 7 = w := fun _ _ _ _ _ _ => by omega
  rw [hdiv49 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hdiv49 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmid7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmid7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmod7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmod7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      sub_mod_sub_mod (a / 49) (b / 49) (d / 49) 2 (by omega) (by omega) (by omega),
      sub_mod_sub_mod ((a / 7) % 7) ((b / 7) % 7) ((d / 7) % 7) 7 (by omega) (by omega) (by omega),
      sub_mod_sub_mod (a % 7) (b % 7) (d % 7) 7 (by omega) (by omega) (by omega)]

private lemma sub98_self (a : ℕ) (_ha : a < 98) : sub98 a a = 0 := by
  unfold sub98; omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t_eq_cayley : ∀ a b : Fin 98, t a b = S_mask.testBit (sub98 a.val b.val) := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma t_symm : ∀ a b : Fin 98, t a b = t b a := by decide +kernel

private lemma t_irrefl : ∀ a : Fin 98, t a a = false := by decide +kernel

private def G : SimpleGraph (Fin 98) where
  Adj i j := t i j = true
  symm := ⟨fun i j h => by simpa [t_symm i j] using h⟩
  loopless := ⟨fun i h => by simp [t_irrefl i] at h⟩

private def shift (d x : Fin 98) : Fin 98 := ⟨sub98 x.val d.val, sub98_lt _ _⟩

private lemma shift_inj (d : Fin 98) : Function.Injective (shift d) := by
  intro x y h
  have hv : sub98 x.val d.val = sub98 y.val d.val := congrArg Fin.val h
  have := congrArg (fun z => add98 z d.val) hv
  rw [add98_sub98 x.val d.val x.isLt d.isLt, add98_sub98 y.val d.val y.isLt d.isLt] at this
  exact Fin.ext this

private lemma shift_adj (d a b : Fin 98) : t (shift d a) (shift d b) = t a b := by
  rw [t_eq_cayley, t_eq_cayley]
  simp only [shift, sub98_sub98 a.val b.val d.val a.isLt b.isLt d.isLt]

private lemma edge_zero_disjoint : ∀ b : Fin 98, t 0 b = true → (R 0 &&& R b.val) = 0 := by
  decide +kernel

private lemma triangle_free : G.CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hs
  let b' := shift a b
  let c' := shift a c
  have h0b : t 0 b' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub98_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hab
  have h0c : t 0 c' = true := by
    have h0 : shift a a = 0 := Fin.ext (sub98_self a.val a.isLt)
    rw [← h0, shift_adj]; exact hac
  have hbc' : t b' c' = true := by rw [shift_adj]; exact hbc
  have hz := congrArg (fun m : ℕ => m.testBit c'.val) (edge_zero_disjoint b' h0b)
  change (R 0).testBit c'.val = true at h0c
  change (R b'.val).testBit c'.val = true at hbc'
  simp [Nat.testBit_and, h0c, hbc'] at hz

/- Order-24 stabilizer subgroup `H ≤ GL₂(ℤ/7ℤ)` preserving `S_mask`. -/
private def stabMats : Array (ℕ × ℕ × ℕ × ℕ) := #[
  (0,1,5,4), (0,2,5,5), (0,3,2,0), (0,4,5,0), (0,5,2,2), (0,6,2,3), (1,0,0,1), (1,1,0,4), (1,5,0,2), (2,0,1,1), (2,2,1,5), (2,3,1,0), (3,0,4,6), (3,1,4,4), (3,3,4,0), (4,0,3,1), (4,4,3,0), (4,6,3,3), (5,0,6,6), (5,4,6,0), (5,5,6,2), (6,0,0,6), (6,2,0,5), (6,6,0,3)
]
private def stabInvArr : Array ℕ := #[11, 14, 3, 2, 16, 19, 6, 8, 7, 15, 20, 0, 18, 17, 1, 9, 4, 13, 12, 5, 10, 21, 23, 22]

private def matApp (m11 m12 m21 m22 x : ℕ) : ℕ :=
  49 * (x / 49) +
  7 * ((m11 * ((x / 7) % 7) + m12 * (x % 7)) % 7) +
  (m21 * ((x / 7) % 7) + m22 * (x % 7)) % 7

private lemma matApp_lt (m11 m12 m21 m22 x : ℕ) (hx : x < 98) : matApp m11 m12 m21 m22 x < 98 := by
  unfold matApp; omega

private def stab (k : Fin 24) (x : Fin 98) : Fin 98 :=
  let (m11, m12, m21, m22) := stabMats[k.val]?.getD (1, 0, 0, 1)
  ⟨matApp m11 m12 m21 m22 x.val, matApp_lt _ _ _ _ _ x.isLt⟩

private def stabInv (k : Fin 24) : Fin 24 := ⟨(stabInvArr[k.val]?.getD 0) % 24, Nat.mod_lt _ (by omega)⟩

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma stab_left_inv : ∀ k : Fin 24, ∀ x : Fin 98, stab (stabInv k) (stab k x) = x := by
  decide +kernel

private lemma stab_inj (k : Fin 24) : Function.Injective (stab k) := by
  intro x y h
  have := congrArg (stab (stabInv k)) h
  simpa [stab_left_inv] using this

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma stab_S_inv : ∀ k : Fin 24, ∀ x : Fin 98,
    S_mask.testBit (stab k x).val = S_mask.testBit x.val := by
  decide +kernel

private lemma lin_sub_mod7 (c1 c2 u1 w1 u2 w2 : ℕ) (hu1 : u1 < 7) (hw1 : w1 < 7)
    (hu2 : u2 < 7) (hw2 : w2 < 7) :
    ((c1 * u1 + c2 * w1) % 7 + 7 - (c1 * u2 + c2 * w2) % 7) % 7 =
      (c1 * ((u1 + 7 - u2) % 7) + c2 * ((w1 + 7 - w2) % 7)) % 7 := by
  have hsub : ∀ p q : ℕ, p < 7 → q < 7 → ∃ k : ℕ, (p + 7 - q) % 7 + q = p + 7 * k := by
    intro p q hp hq
    by_cases h : q ≤ p
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  obtain ⟨ku, hku⟩ := hsub u1 u2 hu1 hu2
  obtain ⟨kw, hkw⟩ := hsub w1 w2 hw1 hw2
  have hA : (c1 * ((u1 + 7 - u2) % 7) + c2 * ((w1 + 7 - w2) % 7)) + (c1 * u2 + c2 * w2) =
      (c1 * u1 + c2 * w1) + 7 * (c1 * ku + c2 * kw) := by
    calc (c1 * ((u1 + 7 - u2) % 7) + c2 * ((w1 + 7 - w2) % 7)) + (c1 * u2 + c2 * w2)
        = c1 * ((u1 + 7 - u2) % 7 + u2) + c2 * ((w1 + 7 - w2) % 7 + w2) := by ring
      _ = c1 * (u1 + 7 * ku) + c2 * (w1 + 7 * kw) := by rw [hku, hkw]
      _ = (c1 * u1 + c2 * w1) + 7 * (c1 * ku + c2 * kw) := by ring
  set L := (c1 * u1 + c2 * w1) % 7
  set R_ := (c1 * u2 + c2 * w2) % 7
  set M := (c1 * ((u1 + 7 - u2) % 7) + c2 * ((w1 + 7 - w2) % 7)) % 7
  have hmod := congrArg (· % 7) hA
  rw [Nat.add_mul_mod_self_left] at hmod
  have hmod2 : (M + R_) % 7 = L := by
    calc (M + R_) % 7 = ((c1 * ((u1 + 7 - u2) % 7) + c2 * ((w1 + 7 - w2) % 7)) + (c1 * u2 + c2 * w2)) % 7 := by
          exact (Nat.add_mod _ _ 7).symm
      _ = L := hmod
  have hL : L < 7 := Nat.mod_lt _ (by omega)
  have hR : R_ < 7 := Nat.mod_lt _ (by omega)
  have hM : M < 7 := Nat.mod_lt _ (by omega)
  omega

private lemma matApp_sub98 (m11 m12 m21 m22 : ℕ) (a b : Fin 98) :
    sub98 (matApp m11 m12 m21 m22 a.val) (matApp m11 m12 m21 m22 b.val) =
      matApp m11 m12 m21 m22 (sub98 a.val b.val) := by
  have ha := a.isLt; have hb := b.isLt
  have hdiv49 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → (49 * p + 7 * u + w) / 49 = p := fun _ _ _ _ _ _ => by omega
  have hmid7 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → ((49 * p + 7 * u + w) / 7) % 7 = u := fun _ _ _ _ _ _ => by omega
  have hmod7 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → (49 * p + 7 * u + w) % 7 = w := fun _ _ _ _ _ _ => by omega
  unfold matApp sub98
  rw [hdiv49 _ _ _ (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hdiv49 _ _ _ (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmid7 _ _ _ (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmid7 _ _ _ (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmod7 _ _ _ (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmod7 _ _ _ (by omega) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hdiv49 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmid7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmod7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      lin_sub_mod7 m11 m12 ((a.val / 7) % 7) (a.val % 7) ((b.val / 7) % 7) (b.val % 7)
        (by omega) (by omega) (by omega) (by omega),
      lin_sub_mod7 m21 m22 ((a.val / 7) % 7) (a.val % 7) ((b.val / 7) % 7) (b.val % 7)
        (by omega) (by omega) (by omega) (by omega)]

private lemma stab_adj (k : Fin 24) (a b : Fin 98) : t (stab k a) (stab k b) = t a b := by
  rw [t_eq_cayley, t_eq_cayley]
  have hsub : sub98 (stab k a).val (stab k b).val = (stab k ⟨sub98 a.val b.val, sub98_lt _ _⟩).val := by
    dsimp only [stab]
    exact matApp_sub98 _ _ _ _ a b
  rw [hsub]
  exact stab_S_inv k ⟨sub98 a.val b.val, sub98_lt _ _⟩

/- Involution `x ↦ v₀ - x` on `ℤ/2ℤ × ℤ/7ℤ × ℤ/7ℤ` preserving adjacency. -/
private def invV (v : ℕ) (x : Fin 98) : Fin 98 := ⟨sub98 v x.val, sub98_lt _ _⟩

private lemma inv_sub_mod (v x m : ℕ) (hv : v < m) (hx : x < m) :
    (v + m - (v + m - x) % m) % m = x := by
  by_cases h : x ≤ v
  · have h1 : (v + m - x) % m = v - x := by
      rw [show v + m - x = (v - x) + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show v + m - (v - x) = x + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have h1 : (v + m - x) % m = v + m - x := Nat.mod_eq_of_lt (by omega)
    rw [h1, show v + m - (v + m - x) = x by omega, Nat.mod_eq_of_lt hx]

private lemma invV_invol (v : ℕ) (hv : v < 98) (x : Fin 98) : invV v (invV v x) = x := by
  apply Fin.ext
  have hx := x.isLt
  simp only [invV]
  unfold sub98
  have hdiv49 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → (49 * p + 7 * u + w) / 49 = p := fun _ _ _ _ _ _ => by omega
  have hmid7 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → ((49 * p + 7 * u + w) / 7) % 7 = u := fun _ _ _ _ _ _ => by omega
  have hmod7 : ∀ p u w : ℕ, p < 2 → u < 7 → w < 7 → (49 * p + 7 * u + w) % 7 = w := fun _ _ _ _ _ _ => by omega
  rw [hdiv49 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmid7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      hmod7 _ _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)),
      inv_sub_mod (v / 49) (x.val / 49) 2 (by omega) (by omega),
      inv_sub_mod ((v / 7) % 7) ((x.val / 7) % 7) 7 (by omega) (by omega),
      inv_sub_mod (v % 7) (x.val % 7) 7 (by omega) (by omega)]
  omega

private lemma invV_inj (v : ℕ) (hv : v < 98) : Function.Injective (invV v) :=
  fun _ _ h => by have := congrArg (invV v) h; rwa [invV_invol v hv, invV_invol v hv] at this

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma invV0_adj : ∀ a b : Fin 98, t (invV 57 a) (invV 57 b) = t a b := by
  decide +kernel

/- Pure-kernel certificate verifier for triangle-free `G` (`C_5`, matching, simplicial, dominance, fold, branch). -/

private def Indep (s : Finset (Fin 98)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (R x.val).testBit y.val = false

private def P (m k : ℕ) : Prop :=
  ∀ s : Finset (Fin 98), (∀ x ∈ s, m.testBit x.val = true) → Indep s → s.card < k

private def clrBit (m v : ℕ) : ℕ := m ^^^ (m &&& 2 ^ v)
private def clrv (m v : ℕ) : ℕ := let m' := clrBit m v; m' ^^^ (m' &&& R v)
private def rem2 (m a b : ℕ) : ℕ := m ^^^ (m &&& (2 ^ a ||| 2 ^ b))
private def rem5 (m a b c d e : ℕ) : ℕ :=
  m ^^^ (m &&& (2 ^ a ||| 2 ^ b ||| 2 ^ c ||| 2 ^ d ||| 2 ^ e))

private lemma tb_clrBit {m v x : ℕ} (h : m.testBit x = true) (hx : x ≠ v) :
    (clrBit m v).testBit x = true := by
  simp [clrBit, Nat.testBit_xor, Nat.testBit_and, h, Nat.testBit_two_pow_of_ne hx.symm]

private lemma tb_clear {r q x : ℕ} (h : r.testBit x = true) (hq : q.testBit x = false) :
    (r ^^^ (r &&& q)).testBit x = true := by
  simp [Nat.testBit_xor, Nat.testBit_and, h, hq]

private lemma mem_clrv {m v x : ℕ} (hm : m.testBit x = true) (hv : x ≠ v)
    (hn : (R v).testBit x = false) : (clrv m v).testBit x = true :=
  tb_clear (tb_clrBit hm hv) hn

private lemma indep_mono {s s' : Finset (Fin 98)} (hsub : s' ⊆ s) (h : Indep s) : Indep s' :=
  fun x hx y hy hne => h x (hsub hx) y (hsub hy) hne

private lemma card_le_erase_add_one {s : Finset (Fin 98)} {a : Fin 98} :
    s.card ≤ (s.erase a).card + 1 := by
  by_cases h : a ∈ s
  · exact (Finset.card_erase_add_one h).ge
  · rw [Finset.erase_eq_of_notMem h]; omega

private lemma erase_val (s : Finset (Fin 98)) (v : ℕ) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ v := by
  by_cases hv : v < 98
  · refine ⟨s.erase ⟨v, hv⟩, Finset.erase_subset _ _, card_le_erase_add_one, fun x hx h => ?_⟩
    exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
  · exact ⟨s, subset_rfl, by omega, fun x _ h => hv (h ▸ x.isLt)⟩

private lemma pair_erase (s : Finset (Fin 98)) (a b : ℕ) (hind : Indep s)
    (hab : (R a).testBit b = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 1 ∧ ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b := by
  by_cases hvs : ∃ x ∈ s, x.val = a
  · obtain ⟨x, hx, hxa⟩ := hvs
    refine ⟨s.erase x, Finset.erase_subset _ _, card_le_erase_add_one, fun y hy => ?_⟩
    obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
    refine ⟨fun h => hyx (Fin.ext (h.trans hxa.symm)), fun hyb => ?_⟩
    have hf := hind x hx y hys hyx.symm; rw [hxa, hyb] at hf; simp [hab] at hf
  · push Not at hvs
    obtain ⟨s', hss, hc, hv⟩ := erase_val s b
    exact ⟨s', hss, hc, fun x hx => ⟨hvs x (hss hx), hv x hx⟩⟩

private lemma c5_erase (s : Finset (Fin 98)) (a b c d e : ℕ) (hind : Indep s)
    (hab : (R a).testBit b = true) (hbc : (R b).testBit c = true)
    (hcd : (R c).testBit d = true) (hde : (R d).testBit e = true)
    (hea : (R e).testBit a = true) :
    ∃ s' ⊆ s, s.card ≤ s'.card + 2 ∧
      ∀ x ∈ s', x.val ≠ a ∧ x.val ≠ b ∧ x.val ≠ c ∧ x.val ≠ d ∧ x.val ≠ e := by
  by_cases ha : ∃ u ∈ s, u.val = a
  · obtain ⟨u, hu, hua⟩ := ha
    have hne_b : ∀ x ∈ s.erase u, x.val ≠ b := by
      intro x hx hxb; obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hf := hind u hu x hxs hxu.symm; rw [hua, hxb] at hf; simp [hab] at hf
    have hne_e : ∀ x ∈ s.erase u, x.val ≠ e := by
      intro x hx hxe; obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      have hf := hind x hxs u hu hxu; rw [hxe, hua] at hf; simp [hea] at hf
    obtain ⟨s', hs'sub, hs'card, hs'av⟩ :=
      pair_erase (s.erase u) c d (indep_mono (erase_subset _ _) hind) hcd
    refine ⟨s', hs'sub.trans (erase_subset _ _), ?_, fun x hx => ?_⟩
    · have := card_le_erase_add_one (s := s) (a := u); omega
    · have hxu := hs'sub hx
      exact ⟨fun h => (mem_erase.mp hxu).1 (Fin.ext (h.trans hua.symm)),
        hne_b x hxu, (hs'av x hx).1, (hs'av x hx).2, hne_e x hxu⟩
  · push Not at ha
    obtain ⟨s1, hs1sub, hs1card, hs1av⟩ := pair_erase s b c hind hbc
    obtain ⟨s2, hs2sub, hs2card, hs2av⟩ := pair_erase s1 d e (indep_mono hs1sub hind) hde
    refine ⟨s2, hs2sub.trans hs1sub, by omega, fun x hx => ?_⟩
    have hx1 := hs2sub hx
    exact ⟨ha x (hs1sub hx1), (hs1av x hx1).1, (hs1av x hx1).2, (hs2av x hx).1, (hs2av x hx).2⟩

private lemma P_branch (m v k : ℕ) (h1 : P (clrv m v) k) (h2 : P (clrBit m v) (k + 1)) :
    P m (k + 1) := by
  intro s hs hind
  by_cases hvs : ∃ a ∈ s, a.val = v
  · obtain ⟨a, ha, hav⟩ := hvs
    have hsub : ∀ x ∈ s.erase a, (clrv m v).testBit x.val = true := by
      intro x hx; obtain ⟨hxa, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun h => hxa (Fin.ext (h.trans hav.symm))) (hav ▸ hind a ha x hxs hxa.symm)
    have := h1 _ hsub (indep_mono (erase_subset _ _) hind)
    have := card_erase_add_one ha; omega
  · push Not at hvs
    exact h2 s (fun x hx => tb_clrBit (hs x hx) (hvs x hx)) hind

private def neighborsWithinB (m v a b : ℕ) : Bool :=
  let row := m &&& R v
  row == (row &&& (2 ^ a ||| 2 ^ b))

private lemma neighbor_mem {m v a b x : ℕ} (h : neighborsWithinB m v a b = true)
    (hm : m.testBit x = true) (hx : (R v).testBit x = true) : x = a ∨ x = b := by
  simp only [neighborsWithinB, beq_iff_eq] at h
  have hb := congrArg (fun y : ℕ => y.testBit x) h
  by_contra! hn
  simp [Nat.testBit_and, Nat.testBit_or, hm, hx,
    Nat.testBit_two_pow_of_ne hn.1.symm, Nat.testBit_two_pow_of_ne hn.2.symm] at hb

private lemma P_simp (m v a k : ℕ) (hn : neighborsWithinB m v a a = true)
    (hi : P (clrv m v) k) : P m (k + 1) := by
  intro s hs hind
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv m v).testBit x.val = true := by
      intro x hx; obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans huv.symm))) (huv ▸ hind u hu x hxs hxu.symm)
    have := hi _ hmem (indep_mono (erase_subset _ _) hind)
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      all_goals exact hav x hx h
    have := hi _ hmem (indep_mono hsub hind); omega

private def domB (m u v : ℕ) : Bool :=
  (decide (u < 98)) && m.testBit u && (R u).testBit v &&
    (let nu := m &&& R u
     nu == (nu &&& (R v ||| 2 ^ v)))

private lemma P_dom (m u v k : ℕ) (hd : domB m u v = true) (hch : P (clrBit m v) k) : P m k := by
  simp only [domB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  obtain ⟨⟨⟨hu98, hmu⟩, huv⟩, hsub_nu⟩ := hd
  intro s hs hind
  by_cases hv : ∃ w ∈ s, w.val = v
  · obtain ⟨w, hw, hwv⟩ := hv
    let u' : Fin 98 := ⟨u, hu98⟩
    have huw : u' ≠ w := by
      intro h; have h1 := t_irrefl u'
      have huv' : t u' u' = true := by
        show (R u'.val).testBit u'.val = true
        simpa [u', ← hwv, ← congrArg Fin.val h] using huv
      simp [h1] at huv'
    have hu_not_s : u' ∉ s := by
      intro hus; have hf := hind u' hus w hw huw
      change (R u).testBit w.val = false at hf; rw [hwv] at hf; simp [huv] at hf
    let s' := insert u' (s.erase w)
    have hs'_card : s'.card = s.card := by
      rw [card_insert_of_notMem (fun h => hu_not_s (mem_of_mem_erase h)), card_erase_add_one hw]
    have hs'_mem : ∀ x ∈ s', (clrBit m v).testBit x.val = true := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact tb_clrBit hmu (fun h => huw (Fin.ext (h.trans hwv.symm)))
      · obtain ⟨hxw, hxs⟩ := mem_erase.mp hx
        exact tb_clrBit (hs x hxs) (fun h => hxw (Fin.ext (h.trans hwv.symm)))
    have hs'_ind : Indep s' := by
      have hnu_imp : ∀ x ∈ s.erase w, (R u).testBit x.val = false := by
        intro x hx; obtain ⟨hxw, hxs⟩ := mem_erase.mp hx
        have hxv : x.val ≠ v := fun h => hxw (Fin.ext (h.trans hwv.symm))
        by_contra! htrue
        have htr : (R u).testBit x.val = true := by simpa using htrue
        have hb := congrArg (fun y : ℕ => y.testBit x.val) hsub_nu
        have hwf := hind w hw x hxs hxw.symm; rw [hwv] at hwf
        simp [Nat.testBit_and, Nat.testBit_or, hs x hxs, htr, hwf,
          Nat.testBit_two_pow_of_ne hxv.symm] at hb
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact absurd rfl hne
      · exact hnu_imp y hy
      · have := t_symm x u'; change (R x.val).testBit u'.val = (R u'.val).testBit x.val at this
        rw [this]; exact hnu_imp x hx
      · exact hind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hne
    rw [← hs'_card]; exact hch s' hs'_mem hs'_ind
  · push Not at hv
    exact hch s (fun x hx => tb_clrBit (hs x hx) (hv x hx)) hind

private lemma P_fold_single (m v a b k : ℕ) (hn : neighborsWithinB m v a b = true)
    (hi : P (clrv m v) (k + 1)) (s : Finset (Fin 98))
    (hs : ∀ x ∈ s, m.testBit x.val = true) (hind : Indep s)
    (hkeep : ∀ x ∈ s, x.val ≠ b) : s.card < k + 2 := by
  by_cases hv : ∃ u ∈ s, u.val = v
  · obtain ⟨u, hu, huv⟩ := hv
    have hmem : ∀ x ∈ s.erase u, (clrv m v).testBit x.val = true := by
      intro x hx; obtain ⟨hxu, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans huv.symm))) (huv ▸ hind u hu x hxs hxu.symm)
    have := hi _ hmem (indep_mono (erase_subset _ _) hind)
    have := card_erase_add_one hu; omega
  · push Not at hv
    obtain ⟨s', hsub, hcard, hav⟩ := erase_val s a
    have hmem : ∀ x ∈ s', (clrv m v).testBit x.val = true := by
      intro x hx
      refine mem_clrv (hs x (hsub hx)) (hv x (hsub hx)) ?_
      by_contra! he
      rcases neighbor_mem hn (hs x (hsub hx)) (by simpa using he) with h | h
      · exact hav x hx h
      · exact hkeep x (hsub hx) h
    have := hi _ hmem (indep_mono hsub hind); omega

private lemma P_fold (m v a b k : ℕ) (hn : neighborsWithinB m v a b = true)
    (hi : P (clrv m v) (k + 1)) (hb : P (clrv (clrv m a) b) k) : P m (k + 2) := by
  intro s hs hind
  by_cases ha : ∃ u ∈ s, u.val = a
  · by_cases hb' : ∃ w ∈ s, w.val = b
    · obtain ⟨u, hu, hua⟩ := ha
      obtain ⟨w, hw, hwb⟩ := hb'
      let rem := (s.erase u).erase w
      have hmem : ∀ x ∈ rem, (clrv (clrv m a) b).testBit x.val = true := by
        intro x hx; obtain ⟨hxw, hx'⟩ := mem_erase.mp hx; obtain ⟨hxu, hxs⟩ := mem_erase.mp hx'
        exact mem_clrv (mem_clrv (hs x hxs) (fun he => hxu (Fin.ext (he.trans hua.symm)))
            (hua ▸ hind u hu x hxs hxu.symm))
          (fun he => hxw (Fin.ext (he.trans hwb.symm))) (hwb ▸ hind w hw x hxs hxw.symm)
      have hsmall := hb _ hmem (indep_mono ((erase_subset _ _).trans (erase_subset _ _)) hind)
      have hcu := card_le_erase_add_one (s := s) (a := u)
      have hcw : (s.erase u).card ≤ rem.card + 1 := card_le_erase_add_one (s := s.erase u) (a := w)
      omega
    · exact P_fold_single m v a b k hn hi s hs hind (by simpa using hb')
  · have hsym : neighborsWithinB m v b a = true := by simpa [neighborsWithinB, Nat.or_comm] using hn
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

private lemma smallMask_sound (k m : ℕ) (h : smallMask k m = true) : P m k := by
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
      have := ih _ ht s' hm (indep_mono hsub hind); omega

private def checkEdges : List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], m, k => smallMask k m
  | (a, b) :: rest, m, k =>
    match k with
    | 0 => false
    | k' + 1 => (R a).testBit b && checkEdges rest (rem2 m a b) k'

private lemma checkEdges_sound (es : List (ℕ × ℕ)) :
    ∀ m k, checkEdges es m k = true → P m k := by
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
        simp [rem2, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hs x (hsub hx), ha.symm, hb.symm]
      have := ih _ _ hrest s' hm (indep_mono hsub hind); omega

private def checkC5s : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → ℕ → ℕ → Bool
  | [], es, m, k => checkEdges es m k
  | (a, b, c, d, e) :: rest, es, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      (R a).testBit b && (R b).testBit c && (R c).testBit d &&
      (R d).testBit e && (R e).testBit a &&
      checkC5s rest es (rem5 m a b c d e) k'

private lemma checkC5s_sound (cs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (es : List (ℕ × ℕ)) :
    ∀ m k, checkC5s cs es m k = true → P m k := by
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
      have := ih _ _ hrest s' hm (indep_mono hsub hind); omega

private inductive Cert
  | E : Cert
  | M : List (ℕ × ℕ) → Cert
  | C : List (ℕ × ℕ × ℕ × ℕ × ℕ) → List (ℕ × ℕ) → Cert
  | S : ℕ → ℕ → Cert → Cert
  | D : ℕ → ℕ → Cert → Cert
  | F : ℕ → ℕ → ℕ → Cert → Cert → Cert
  | B : ℕ → Cert → Cert → Cert

private def verify : Cert → ℕ → ℕ → Bool
  | .E, m, k => smallMask k m
  | .M es, m, k => checkEdges es m k
  | .C cs es, m, k => checkC5s cs es m k
  | .S v a c, m, k =>
    match k with
    | 0 => false
    | k' + 1 => neighborsWithinB m v a a && verify c (clrv m v) k'
  | .D u v c, m, k => domB m u v && verify c (clrBit m v) k
  | .F v a b ci cab, m, k =>
    match k with
    | 0 | 1 => false
    | k' + 2 =>
      neighborsWithinB m v a b &&
      verify ci (clrv m v) (k' + 1) &&
      verify cab (clrv (clrv m a) b) k'
  | .B v ci co, m, k =>
    match k with
    | 0 => false
    | k' + 1 => verify ci (clrv m v) k' && verify co (clrBit m v) (k' + 1)

private lemma verify_sound (c : Cert) : ∀ m k, verify c m k = true → P m k := by
  induction c with
  | E => intro m k h; exact smallMask_sound k m h
  | M es => intro m k h; exact checkEdges_sound es m k h
  | C cs es => intro m k h; exact checkC5s_sound cs es m k h
  | S v a c ih =>
    intro m k h
    cases k with
    | zero => simp [verify] at h
    | succ k' => simp only [verify, Bool.and_eq_true] at h; exact P_simp m v a k' h.1 (ih _ _ h.2)
  | D u v c ih =>
    intro m k h; simp only [verify, Bool.and_eq_true] at h; exact P_dom m u v k h.1 (ih _ _ h.2)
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

/-- Involution symmetry reduction step for `invV v0`. -/
private lemma P_inv0_step (m v k : ℕ) (hv : v < 98)
    (hinvM : ∀ x : Fin 98, m.testBit (invV 57 x).val = m.testBit x.val)
    (hin : P (clrv m v) k)
    (hout : P (rem2 m v (invV 57 ⟨v, hv⟩).val) (k + 1)) : P m (k + 1) := by
  intro s hs hind
  let v' : Fin 98 := ⟨v, hv⟩
  let iv' : Fin 98 := invV 57 v'
  by_cases h1 : v' ∈ s
  · have hsub : ∀ x ∈ s.erase v', (clrv m v).testBit x.val = true := by
      intro x hx; obtain ⟨hxv, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs x hxs) (fun h => hxv (Fin.ext h)) (hind v' h1 x hxs hxv.symm)
    have := hin _ hsub (indep_mono (erase_subset _ _) hind)
    have := card_erase_add_one h1; omega
  · by_cases h2 : iv' ∈ s
    · let s' := s.image (invV 57)
      have hs'_card : s'.card = s.card := card_image_of_injective s (invV_inj 57 (by omega))
      have hv_in : v' ∈ s' := by rw [mem_image]; exact ⟨iv', h2, invV_invol 57 (by omega) v'⟩
      have hs'_mem : ∀ x ∈ s', m.testBit x.val = true := by
        intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; rw [hinvM y]; exact hs y hy
      have hs'_ind : Indep s' := by
        intro x hx y hy hne
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        have hadj := invV0_adj a b
        change (R (invV 57 a).val).testBit (invV 57 b).val = (R a.val).testBit b.val at hadj
        rw [hadj]; exact hind a ha b hb (fun h => hne (congrArg _ h))
      have hsub : ∀ x ∈ s'.erase v', (clrv m v).testBit x.val = true := by
        intro x hx; obtain ⟨hxv, hxs⟩ := mem_erase.mp hx
        exact mem_clrv (hs'_mem x hxs) (fun h => hxv (Fin.ext h)) (hs'_ind v' hv_in x hxs hxv.symm)
      have := hin _ hsub (indep_mono (erase_subset _ _) hs'_ind)
      have := card_erase_add_one hv_in; omega
    · have hsub : ∀ x ∈ s, (rem2 m v iv'.val).testBit x.val = true := by
        intro x hx
        have hxv : x.val ≠ v := fun h => h1 (by convert hx using 1; exact Fin.ext h.symm)
        have hxiv : x.val ≠ iv'.val := fun h => h2 (by convert hx using 1; exact Fin.ext h.symm)
        simp [rem2, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, hs x hx, hxv.symm, hxiv.symm]
      exact hout s hsub hind

/-- Order-24 stabilizer orbit-branching step: if `m` is `H`-invariant and `m_next` removes
all elements of the `H`-orbit of `v`, then `P (clrv m v) k` and `P m_next (k + 1)` imply `P m (k + 1)`. -/
private lemma P_orbit_step (m m_next v k : ℕ) (hv : v < 98)
    (hinvM : ∀ j : Fin 24, ∀ x : Fin 98, m.testBit (stab j x).val = m.testBit x.val)
    (horb : ∀ x : Fin 98, m.testBit x.val = true →
      m_next.testBit x.val = true ∨ ∃ j : Fin 24, stab j x = ⟨v, hv⟩)
    (hin : P (clrv m v) k) (hout : P m_next (k + 1)) : P m (k + 1) := by
  intro s hs hind
  by_cases hhit : ∃ x ∈ s, ∃ j : Fin 24, stab j x = ⟨v, hv⟩
  · obtain ⟨x0, hx0, j, hj⟩ := hhit
    let s' := s.image (stab j)
    have hs'_card : s'.card = s.card := card_image_of_injective s (stab_inj j)
    have hv_in : (⟨v, hv⟩ : Fin 98) ∈ s' := by rw [mem_image]; exact ⟨x0, hx0, hj⟩
    have hs'_mem : ∀ x ∈ s', m.testBit x.val = true := by
      intro x hx; obtain ⟨y, hy, rfl⟩ := mem_image.mp hx; rw [hinvM j y]; exact hs y hy
    have hs'_ind : Indep s' := by
      intro x hx y hy hne
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      have hadj := stab_adj j a b
      change (R (stab j a).val).testBit (stab j b).val = (R a.val).testBit b.val at hadj
      rw [hadj]; exact hind a ha b hb (fun h => hne (congrArg _ h))
    have hsub : ∀ x ∈ s'.erase ⟨v, hv⟩, (clrv m v).testBit x.val = true := by
      intro x hx; obtain ⟨hxv, hxs⟩ := mem_erase.mp hx
      exact mem_clrv (hs'_mem x hxs) (fun h => hxv (Fin.ext h)) (hs'_ind ⟨v, hv⟩ hv_in x hxs hxv.symm)
    have := hin _ hsub (indep_mono (erase_subset _ _) hs'_ind)
    have := card_erase_add_one hv_in; omega
  · push Not at hhit
    have hsub : ∀ x ∈ s, m_next.testBit x.val = true := fun x hx =>
      (horb x (hs x hx)).resolve_right (fun ⟨j, hj⟩ => hhit x hx j hj)
    exact hout s hsub hind


/- Orbit 0 (size 24, rep=57, 13 involution spine steps). -/

private def cert_o0_0 : Cert :=
  .B 59 (.F 12 18 91 (.F 33 39 81 (.F 52 15 95 (.F 80 32 74 (.F 25 21 44 (.F 88 69 85 (.B 16 (.S 34 72 (.D
  96 90 (.S 96 0 (.M [(17,23),(37,41),(42,79),(67,97)])))) (.F 76 72 90 (.C
  [(34,20,17,67,64),(41,37,23,42,79)] [(46,96),(93,97)]) (.S 17 67 (.S 37 97 (.D 46 42 (.E)))))) (.C
  [(17,23,42,46,67),(34,64,16,76,72)] [(90,96),(93,97)])) (.F 88 69 85 (.F 79 41 42 (.C [(96,46,16,20,90)]
  [(17,23),(37,97),(64,67)]) (.S 96 0 (.M [(16,20),(17,67)]))) (.M
  [(16,46),(17,23),(42,97),(64,67),(90,96)]))) (.S 44 72 (.D 96 90 (.S 41 79 (.S 96 0 (.C
  [(76,16,20,34,21)] [(17,23),(42,97),(64,67)])))))) (.C [(93,16,20,17,23)]
  [(32,80),(69,88),(37,74),(42,79),(44,72),(67,97),(90,96)])) (.D 52 15 (.S 17 23 (.D 72 34 (.D 69 41 (.S
  52 0 (.S 69 0 (.S 72 0 (.D 80 74 (.S 80 0 (.C [(97,37,85,79,42)] [(16,46),(64,90),(93,96)]))))))))))) (.S
  52 0 (.D 80 74 (.S 80 0 (.C [(97,20,17,23,93)]
  [(16,46),(25,44),(39,76),(33,81),(34,64),(41,69),(90,96)]))))) (.B 95 (.D 21 15 (.S 21 0 (.S 33 39 (.F 56
  44 69 (.B 93 (.S 10 80 (.S 42 0 (.F 38 41 88 (.C [(37,31,12,62,85),(72,22,67,17,78)] [(20,73),(64,90)])
  (.M [(12,31),(17,20),(22,72),(67,73),(64,78)])))) (.F 96 10 90 (.B 6 (.C
  [(16,22,72,78,64),(32,38,88,74,80)] [(17,23),(31,37),(62,97),(73,79)]) (.B 17 (.S 12 73 (.D 64 16 (.S 22
  72 (.S 64 0 (.C [(97,37,41,79,42)] [(32,38),(74,80),(85,88)]))))) (.F 78 64 72 (.F 16 20 22 (.F 67 73 97
  (.C [(12,31,37,41,62),(38,32,80,74,88)] [(23,42),(79,85)]) (.S 31 80 (.D 41 38 (.S 32 85 (.E))))) (.C
  [(12,31,37,41,62),(38,32,80,74,88)] [(23,42),(79,85)])) (.C [(20,73,12,62,97),(31,37,85,32,80)]
  [(38,41),(42,79),(74,88)])))) (.F 32 38 85 (.D 88 74 (.S 88 0 (.F 72 23 78 (.C [(62,12,6,42,97)]
  [(17,67),(31,37),(73,79)]) (.D 79 31 (.S 79 0 (.M [(6,12),(62,97)])))))) (.S 74 0 (.M
  [(12,31),(17,23),(42,97),(67,73),(72,78)]))))) (.F 74 37 80 (.C
  [(73,12,6,42,23),(10,16,22,90,96),(31,17,62,85,79)] [(64,78),(67,97)]) (.D 96 90 (.S 96 0 (.M
  [(6,12),(16,22),(17,62),(42,79),(64,78),(67,73)])))))))) (.F 52 15 31 (.B 20 (.S 33 47 (.F 10 80 96 (.F
  64 67 78 (.F 22 25 72 (.F 76 21 62 (.B 85 (.D 41 38 (.S 41 0 (.M
  [(12,65),(18,56),(23,42),(44,93),(46,74)]))) (.B 18 (.D 65 44 (.D 89 41 (.S 38 91 (.S 65 0 (.S 89 0 (.M
  [(23,42),(46,74)])))))) (.F 56 44 91 (.F 12 65 89 (.C [(93,23,37,41,79)] [(32,38),(42,46),(74,88)]) (.M
  [(23,42),(32,93),(38,88),(46,74)])) (.S 23 37 (.S 32 46 (.S 41 79 (.E))))))) (.F 56 18 44 (.C
  [(93,23,37,65,79)] [(32,38),(42,46),(74,88)]) (.E))) (.D 56 18 (.S 56 0 (.C [(89,12,65,37,41)]
  [(32,93),(38,88),(42,46),(79,85)])))) (.C
  [(56,44,65,12,91),(21,76,62,41,89),(38,32,93,74,88),(23,37,85,79,42)] [])) (.F 64 67 78 (.F 22 25 72 (.F
  23 37 42 (.F 76 21 62 (.C [(41,38,44,65,79),(56,18,88,85,91)] [(12,89)]) (.M [(18,56),(38,44),(65,79)]))
  (.D 88 38 (.D 56 44 (.S 56 0 (.S 88 0 (.M [(12,62),(21,76)])))))) (.D 56 18 (.S 42 79 (.S 56 0 (.M
  [(12,65),(37,41),(38,88),(85,89)]))))) (.F 23 37 42 (.C [(56,44,65,12,91),(21,76,62,41,89)]
  [(38,88),(79,85)]) (.D 88 38 (.D 56 44 (.S 56 0 (.S 88 0 (.M [(12,62),(21,76)]))))))))) (.B 67 (.S 33 47
  (.F 78 25 72 (.F 34 21 62 (.F 76 16 90 (.F 10 80 96 (.B 85 (.S 12 65 (.D 42 23 (.S 42 0 (.S 74 93 (.M
  [(38,41),(44,56)]))))) (.B 41 (.S 32 93 (.S 23 42 (.S 74 88 (.M [(12,65),(44,56)])))) (.F 89 12 44 (.C
  [(91,38,32,69,56)] [(23,93),(37,65),(42,79),(74,88)]) (.S 32 69 (.D 79 42 (.S 23 37 (.E))))))) (.F 23 37
  42 (.B 38 (.S 56 69 (.M [(12,65),(79,85)])) (.C [(91,12,65,44,56)] [(41,89),(69,88),(79,85)])) (.S 12 89
  (.M [(38,44),(56,69)])))) (.C [(12,89,44,38,91),(23,37,85,79,42)] [(32,80),(74,88),(56,69)])) (.S 90 96
  (.C [(10,16,93,32,80),(23,37,65,79,42)] [(38,44),(56,69),(74,88)]))) (.S 42 79 (.S 56 69 (.C
  [(89,12,65,37,41)] [(10,80),(16,93),(32,38),(85,88),(90,96)]))))) (.B 85 (.F 18 12 56 (.F 33 39 81 (.F 38
  41 44 (.D 69 65 (.S 69 0 (.F 17 23 78 (.F 42 46 97 (.F 73 25 76 (.S 21 34 (.D 72 22 (.S 72 0 (.F 64 16 90
  (.C [(96,10,80,74,93)] []) (.S 74 80 (.E)))))) (.D 80 10 (.S 34 64 (.E)))) (.S 10 80 (.F 64 34 90 (.M
  [(21,25),(22,72),(73,76)]) (.E)))) (.D 34 21 (.S 34 0 (.S 97 0 (.F 22 16 90 (.S 76 0 (.C
  [(96,10,80,74,46)] [])) (.E)))))))) (.D 22 16 (.S 22 0 (.D 97 42 (.S 97 0 (.C [(96,10,80,74,46)]
  [(17,23),(21,34),(64,78),(73,76)])))))) (.D 73 23 (.S 17 65 (.S 38 41 (.S 69 0 (.S 73 0 (.F 34 64 72 (.F
  22 16 90 (.F 10 80 96 (.C [(97,42,46,74,93)] []) (.S 42 97 (.E))) (.S 42 97 (.S 74 80 (.E)))) (.F 10 80
  96 (.C [(97,42,46,74,93)] []) (.S 42 97 (.E)))))))))) (.S 38 41 (.F 17 23 78 (.F 33 39 81 (.F 42 46 97
  (.F 80 10 74 (.C [(93,16,22,90,96)] [(21,25),(34,64),(72,76)]) (.M [(21,34),(22,72),(64,90)])) (.S 10 80
  (.M [(21,25),(22,72),(34,64),(76,90)]))) (.F 34 64 72 (.C [(97,42,46,16,93)] [(10,96),(22,90),(74,80)])
  (.M [(10,80),(42,97),(46,96),(74,93)]))) (.D 34 21 (.S 33 39 (.S 34 0 (.S 97 0 (.F 22 16 90 (.S 76 0 (.C
  [(96,10,80,74,46)] [])) (.E))))))))) (.B 44 (.S 33 39 (.F 22 16 90 (.F 10 80 96 (.F 64 34 78 (.F 17 23 62
  (.F 21 76 91 (.C [(73,12,6,41,79),(42,46,74,37,97)] [(18,32),(69,88)]) (.D 97 37 (.S 97 0 (.M
  [(18,32),(41,79),(69,88),(46,74)])))) (.S 6 0 (.D 79 18 (.S 21 91 (.S 79 0 (.M [(32,46),(69,88)]))))))
  (.F 76 6 73 (.F 12 18 91 (.C [(97,37,41,79,42),(32,46,74,88,69)] []) (.S 23 0 (.S 41 69 (.S 46 74
  (.E))))) (.D 97 37 (.S 91 0 (.S 97 0 (.M [(18,32),(46,74),(69,88)])))))) (.F 64 34 78 (.F 17 23 62 (.F 21
  76 91 (.C [(88,18,37,41,69)] [(6,12),(42,97),(73,79)]) (.D 97 37 (.S 97 0 (.M [(18,79),(41,69)])))) (.S 6
  0 (.D 79 18 (.S 21 91 (.E))))) (.F 69 41 88 (.C [(91,12,18,79,42)] [(6,76),(23,73),(37,97)]) (.D 97 42
  (.D 91 12 (.S 23 73 (.E))))))) (.D 78 17 (.S 78 0 (.C [(6,12,18,79,42),(32,69,88,74,80)]
  [(21,91),(34,62),(23,73),(37,97)]))))) (.B 41 (.F 33 39 81 (.F 56 18 91 (.D 88 74 (.S 88 0 (.F 12 65 73
  (.F 17 23 78 (.F 25 21 22 (.C [(80,10,16,46,32)] [(34,64),(42,97),(72,76),(93,96)]) (.S 64 0 (.M
  [(10,80),(32,46),(42,97),(93,96)]))) (.D 22 16 (.D 34 21 (.S 22 0 (.S 34 0 (.S 76 0 (.S 97 0 (.C
  [(96,10,80,32,46)] [])))))))) (.S 21 34 (.S 22 72 (.S 64 78 (.M [(10,80),(32,46),(42,97),(93,96)])))))))
  (.S 34 64 (.D 97 93 (.S 97 0 (.C [(78,17,23,73,25),(96,10,80,74,46)] [(16,22)]))))) (.C
  [(97,42,46,16,93)] [(10,96),(12,18),(17,65),(23,73),(22,72),(34,64),(56,91),(74,80)])) (.B 76 (.D 89 12
  (.S 22 25 (.S 34 64 (.S 89 0 (.F 10 80 96 (.F 33 47 81 (.D 78 17 (.S 78 0 (.B 18 (.S 38 91 (.S 65 69 (.M
  [(23,42),(46,74),(93,97)]))) (.F 56 69 91 (.C [(38,32,46,74,88),(65,37,23,42,79)] [(93,97)]) (.S 46 74
  (.S 79 93 (.S 23 37 (.E)))))))) (.C [(38,88,18,56,91),(46,42,23,37,74)] [(65,69),(79,93)])) (.S 33 81 (.D
  78 17 (.S 78 0 (.F 23 37 42 (.S 97 0 (.F 38 88 91 (.C [(79,18,56,69,65)] []) (.S 65 79 (.E)))) (.S 38 88
  (.E))))))))))) (.B 93 (.S 10 80 (.D 46 42 (.S 46 0 (.F 37 18 65 (.F 38 88 91 (.S 56 69 (.F 73 12 25 (.C
  [(22,72,34,64,90),(39,33,47,21,89)] [(17,62),(78,81)]) (.S 17 0 (.S 33 81 (.D 72 34 (.E)))))) (.D 73 25
  (.S 22 90 (.S 73 0 (.S 89 0 (.M [(17,47),(33,81),(34,62),(64,78)])))))) (.D 73 25 (.S 38 91 (.S 73 0 (.C
  [(90,22,72,34,64),(39,33,47,21,89)] [(62,81)])))))))) (.B 12 (.D 79 42 (.D 97 37 (.S 56 69 (.S 79 0 (.S
  97 0 (.F 17 23 78 (.F 33 39 81 (.C [(21,25,22,72,34),(38,32,46,74,88)] [(10,80),(16,64),(90,96)]) (.S 38
  0 (.C [(80,10,16,46,74)] [(22,72),(34,64),(90,96)]))) (.S 21 34 (.S 33 39 (.C [(96,10,16,22,90)]
  [(32,80),(38,88),(46,74)]))))))))) (.F 6 25 42 (.F 73 23 79 (.F 89 21 39 (.F 33 47 81 (.F 97 37 62 (.F 17
  65 78 (.F 34 64 72 (.F 22 16 90 (.F 10 80 96 (.C [(91,38,32,18,56)] [(46,74),(69,88)]) (.M
  [(18,56),(38,91),(69,88)])) (.C [(91,38,32,18,56)] [(69,88),(74,80)])) (.F 10 80 96 (.M
  [(18,32),(38,88),(46,74),(56,69)]) (.S 38 88 (.S 18 56 (.E))))) (.S 22 90 (.S 34 0 (.F 10 80 96 (.F 46 32
  74 (.C [(91,38,88,18,56)] []) (.S 56 91 (.E))) (.C [(91,38,88,18,56)] []))))) (.F 56 69 91 (.D 88 38 (.S
  88 0 (.C [(80,10,16,46,32)] [(22,72),(64,78),(90,96)]))) (.D 80 10 (.D 78 64 (.S 78 0 (.S 80 0 (.M
  [(16,22),(46,96)]))))))) (.C [(10,16,46,74,80),(22,72,34,64,90)] [(18,37),(38,88),(56,91),(65,69)])) (.D
  38 32 (.S 38 0 (.F 18 37 56 (.D 97 62 (.D 69 65 (.S 17 78 (.D 72 22 (.S 69 0 (.S 72 0 (.S 97 0 (.F 64 16
  90 (.C [(96,10,80,74,46)] []) (.S 74 80 (.E)))))))))) (.D 80 10 (.D 62 17 (.S 62 0 (.S 80 0 (.M
  [(16,22),(46,96),(64,90),(72,78)]))))))))) (.F 22 16 90 (.F 10 80 96 (.F 46 32 74 (.C
  [(38,88,69,56,91),(39,33,47,21,89)] [(34,64),(62,97),(78,81)]) (.S 56 91 (.D 78 64 (.S 78 0 (.M
  [(21,89),(34,62),(33,39),(47,97)]))))) (.D 97 62 (.S 97 0 (.C [(91,38,88,69,56)]
  [(21,34),(33,81),(39,89),(64,78)])))) (.S 78 81 (.F 33 39 47 (.D 89 21 (.S 34 62 (.S 89 0 (.S 97 0 (.F 56
  69 91 (.C [(88,38,32,80,74)] []) (.S 74 80 (.E))))))) (.S 34 62 (.S 74 80 (.M [(32,38),(56,69)])))))))
  (.D 72 34 (.S 72 0 (.S 89 0 (.M
  [(10,80),(16,64),(17,47),(18,32),(33,81),(37,65),(38,88),(56,69),(90,96)]))))))))))))) (.S 62 97 (.D 78
  72 (.S 78 0 (.F 10 16 96 (.F 22 67 90 (.F 33 39 47 (.D 89 44 (.S 89 0 (.F 56 69 91 (.C [(88,38,32,46,74)]
  [(6,93),(20,73),(23,42)]) (.S 6 93 (.S 23 73 (.E)))))) (.D 73 23 (.S 73 0 (.M
  [(6,42),(32,93),(38,91),(46,74),(56,69)])))) (.S 33 47 (.D 89 44 (.S 89 0 (.M
  [(23,42),(32,93),(38,91),(56,69),(74,88)]))))) (.S 33 39 (.D 89 44 (.S 74 88 (.S 89 0 (.M
  [(6,67),(42,91),(23,73),(32,38),(56,69)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_0 : verify cert_o0_0 0x3af23d72b4910d6e782f79440 15 = true := by decide +kernel

private def cert_o0_1 : Cert :=
  .F 1 15 69 (.B 82 (.F 2 16 72 (.F 80 10 66 (.F 81 20 67 (.F 18 24 48 (.F 38 41 91 (.F 28 42 65 (.F 64 58
  90 (.F 46 40 84 (.M [(17,23),(47,85),(54,89),(93,97)]) (.D 54 17 (.E))) (.M
  [(17,23),(47,85),(54,89),(84,97)])) (.S 47 85 (.S 54 89 (.M [(40,90),(58,64)])))) (.D 65 17 (.S 23 93 (.S
  40 46 (.S 54 97 (.E)))))) (.F 47 17 41 (.S 54 89 (.F 28 42 65 (.M [(23,84),(40,46),(58,93),(64,90)]) (.M
  [(40,90),(58,64)]))) (.S 42 46 (.E)))) (.S 48 91 (.S 54 89 (.S 40 93 (.M
  [(23,42),(24,38),(28,41),(47,85),(65,84)]))))) (.C [(47,41,28,42,97)]
  [(20,81),(23,93),(46,67),(48,91),(54,89),(64,90),(65,84)])) (.S 38 41 (.S 28 42 (.D 90 40 (.D 81 67 (.S
  18 48 (.S 80 0 (.S 81 0 (.S 84 97 (.S 90 0 (.M [(17,47),(54,89)]))))))))))) (.B 18 (.D 80 10 (.S 80 0 (.F
  38 41 91 (.F 81 20 33 (.F 85 47 89 (.F 54 17 97 (.B 46 (.D 52 2 (.D 93 23 (.S 28 65 (.S 52 0 (.S 93 0 (.M
  [(34,64),(72,76)])))))) (.C [(84,23,42,28,65),(34,40,52,2,72),(58,64,90,96,93)] [(16,76)])) (.S 28 96 (.C
  [(52,2,16,46,40)] [(34,64),(58,72),(76,90)]))) (.F 28 42 65 (.C [(84,23,72,58,46)]
  [(2,52),(16,93),(34,64),(76,90)]) (.D 93 58 (.D 52 2 (.S 52 0 (.S 93 0 (.M [(34,64),(72,76)]))))))) (.S
  64 0 (.D 76 72 (.S 76 0 (.S 85 89 (.C [(84,23,42,28,65)] [(2,52),(40,46),(93,96)])))))) (.D 76 16 (.D 65
  17 (.S 23 93 (.S 65 0 (.S 76 0 (.C [(96,2,52,40,46)] [(20,34),(33,81),(54,97),(58,64)]))))))))) (.F 56 28
  91 (.B 58 (.F 24 38 85 (.F 34 40 48 (.F 76 16 90 (.F 80 32 66 (.F 2 79 96 (.C
  [(42,23,17,47,97),(12,65,84,41,89)] [(33,54),(67,81)]) (.S 12 89 (.M [(17,23),(33,54),(67,81),(84,97)])))
  (.S 67 97 (.C [(89,12,47,33,54)] [(23,42),(41,79),(65,84)]))) (.D 80 32 (.D 79 42 (.S 79 0 (.S 80 0 (.C
  [(89,12,47,17,54)] [(23,84),(33,81),(67,97)])))))) (.C
  [(12,47,41,79,65),(2,16,66,80,32),(33,54,17,67,81)] [(23,42)])) (.S 12 65 (.S 80 0 (.F 2 16 96 (.F 33 54
  81 (.C [(90,40,34,48,76)] [(17,67),(23,84),(42,97)]) (.D 42 23 (.S 42 0 (.S 84 0 (.C [(90,40,34,48,76)]
  []))))) (.S 34 40 (.F 33 54 81 (.M [(17,67),(23,84),(42,97)]) (.D 42 23 (.E)))))))) (.B 16 (.D 80 32 (.S
  80 0 (.F 12 47 89 (.F 33 54 81 (.F 17 23 67 (.F 42 79 97 (.F 72 24 34 (.C
  [(85,37,41,38,88),(40,52,48,96,90)] []) (.S 37 41 (.S 84 88 (.E)))) (.D 96 90 (.S 96 0 (.M
  [(24,52),(38,88),(34,40)])))) (.M [(24,38),(34,40),(41,79),(48,52),(85,88),(90,96)])) (.F 42 23 79 (.F 72
  24 34 (.C [(85,37,41,38,88),(40,52,48,96,90)] []) (.S 37 41 (.S 84 88 (.E)))) (.M
  [(24,38),(34,40),(48,52),(90,96)]))) (.D 37 23 (.S 37 0 (.S 42 79 (.S 67 81 (.S 84 88 (.D 38 24 (.D 72 34
  (.S 38 0 (.S 48 52 (.E))))))))))))) (.B 40 (.S 64 67 (.F 12 47 65 (.F 33 54 81 (.F 20 17 97 (.F 42 23 79
  (.D 84 41 (.S 84 0 (.F 48 76 96 (.M [(2,72),(32,85),(24,38),(66,80)]) (.D 80 32 (.D 38 24 (.E)))))) (.S
  24 38 (.S 32 80 (.D 76 48 (.E))))) (.D 96 2 (.D 80 32 (.D 76 72 (.S 76 0 (.S 80 0 (.S 96 0 (.M
  [(24,38),(41,79)])))))))) (.D 80 66 (.S 80 0 (.C [(96,2,72,76,48)] [(23,42),(24,38),(41,84),(79,85)]))))
  (.S 20 81 (.D 42 23 (.S 42 0 (.S 48 76 (.S 54 0 (.M [(2,32),(24,38),(66,72)])))))))) (.B 97 (.S 33 81 (.C
  [(12,65,79,41,89),(34,64,90,76,72),(46,32,38,66,96),(2,52,24,85,88)] [(10,80),(17,23)])) (.B 85 (.D 80 10
  (.S 12 65 (.S 38 41 (.S 80 0 (.F 33 54 81 (.F 42 23 46 (.S 84 0 (.S 93 96 (.F 2 52 72 (.F 17 20 67 (.C
  [(76,48,34,64,90)] []) (.S 48 76 (.E))) (.C [(90,20,17,67,64)] [])))) (.S 2 52 (.M
  [(20,34),(48,76),(64,90)]))) (.F 42 23 46 (.S 84 0 (.S 93 96 (.F 2 52 72 (.C [(76,48,34,64,90)] []) (.S
  64 90 (.E))))) (.S 2 52 (.M [(34,48),(64,90)])))))))) (.B 96 (.D 52 24 (.D 80 32 (.S 52 0 (.D 76 72 (.S
  76 0 (.S 80 0 (.F 12 65 89 (.F 33 54 81 (.C [(67,17,20,34,64)] [(23,37),(38,41),(42,79),(84,88)]) (.S 34
  64 (.M [(23,37),(38,41),(42,79),(84,88)]))) (.S 23 42 (.S 33 81 (.S 20 34 (.S 38 88 (.E)))))))))))) (.F
  10 24 80 (.B 17 (.S 12 89 (.S 33 81 (.F 37 2 41 (.D 52 48 (.S 52 0 (.C [(90,64,34,72,76)]
  [(32,38),(42,46),(79,93),(84,88)]))) (.D 64 34 (.E))))) (.F 54 33 89 (.F 12 47 65 (.B 2 (.D 93 23 (.D 66
  38 (.S 42 46 (.D 84 41 (.S 66 0 (.S 84 0 (.S 93 0 (.M [(20,34),(48,76),(64,90),(67,81)])))))))) (.F 37 23
  41 (.F 42 46 79 (.D 93 32 (.S 84 88 (.S 38 66 (.D 52 48 (.S 52 0 (.S 93 0 (.F 67 64 81 (.C
  [(90,20,34,72,76)] []) (.S 72 76 (.E))))))))) (.D 81 20 (.D 88 38 (.S 81 0 (.S 88 0 (.M
  [(34,48),(52,66),(64,90),(72,76)])))))) (.D 76 48 (.S 52 66 (.S 76 0 (.S 88 0 (.M
  [(20,34),(32,46),(64,67)]))))))) (.F 42 23 46 (.D 93 32 (.S 93 0 (.F 38 66 88 (.F 2 52 72 (.M
  [(20,34),(48,76),(64,90),(67,81)]) (.M [(20,81),(64,67)])) (.M [(20,34),(48,76),(64,90),(67,81)])))) (.D
  81 20 (.S 81 0 (.M [(2,88),(34,64),(48,52),(38,66),(76,90)]))))) (.F 20 34 90 (.S 64 67 (.C
  [(93,23,37,2,32),(42,46,84,65,79),(48,52,66,72,76)] [(38,88)])) (.D 67 46 (.S 67 0 (.F 42 23 79 (.D 93 32
  (.S 93 0 (.M [(2,37),(38,88),(65,84),(52,66)]))) (.S 32 38 (.E)))))))) (.F 48 34 76 (.F 64 67 90 (.F 20
  17 81 (.C [(33,47,12,89,54),(46,42,79,41,84)] [(2,88),(37,65),(23,93)]) (.S 12 89 (.D 93 79 (.S 42 46 (.S
  93 0 (.M [(2,37),(41,84)])))))) (.M [(2,37),(12,65),(23,42),(33,47),(54,89),(79,93),(84,88)])) (.F 81 33
  67 (.C [(46,42,79,41,84),(47,12,89,54,17)] [(2,88),(37,65),(23,93)]) (.M
  [(2,37),(12,65),(23,42),(41,89),(79,93),(84,88)])))))))))) (.F 24 10 52 (.D 80 66 (.S 80 0 (.F 76 16 90
  (.F 2 37 79 (.F 89 40 54 (.C [(33,47,17,20,81),(23,84,46,58,93)] [(34,64),(67,97)]) (.S 23 84 (.S 47 0
  (.M [(20,58),(64,67)])))) (.D 84 46 (.D 89 54 (.S 84 0 (.S 89 0 (.M
  [(17,20),(33,47),(34,64),(67,81)])))))) (.S 34 0 (.D 58 37 (.D 89 54 (.S 58 0 (.S 79 0 (.S 89 0 (.F 23 17
  84 (.C [(97,47,33,81,67)] []) (.S 33 81 (.E)))))))))))) (.D 89 54 (.S 76 90 (.S 79 93 (.S 89 0 (.C
  [(81,20,17,47,33)] [(23,37),(34,64),(46,67),(84,97)]))))))))) (.D 80 10 (.S 38 91 (.S 80 0 (.F 28 42 96
  (.F 81 33 67 (.F 90 40 76 (.F 34 72 82 (.F 12 47 89 (.F 17 23 54 (.F 79 2 93 (.S 16 46 (.D 58 37 (.S 58 0
  (.S 84 97 (.E))))) (.E)) (.D 79 2 (.S 16 46 (.E)))) (.C [(84,23,37,58,46)] [(2,16),(79,93)])) (.D 89 54
  (.S 17 47 (.S 89 0 (.M [(16,46),(84,97)]))))) (.S 2 79 (.S 12 47 (.S 58 0 (.M [(17,23),(54,97)]))))) (.S
  12 89 (.D 84 23 (.S 84 0 (.C [(90,40,34,72,76)] [(2,16),(37,58),(79,93)]))))) (.S 12 89 (.S 16 76 (.S 84
  0 (.C [(67,17,54,33,81)] [(34,40),(37,58)]))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_1 : verify cert_o0_1 0x32f37912f0551c76711979406 15 = true := by decide +kernel

private def cert_o0_2 : Cert :=
  .F 75 72 81 (.B 48 (.S 56 82 (.F 1 31 95 (.F 12 65 73 (.F 33 39 54 (.F 42 23 46 (.F 40 10 93 (.F 67 17
  64 (.C [(74,24,21,66,80)] [(2,16),(20,58),(32,85)]) (.M [(2,21),(24,74),(32,80)])) (.S 2 21 (.D 20 17 (.S
  20 0 (.S 64 67 (.E)))))) (.S 2 21 (.S 20 0 (.S 64 0 (.M [(10,24),(66,80)]))))) (.F 23 42 93 (.C
  [(40,10,24,74,46),(58,21,2,16,64)] [(32,80),(66,85)]) (.S 2 21 (.S 64 0 (.M [(10,24),(66,80)]))))) (.S 33
  39 (.S 42 46 (.D 64 58 (.S 64 0 (.M [(2,21),(10,40),(32,80),(66,85),(74,93)])))))) (.D 42 23 (.S 42 0 (.F
  33 39 54 (.C [(40,10,24,74,93),(32,2,16,66,85)] [(20,73),(64,67),(21,58)]) (.C
  [(74,24,10,16,93),(2,21,66,85,32)] [(58,64)])))))) (.B 16 (.D 96 82 (.S 96 0 (.F 33 39 54 (.F 44 1 56 (.F
  58 21 52 (.F 40 34 78 (.F 74 24 80 (.F 31 12 17 (.M [(18,67),(32,85),(23,73),(42,97),(91,95)]) (.S 32 85
  (.E))) (.S 12 91 (.S 95 0 (.M [(17,23),(42,97)])))) (.C [(74,24,18,32,80)]
  [(12,73),(23,42),(67,97),(85,91)])) (.D 78 17 (.D 85 32 (.S 74 80 (.S 78 0 (.S 85 0 (.M
  [(12,18),(23,42),(67,73)]))))))) (.S 12 73 (.C [(67,17,23,42,97)]
  [(21,24),(32,85),(34,40),(52,58),(74,80)]))) (.S 23 42 (.F 44 1 56 (.D 78 40 (.S 78 0 (.F 58 21 52 (.C
  [(95,18,12,31,34)] [(24,74),(32,80),(85,91)]) (.S 12 18 (.D 85 32 (.E)))))) (.S 12 0 (.M
  [(21,24),(32,85),(34,40),(52,58),(74,80)]))))))) (.F 22 67 82 (.F 33 39 54 (.B 95 (.D 56 44 (.S 56 0 (.F
  12 31 73 (.C [(42,23,17,20,97),(64,58,10,40,78),(2,21,24,85,32),(66,80,74,93,96)] []) (.S 42 97 (.S 74 93
  (.C [(78,40,10,58,64)] [(2,21),(32,85),(66,96)])))))) (.B 93 (.D 46 42 (.S 46 0 (.F 1 31 78 (.D 64 34 (.S
  64 0 (.F 2 21 52 (.D 76 73 (.D 20 17 (.D 65 12 (.S 20 0 (.S 65 0 (.S 76 0 (.F 10 24 80 (.C
  [(91,56,18,66,85)] []) (.S 56 91 (.E))))))))) (.S 10 80 (.D 56 18 (.S 56 0 (.S 85 0 (.C
  [(73,12,65,17,20)] [])))))))) (.S 2 21 (.S 10 24 (.S 20 73 (.S 65 0 (.M [(18,56),(66,85)])))))))) (.F 97
  20 42 (.F 23 17 73 (.F 65 12 44 (.F 1 31 78 (.D 76 21 (.S 76 0 (.F 34 40 64 (.F 56 18 91 (.B 10 (.D 74 46
  (.S 74 0 (.C [(85,32,2,52,66)] []))) (.F 58 46 52 (.F 2 32 96 (.C [(85,24,74,80,66)] []) (.S 24 74 (.E)))
  (.E))) (.F 2 52 96 (.C [(80,10,58,46,74)] []) (.S 74 80 (.E)))) (.F 2 32 96 (.F 56 18 91 (.C
  [(85,24,74,80,66)] []) (.S 74 80 (.E))) (.S 24 74 (.S 56 91 (.E))))))) (.C
  [(56,18,24,21,91),(2,32,85,66,96)] [(10,58),(46,74)])) (.D 76 21 (.S 76 0 (.F 34 40 64 (.S 78 0 (.B 10
  (.D 74 46 (.S 74 0 (.C [(85,32,2,52,66)] []))) (.F 58 46 52 (.F 2 32 96 (.C [(85,24,74,80,66)] []) (.S 24
  74 (.E))) (.E)))) (.M [(2,96),(32,85),(24,74),(66,80)]))))) (.S 1 44 (.F 18 32 56 (.S 85 91 (.F 64 34 58
  (.D 21 2 (.S 21 0 (.D 52 40 (.S 52 0 (.C [(96,10,80,74,46)] []))))) (.S 2 96 (.E)))) (.D 96 10 (.S 74 0
  (.S 96 0 (.M [(21,34),(40,52),(58,64)]))))))) (.S 64 78 (.F 1 31 44 (.D 65 12 (.D 56 18 (.D 76 21 (.S 56
  0 (.S 65 0 (.S 76 0 (.F 40 10 52 (.F 2 32 96 (.C [(85,24,74,80,66)] []) (.S 24 74 (.E))) (.S 32 85
  (.E))))))))) (.D 40 10 (.D 74 24 (.S 40 0 (.S 74 0 (.M [(2,21),(18,32),(66,85)])))))))))) (.F 23 42 93
  (.B 52 (.F 1 44 78 (.D 65 12 (.D 64 34 (.S 21 91 (.D 56 18 (.D 85 32 (.S 56 0 (.S 64 0 (.S 65 0 (.S 85 0
  (.C [(96,10,80,74,46)] [])))))))))) (.D 34 21 (.S 34 0 (.M [(10,96),(12,18),(32,46),(85,91),(74,80)]))))
  (.B 95 (.S 12 31 (.S 44 56 (.C [(40,10,58,64,78),(74,24,21,66,80)] [(2,96),(32,85)]))) (.F 65 12 44 (.F 1
  31 78 (.F 56 18 91 (.F 64 34 58 (.F 40 10 46 (.F 74 24 80 (.M [(2,21),(32,85),(66,96)]) (.E)) (.S 2 21
  (.E))) (.M [(2,96),(32,85),(24,74),(66,80)])) (.S 2 96 (.M [(10,40),(34,64),(46,58),(74,80)]))) (.C
  [(56,18,24,21,91),(2,32,85,66,96)] [(10,58),(46,74)])) (.C
  [(78,40,10,58,64),(2,21,24,85,32),(46,74,80,66,96)] [])))) (.D 56 18 (.S 56 0 (.C
  [(2,21,34,31,52),(10,24,85,66,80)] [(1,95),(12,65),(64,78)]))))) (.S 2 21 (.S 20 58 (.S 54 0 (.M
  [(1,31),(10,24),(23,42),(40,93),(44,65),(66,85),(91,95),(74,80)]))))))) (.S 1 0 (.D 64 16 (.S 39 0 (.S 64
  0 (.S 85 0 (.C [(97,42,46,40,93),(17,54,73,12,65),(18,48,52,82,56)] [(10,96),(74,80)]))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_2 : verify cert_o0_2 0x3a8275f0f0551558781f71406 15 = true := by decide +kernel

private def cert_o0_3 : Cert :=
  .B 93 (.S 10 24 (.F 2 21 62 (.F 11 46 64 (.F 42 53 91 (.F 38 66 75 (.F 78 48 82 (.F 22 67 90 (.C
  [(56,18,15,65,69),(20,39,33,54,73)] [(47,85),(89,95)]) (.S 56 69 (.M [(15,85),(65,95),(33,47),(54,89)])))
  (.D 90 20 (.S 90 0 (.M [(15,65),(39,67),(47,85),(54,73),(89,95)])))) (.S 56 82 (.D 78 48 (.S 65 95 (.S 78
  0 (.M [(20,39),(22,90),(67,73),(33,54)])))))) (.S 78 82 (.S 22 90 (.C [(66,18,15,65,69)]
  [(20,39),(33,47),(54,73),(75,89)])))) (.S 53 0 (.S 65 69 (.F 20 39 73 (.C
  [(22,48,18,56,82),(33,47,75,89,54)] [(38,66),(85,91)]) (.C [(85,47,75,38,66)]
  [(18,48),(22,82),(56,91)]))))) (.S 38 75 (.F 11 46 64 (.S 42 53 (.F 54 33 73 (.C [(90,20,39,67,22)]
  [(18,48),(56,69),(65,95),(78,82)]) (.D 90 22 (.D 78 48 (.S 78 0 (.S 90 0 (.M [(18,56),(65,69)]))))))) (.S
  53 0 (.S 65 69 (.M [(18,56),(20,39),(22,48),(33,82),(54,73)]))))))) (.F 23 42 73 (.F 74 24 46 (.F 11 64
  97 (.B 85 (.D 54 33 (.S 54 0 (.F 21 2 58 (.F 38 44 75 (.F 39 20 67 (.F 53 16 96 (.S 10 40 (.D 90 22 (.S
  90 0 (.F 65 69 95 (.C [(78,48,18,56,82)] []) (.S 78 82 (.E)))))) (.D 95 18 (.S 40 78 (.E)))) (.S 56 82
  (.S 65 95 (.M [(10,40),(48,78)])))) (.D 95 18 (.S 95 0 (.F 39 20 67 (.C [(90,22,16,10,40)]
  [(53,96),(78,82)]) (.M [(10,40),(78,82)]))))) (.S 39 67 (.S 53 0 (.F 38 44 75 (.F 40 78 90 (.F 22 48 82
  (.C [(95,18,56,69,65)] []) (.S 65 95 (.E))) (.C [(95,18,56,69,65)] [])) (.S 18 95 (.C [(90,22,82,78,40)]
  [])))))))) (.F 62 2 58 (.B 48 (.S 56 82 (.F 10 16 40 (.D 90 20 (.S 90 0 (.F 6 54 67 (.D 53 32 (.S 53 0
  (.F 33 39 47 (.F 38 66 75 (.C [(89,21,15,65,95)] []) (.S 65 95 (.E))) (.S 15 65 (.S 38 66 (.E)))))) (.S
  32 38 (.D 66 21 (.S 66 0 (.C [(95,47,75,15,65)] []))))))) (.S 32 38 (.D 95 47 (.D 21 15 (.S 21 0 (.S 75 0
  (.S 95 0 (.C [(67,6,54,33,39)] []))))))))) (.F 78 40 82 (.F 10 16 96 (.F 22 67 90 (.D 53 32 (.S 53 0 (.F
  6 20 54 (.F 33 39 47 (.B 15 (.F 66 38 69 (.C [(91,56,44,89,95)] []) (.S 89 95 (.E))) (.B 38 (.S 21 89 (.C
  [(95,18,56,69,65)] [])) (.F 75 69 89 (.F 21 66 91 (.C [(95,18,56,44,65)] []) (.S 44 65 (.E))) (.E)))) (.F
  15 18 65 (.C [(91,38,66,69,56)] []) (.S 38 91 (.E)))) (.B 21 (.D 75 38 (.S 75 0 (.C [(95,18,56,44,65)]
  []))) (.F 66 18 38 (.F 15 65 75 (.C [(95,47,44,56,91)] []) (.S 56 91 (.E))) (.E)))))) (.F 32 38 69 (.D 66
  21 (.S 66 0 (.F 15 65 75 (.F 33 47 54 (.C [(91,56,44,89,95)] []) (.S 56 91 (.E))) (.S 33 54 (.S 56 91
  (.E)))))) (.S 15 21 (.M [(33,47),(54,89)])))) (.F 6 54 67 (.S 33 39 (.B 38 (.D 69 56 (.S 69 0 (.M
  [(15,18),(21,89)]))) (.C [(75,15,18,32,69)] [(21,89),(44,56),(91,95)]))) (.D 95 91 (.D 21 15 (.S 21 0 (.S
  95 0 (.M [(32,38),(44,56),(69,75)]))))))) (.D 54 6 (.S 54 0 (.F 39 20 67 (.D 53 16 (.S 53 0 (.B 15 (.D 69
  66 (.S 69 0 (.M [(38,44),(47,95)]))) (.C [(75,38,44,65,69)] [(18,66),(21,47),(91,95)])))) (.M
  [(15,65),(21,66),(38,44),(47,75),(91,95)])))))) (.S 53 67 (.F 39 33 89 (.S 54 0 (.F 40 78 90 (.F 22 48 82
  (.B 44 (.S 91 95 (.C [(75,15,18,66,69)] [])) (.F 47 75 95 (.F 15 18 65 (.C [(91,38,66,69,56)] []) (.S 38
  91 (.E))) (.E))) (.D 66 38 (.S 66 0 (.C [(95,47,75,15,65)] [])))) (.B 44 (.S 91 95 (.C [(75,15,18,66,69)]
  [])) (.F 47 75 95 (.F 15 18 65 (.C [(91,38,66,69,56)] []) (.S 38 91 (.E))) (.E))))) (.D 90 22 (.D 78 48
  (.S 78 0 (.S 90 0 (.M [(15,18),(38,66),(56,91),(65,69)]))))))))) (.S 22 82 (.S 33 39 (.F 6 2 85 (.F 10 40
  96 (.D 53 32 (.S 53 0 (.C [(18,56,44,38,66),(65,69,75,89,95)] [(21,91)]))) (.S 21 91 (.C
  [(75,38,44,56,69)] [(18,32),(65,95)]))) (.S 10 40 (.S 53 0 (.M [(18,56),(38,44),(65,95),(69,75)])))))))
  (.S 53 0 (.S 66 0 (.F 2 6 62 (.F 65 15 44 (.C [(56,82,22,48,91),(75,47,33,39,89)]
  [(20,90),(54,97),(64,78)]) (.S 78 82 (.S 22 90 (.S 91 0 (.M [(20,39),(33,54)]))))) (.F 39 33 89 (.C
  [(91,48,22,82,56),(44,47,75,15,65)] [(64,78)]) (.D 65 15 (.S 56 91 (.S 65 0 (.M
  [(22,48),(64,78)]))))))))) (.S 11 64 (.S 74 0 (.F 39 33 89 (.B 66 (.F 2 32 62 (.D 58 10 (.S 58 0 (.C
  [(90,22,48,78,40)] [(15,75),(65,95),(44,47),(56,82)]))) (.S 10 40 (.D 90 22 (.D 56 44 (.S 48 78 (.S 56 0
  (.S 90 0 (.C [(95,47,75,15,65)] [])))))))) (.B 96 (.D 22 16 (.S 22 0 (.S 40 78 (.C
  [(21,15,85,62,58),(75,38,44,56,69)] [(18,32),(65,95)])))) (.F 90 22 40 (.F 10 16 58 (.F 62 2 85 (.F 21 15
  47 (.F 75 38 69 (.C [(78,48,18,32,82)] [(44,56),(65,95)]) (.S 18 95 (.E))) (.D 38 32 (.S 38 0 (.M
  [(48,69),(56,82)])))) (.C [(75,38,44,48,69)] [(18,56),(65,95),(78,82)])) (.C
  [(78,48,18,32,82),(38,44,56,69,75)] [(15,85),(47,95)])) (.C
  [(58,21,15,85,62),(18,32,38,44,56),(47,75,69,65,95)] [])))) (.D 78 48 (.S 78 0 (.F 15 18 65 (.S 56 69 (.C
  [(62,2,16,10,58)] [(22,90),(32,38),(66,96)])) (.S 22 90 (.S 38 0 (.M [(2,62),(10,58)]))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_3 : verify cert_o0_3 0x3ae244e2f4561d5c301f58c44 15 = true := by decide +kernel

private def cert_o0_4 : Cert :=
  .F 80 32 74 (.F 90 40 96 (.B 47 (.S 11 81 (.F 34 48 62 (.F 38 24 91 (.F 39 67 89 (.F 6 42 54 (.C
  [(52,15,18,37,58),(1,69,56,28,78)] [(23,84),(73,79)]) (.D 84 78 (.S 84 0 (.M
  [(1,15),(18,37),(52,58),(56,69)])))) (.D 79 42 (.S 79 0 (.C [(69,1,78,28,56)]
  [(15,52),(23,84),(37,58)])))) (.D 15 1 (.S 15 0 (.S 28 78 (.D 84 23 (.S 37 58 (.S 79 0 (.S 84 0 (.C
  [(89,39,67,6,54)] []))))))))) (.S 1 15 (.D 37 23 (.D 38 24 (.D 56 28 (.S 37 0 (.S 38 0 (.S 56 0 (.S 84 0
  (.F 39 67 89 (.C [(79,42,6,54,73)] []) (.S 42 79 (.E))))))))))))) (.B 18 (.S 52 58 (.F 34 21 62 (.F 39 33
  89 (.C [(84,23,17,11,97),(54,6,42,28,73),(69,1,44,38,75)] [(78,81),(85,91)]) (.D 69 1 (.S 6 42 (.S 38 91
  (.S 69 0 (.M [(11,17),(23,73),(28,78),(84,97)])))))) (.S 11 0 (.D 39 33 (.S 39 0 (.C [(69,1,44,38,75)]
  [(6,42),(23,84),(28,78),(54,73)])))))) (.B 81 (.S 34 48 (.S 39 89 (.F 1 15 69 (.F 17 23 54 (.S 84 97 (.F
  37 58 85 (.D 52 24 (.S 38 91 (.D 56 28 (.S 52 0 (.S 56 0 (.C [(73,12,6,42,79)] [])))))) (.S 12 73 (.D 42
  28 (.E))))) (.S 12 91 (.D 38 24 (.S 28 56 (.S 38 0 (.S 52 58 (.E))))))) (.D 58 37 (.S 38 91 (.S 58 0 (.C
  [(79,42,6,12,73),(17,23,84,97,54)] []))))))) (.F 11 17 97 (.F 33 39 54 (.F 67 6 73 (.F 79 42 85 (.F 23 37
  84 (.F 28 56 78 (.B 21 (.S 12 62 (.M [(1,44),(38,75),(48,69),(52,95)])) (.F 58 52 62 (.F 12 89 91 (.F 15
  1 75 (.D 95 34 (.S 95 0 (.C [(69,24,38,44,48)] []))) (.S 24 0 (.S 34 48 (.E)))) (.D 15 1 (.S 15 0 (.S 24
  69 (.E))))) (.D 91 38 (.S 91 0 (.M [(1,44),(69,75)]))))) (.F 12 62 89 (.C [(75,15,21,24,38)]
  [(34,95),(52,58)]) (.S 15 52 (.E)))) (.S 28 56 (.F 62 12 34 (.B 1 (.F 48 52 91 (.C [(89,21,24,38,75)] [])
  (.S 75 89 (.E))) (.B 21 (.D 95 52 (.S 95 0 (.C [(75,38,44,48,69)] []))) (.F 15 52 75 (.F 24 38 69 (.C
  [(91,48,44,89,95)] []) (.S 89 95 (.E))) (.E)))) (.F 44 1 38 (.C [(75,15,52,24,69)] []) (.E))))) (.S 12 0
  (.D 84 78 (.S 84 0 (.F 21 34 58 (.C [(95,1,44,48,52)] [(38,75),(56,69)]) (.M
  [(1,44),(38,75),(56,69)])))))) (.S 37 58 (.D 62 34 (.S 62 0 (.D 84 78 (.S 84 0 (.B 44 (.S 69 75 (.M
  [(15,21),(52,95)])) (.F 38 75 91 (.S 56 69 (.S 48 52 (.C [(95,1,15,21,89)] []))) (.E))))))))) (.F 12 62
  91 (.F 79 42 85 (.F 23 37 84 (.F 28 56 78 (.F 58 21 52 (.F 15 1 75 (.D 95 34 (.S 95 0 (.C
  [(69,24,38,44,48)] []))) (.S 24 0 (.S 34 48 (.E)))) (.M [(1,44),(38,75)])) (.C [(75,15,21,24,38)]
  [(34,95),(52,58)])) (.S 28 56 (.B 52 (.S 21 34 (.C [(69,1,44,38,75)] [])) (.F 95 1 34 (.F 15 21 75 (.C
  [(69,24,38,44,48)] []) (.S 44 48 (.E))) (.S 24 38 (.E)))))) (.D 84 78 (.S 84 0 (.F 21 34 58 (.C
  [(95,1,44,48,52)] [(38,75),(56,69)]) (.M [(1,44),(38,75),(56,69)]))))) (.D 44 1 (.D 37 23 (.S 28 78 (.S
  37 0 (.S 44 0 (.S 79 0 (.S 84 0 (.C [(75,15,52,24,69)] [])))))))))) (.S 33 39 (.F 6 12 85 (.D 79 73 (.S
  28 56 (.S 79 0 (.F 34 21 95 (.D 91 38 (.D 58 52 (.S 24 69 (.S 58 0 (.S 91 0 (.C [(75,15,1,44,89)]
  [])))))) (.E))))) (.S 28 56 (.M [(1,95),(21,34),(38,44),(52,58),(69,75)])))))))) (.F 39 33 67 (.F 58 21
  62 (.F 84 23 97 (.F 11 17 81 (.F 54 6 73 (.F 12 18 91 (.D 95 1 (.S 42 79 (.S 95 0 (.F 15 75 85 (.C
  [(69,24,38,44,56)] []) (.S 44 56 (.E)))))) (.E)) (.M [(1,15),(18,56),(38,44),(69,75),(91,95)])) (.F 1 15
  69 (.F 38 24 91 (.D 56 18 (.S 56 0 (.M [(6,85),(12,73),(42,79)]))) (.E)) (.S 38 91 (.M
  [(6,12),(42,79)])))) (.F 6 12 85 (.D 79 18 (.S 79 0 (.C [(91,38,24,69,56)] [(1,95),(15,75),(44,81)])))
  (.M [(1,44),(38,75),(56,69),(81,95)]))) (.S 11 0 (.D 84 23 (.S 84 0 (.C [(95,1,44,56,18),(6,42,79,73,54)]
  [(38,75)]))))) (.S 11 0 (.D 84 23 (.S 84 0 (.F 12 62 91 (.D 95 1 (.D 58 21 (.S 42 79 (.S 58 0 (.S 95 0
  (.F 15 75 85 (.C [(69,24,38,44,56)] []) (.S 44 56 (.E)))))))) (.D 44 1 (.S 15 75 (.E))))))))) (.F 11 17
  97 (.F 56 44 91 (.F 79 42 73 (.S 23 84 (.F 67 6 39 (.F 33 47 54 (.F 12 62 89 (.D 75 15 (.S 75 0 (.F 1 78
  95 (.F 21 34 58 (.C [(90,40,52,48,96)] []) (.S 90 96 (.E))) (.S 21 58 (.S 90 96 (.E)))))) (.S 90 96 (.M
  [(1,15),(48,52)]))) (.D 90 40 (.S 90 0 (.M [(1,15),(34,62),(48,78),(52,58)])))) (.F 62 34 58 (.F 21 15 47
  (.S 75 0 (.F 1 78 95 (.C [(90,40,52,48,96)] []) (.S 90 96 (.E)))) (.D 90 40 (.E))) (.D 78 1 (.S 15 75 (.S
  47 96 (.E))))))) (.D 84 78 (.S 84 0 (.F 1 15 95 (.F 33 39 47 (.S 75 89 (.F 21 34 58 (.S 62 0 (.C
  [(90,40,52,48,96)] [])) (.E))) (.D 90 40 (.S 90 0 (.M [(34,48),(52,58)])))) (.S 33 39 (.S 40 90 (.S 48 96
  (.E)))))))) (.D 75 15 (.D 79 73 (.S 23 84 (.D 78 40 (.S 34 62 (.S 52 58 (.S 75 0 (.S 78 0 (.S 79 0 (.S 90
  96 (.C [(67,6,54,33,39)] [])))))))))))) (.S 6 12 (.S 33 39 (.S 73 79 (.D 96 90 (.S 96 0 (.C
  [(58,21,34,40,52)] [(1,15),(44,56),(75,89),(91,95)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_4 : verify cert_o0_4 0x38e33ce28455195e711a69842 15 = true := by decide +kernel

private def cert_o0_5 : Cert :=
  .F 22 28 90 (.F 53 42 96 (.F 80 10 74 (.B 81 (.S 1 69 (.S 38 91 (.F 2 6 52 (.F 34 40 64 (.C
  [(39,76,73,54,89),(46,58,93,23,84)] [(17,65),(47,85)]) (.S 39 76 (.D 85 47 (.S 85 0 (.M
  [(17,23),(54,73),(65,84)]))))) (.D 47 17 (.D 73 23 (.S 34 64 (.S 39 89 (.S 46 84 (.E))))))))) (.B 17 (.S
  33 39 (.D 84 46 (.S 73 76 (.S 84 0 (.F 1 44 69 (.F 38 75 91 (.C [(93,6,2,21,58)]
  [(34,64),(40,52),(85,89)]) (.M [(2,6),(34,64),(40,93),(52,58)])) (.M
  [(2,6),(21,34),(40,52),(58,64),(85,91)])))))) (.F 11 46 64 (.B 89 (.S 33 47 (.S 38 91 (.F 1 69 78 (.S 65
  84 (.C [(93,6,2,52,58)] [(20,34),(23,73),(62,76)])) (.S 34 62 (.M [(2,6),(23,93),(73,76),(52,58)])))))
  (.B 6 (.D 73 23 (.D 39 33 (.S 39 0 (.S 73 0 (.F 52 40 58 (.D 62 34 (.S 62 0 (.C [(91,21,47,44,38)]
  [(1,78),(69,75),(65,84)]))) (.D 91 38 (.D 84 65 (.S 84 0 (.S 91 0 (.M [(1,44),(47,75)])))))))))) (.F 54
  33 73 (.F 23 84 93 (.F 39 20 76 (.F 65 44 69 (.S 1 78 (.F 38 75 91 (.C [(62,2,21,47,85)]
  [(34,40),(52,58)]) (.M [(2,52),(34,40),(58,62)]))) (.D 78 40 (.S 78 0 (.M
  [(2,21),(34,62),(52,58),(85,91)])))) (.S 2 52 (.S 40 78 (.S 1 44 (.S 65 0 (.C [(91,38,75,47,85)] []))))))
  (.S 1 69 (.D 52 2 (.S 52 0 (.F 20 34 39 (.M [(21,47),(38,75),(62,76),(85,91)]) (.M
  [(38,75),(47,85)])))))) (.F 75 38 69 (.C [(91,21,2,62,85)] [(1,78),(44,93),(34,40),(52,58),(65,84)]) (.D
  85 62 (.D 84 78 (.S 84 0 (.S 85 0 (.M [(2,21),(34,40),(52,58)]))))))))) (.D 52 2 (.S 52 0 (.F 1 44 69 (.S
  65 0 (.F 23 73 93 (.F 20 6 39 (.F 33 47 54 (.F 38 75 91 (.C [(89,21,76,62,85)] []) (.S 62 76 (.E))) (.S
  38 91 (.S 62 76 (.E)))) (.S 62 0 (.C [(91,21,47,75,38)] []))) (.S 62 85 (.F 33 39 47 (.C
  [(91,21,89,75,38)] []) (.S 38 91 (.E)))))) (.S 23 73 (.M [(6,54),(21,76),(33,39),(62,85)])))))))) (.D 52
  2 (.S 52 0 (.B 81 (.S 1 69 (.S 34 64 (.S 38 91 (.F 39 76 89 (.C [(6,54,17,47,85)] [(23,73),(65,84)]) (.D
  47 17 (.S 23 84 (.E))))))) (.F 11 17 64 (.F 23 73 84 (.D 78 1 (.S 78 0 (.F 65 44 69 (.F 38 75 91 (.B 76
  (.S 20 34 (.C [(85,47,33,54,89)] [])) (.F 62 34 85 (.F 6 20 54 (.C [(89,21,47,33,39)] []) (.S 21 47
  (.E))) (.D 39 33 (.E)))) (.F 33 39 54 (.C [(76,6,20,34,62)] []) (.S 34 62 (.E)))) (.C
  [(33,39,76,6,54),(21,34,62,85,91)] [])))) (.S 6 85 (.D 62 34 (.S 62 0 (.F 1 44 69 (.F 33 39 47 (.C
  [(91,21,89,75,38)] []) (.S 38 91 (.E))) (.S 21 91 (.S 33 39 (.E)))))))) (.S 33 39 (.S 73 76 (.S 6 85 (.S
  84 0 (.F 1 44 69 (.C [(91,21,89,75,38)] []) (.S 21 91 (.E)))))))))))) (.S 74 80 (.F 38 44 75 (.F 1 69 78
  (.D 84 65 (.S 84 0 (.F 52 40 58 (.C [(64,11,17,20,34),(73,54,33,39,76),(21,81,62,85,89)] []) (.S 85 0 (.M
  [(11,17),(33,81),(39,76),(54,73)]))))) (.S 11 0 (.S 52 58 (.M
  [(21,34),(33,39),(54,73),(62,76),(85,89)])))) (.D 85 62 (.D 84 78 (.S 84 0 (.S 85 0 (.C
  [(11,17,20,34,64),(33,39,76,73,54)] [(21,58),(40,52)])))))))) (.S 53 0 (.F 1 44 69 (.F 10 58 80 (.D 52 2
  (.S 52 0 (.F 34 21 62 (.F 38 75 91 (.F 39 33 89 (.D 81 11 (.S 81 0 (.C [(46,74,93,23,84),(6,54,17,47,85)]
  []))) (.S 6 93 (.D 74 46 (.S 11 17 (.S 23 84 (.E)))))) (.D 39 33 (.S 39 0 (.F 6 54 93 (.D 74 46 (.S 11 17
  (.S 23 84 (.E)))) (.S 11 46 (.E)))))) (.S 11 46 (.D 84 23 (.D 39 33 (.D 54 6 (.S 38 75 (.S 39 0 (.S 54 0
  (.S 74 93 (.E)))))))))))) (.S 2 6 (.D 84 23 (.S 34 0 (.S 84 0 (.F 11 17 81 (.C [(91,38,75,47,85)]
  [(33,39),(54,89)]) (.S 38 91 (.S 39 89 (.E))))))))) (.D 39 33 (.S 39 0 (.C
  [(10,58,46,74,80),(34,21,91,85,62)] [(2,52),(6,54),(11,17),(23,84)])))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_5 : verify cert_o0_5 0x12e335e234470d5c610f20c46 15 = true := by decide +kernel

private def cert_o0_6 : Cert :=
  .F 33 39 54 (.F 52 40 48 (.F 10 80 96 (.F 75 38 69 (.F 1 44 78 (.D 56 28 (.S 56 0 (.F 22 67 90 (.D 64 11
  (.S 64 0 (.F 53 32 42 (.F 46 74 84 (.B 12 (.D 20 17 (.S 20 0 (.C [(93,23,37,85,79)] []))) (.F 62 17 85
  (.F 6 20 93 (.C [(73,23,37,65,79)] []) (.S 37 65 (.E))) (.E))) (.F 17 20 62 (.C [(85,6,12,73,79)] [])
  (.E))) (.D 74 37 (.D 84 65 (.S 74 0 (.S 84 0 (.C [(73,12,62,17,20)] [])))))))) (.S 11 0 (.F 12 62 65 (.D
  84 23 (.S 42 79 (.S 84 0 (.C [(93,32,85,37,74)] [])))) (.D 42 23 (.S 32 93 (.E)))))))) (.S 11 46 (.D 74
  37 (.S 74 0 (.C [(22,67,6,20,90),(12,62,85,79,73)] [(23,42),(32,53)]))))) (.F 53 42 67 (.C
  [(90,22,28,78,64),(11,17,23,84,46),(37,74,93,6,85)] [(12,62),(73,79)]) (.S 11 0 (.S 12 62 (.D 85 37 (.S
  74 93 (.E))))))) (.S 22 67 (.F 11 17 64 (.F 38 44 75 (.S 56 69 (.S 1 78 (.F 20 6 73 (.C
  [(85,37,23,42,79)] [(12,62),(65,84)]) (.S 37 65 (.E))))) (.S 78 84 (.M
  [(6,12),(20,73),(23,37),(42,79),(62,85)]))) (.S 37 85 (.S 84 0 (.C [(73,12,6,42,79)]
  [(1,44),(38,75),(56,69)])))))) (.S 1 0 (.D 56 28 (.D 75 38 (.S 56 0 (.S 74 80 (.S 75 0 (.C
  [(84,23,42,79,65),(32,53,67,6,85),(12,62,17,20,73)] [(11,64)])))))))) (.F 11 46 64 (.F 12 62 65 (.F 52 40
  48 (.F 10 80 96 (.D 90 22 (.S 90 0 (.F 53 32 42 (.F 28 56 78 (.D 84 23 (.S 84 0 (.C
  [(1,44,38,75,69),(37,74,93,79,85)] []))) (.S 38 75 (.M [(23,37),(74,93),(79,85)]))) (.S 37 74 (.D 56 44
  (.S 1 78 (.E))))))) (.S 22 0 (.C [(85,37,23,42,79)] [(1,44),(38,75),(56,69),(78,84)]))) (.S 1 0 (.D 84 23
  (.D 56 28 (.D 75 38 (.S 56 0 (.S 74 80 (.S 75 0 (.S 84 0 (.M [(32,53),(42,79)])))))))))) (.S 1 78 (.D 75
  38 (.S 56 0 (.S 75 0 (.C [(22,48,52,40,90),(10,80,32,53,96)] [(23,42),(74,93)])))))) (.S 10 80 (.D 52 48
  (.S 22 28 (.S 52 0 (.S 53 0 (.F 1 44 69 (.S 38 75 (.S 56 0 (.F 12 62 65 (.C [(93,23,37,85,79)] []) (.S 23
  93 (.E))))) (.S 12 62 (.S 23 37 (.E))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_6 : verify cert_o0_6 0x12431ce2b417155e310d21c42 15 = true := by decide +kernel

private def cert_o0_7 : Cert :=
  .D 84 46 (.S 84 0 (.F 33 39 81 (.B 93 (.D 37 2 (.D 80 10 (.S 37 0 (.D 53 42 (.S 53 0 (.S 80 0 (.F 1 15
  69 (.F 34 48 64 (.D 52 24 (.S 52 0 (.C [(89,12,91,38,75)] [(22,90),(28,56),(73,76)]))) (.D 56 28 (.S 56 0
  (.M [(12,73),(24,38),(75,89)])))) (.D 89 12 (.S 34 0 (.S 38 91 (.S 89 0 (.M [(22,28),(73,76)]))))))))))))
  (.B 48 (.S 1 15 (.D 56 28 (.S 56 0 (.F 53 32 42 (.C [(90,40,10,58,64)]
  [(2,37),(6,12),(73,79),(24,38),(74,80),(75,89)]) (.S 75 89 (.S 12 73 (.M
  [(10,24),(37,74),(40,90),(58,64)]))))))) (.F 22 28 90 (.F 34 40 64 (.F 76 6 73 (.F 12 89 91 (.F 42 53 79
  (.C [(75,15,1,44,38),(96,2,32,80,10),(37,58,52,24,74)] [(56,69)]) (.F 37 58 74 (.D 80 10 (.S 80 0 (.C
  [(52,15,1,69,24)] [(38,75),(44,56)]))) (.M [(1,15),(38,44),(56,69)]))) (.D 79 2 (.S 79 0 (.C
  [(96,10,80,32,53)] [(1,69),(15,52),(24,74),(37,58)])))) (.C
  [(37,58,10,80,74),(89,44,1,15,75),(38,32,69,56,91)] [(53,96)])) (.F 1 44 69 (.D 75 38 (.S 56 91 (.S 75 0
  (.F 12 6 73 (.S 24 74 (.D 80 32 (.S 76 0 (.S 80 0 (.C [(96,2,79,42,53)] []))))) (.D 96 53 (.E)))))) (.S
  74 80 (.M [(2,79),(6,76),(12,73),(42,91),(53,96)])))) (.D 79 2 (.S 6 12 (.S 34 0 (.D 91 38 (.S 53 0 (.S
  79 0 (.S 91 0 (.F 37 58 74 (.D 80 10 (.S 80 0 (.F 24 52 69 (.C [(75,15,1,44,89)] []) (.S 44 89 (.E)))))
  (.M [(1,15),(44,89),(69,75)])))))))))))) (.F 1 15 69 (.F 38 24 91 (.D 56 28 (.S 56 0 (.F 12 6 73 (.F 22
  48 90 (.F 34 40 64 (.F 42 53 79 (.F 52 2 58 (.S 37 74 (.D 80 10 (.S 80 0 (.S 93 96 (.E))))) (.E)) (.S 52
  58 (.S 10 80 (.S 37 74 (.E))))) (.S 74 80 (.M [(2,79),(42,53)]))) (.D 53 42 (.S 53 0 (.M
  [(2,37),(10,58),(74,80),(79,93)])))) (.S 53 96 (.F 22 48 90 (.C [(52,40,34,64,58)] [(10,80),(37,74)]) (.M
  [(10,58),(37,74)])))))) (.S 53 96 (.D 28 22 (.S 28 0 (.S 80 0 (.M
  [(2,6),(34,40),(37,58),(64,90),(79,93)])))))) (.S 34 40 (.S 38 91 (.F 12 6 73 (.F 22 28 90 (.C
  [(96,2,37,58,10)] [(42,53),(74,80),(79,93)]) (.S 53 0 (.F 2 37 79 (.C [(93,58,10,80,74)] []) (.S 10 80
  (.E))))) (.S 22 90 (.S 53 96 (.M [(10,58),(37,74)])))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_7 : verify cert_o0_7 0x12e139e21053155e711409446 15 = true := by decide +kernel

private def cert_o0_8 : Cert :=
  .S 11 64 (.D 66 52 (.S 66 0 (.F 56 44 91 (.F 1 15 78 (.F 74 24 37 (.F 10 40 58 (.F 75 47 89 (.F 33 39 54
  (.F 84 23 65 (.F 42 6 79 (.F 12 62 73 (.D 67 22 (.S 67 0 (.C [(90,20,34,48,76)] []))) (.D 48 22 (.E)))
  (.D 90 22 (.D 48 34 (.E)))) (.C [(67,6,20,90,22)] [(34,48),(62,76)])) (.D 90 22 (.D 48 34 (.D 62 12 (.S
  48 0 (.S 62 0 (.S 90 0 (.C [(84,23,42,79,65)] [])))))))) (.F 62 34 76 (.D 48 22 (.D 90 20 (.S 48 0 (.S 90
  0 (.F 6 42 67 (.C [(84,23,73,79,65)] []) (.S 65 84 (.E))))))) (.S 22 67 (.M [(23,42),(65,79)])))) (.D 75
  47 (.S 75 0 (.F 22 48 67 (.C [(33,39,76,6,54),(12,65,84,23,73)] [(42,79)]) (.S 12 65 (.D 84 23 (.S 33 54
  (.S 42 79 (.E))))))))) (.D 79 42 (.S 79 0 (.S 84 0 (.F 75 47 89 (.F 12 6 62 (.D 54 33 (.S 54 0 (.F 34 20
  48 (.C [(90,22,67,39,76)] []) (.E)))) (.D 48 22 (.S 33 39 (.E)))) (.C [(67,6,20,90,22)]
  [(34,48),(62,76)])))))) (.F 10 24 58 (.D 74 37 (.S 74 0 (.F 22 67 90 (.F 23 42 73 (.S 79 0 (.F 34 20 62
  (.F 47 12 33 (.C [(89,39,76,6,54)] []) (.E)) (.D 47 33 (.S 47 0 (.S 54 89 (.E)))))) (.D 47 33 (.S 34 62
  (.E)))) (.S 23 42 (.S 34 62 (.S 79 0 (.C [(89,12,47,33,54)] []))))))) (.S 23 42 (.S 34 0 (.S 79 0 (.F 22
  67 90 (.F 47 12 33 (.C [(89,39,76,6,54)] []) (.E)) (.C [(89,12,47,33,54)] []))))))) (.S 15 75 (.D 79 73
  (.S 79 0 (.F 22 67 90 (.F 23 37 84 (.D 74 24 (.D 78 40 (.S 10 58 (.S 74 0 (.S 78 0 (.F 33 39 54 (.C
  [(76,6,20,34,62)] []) (.S 34 62 (.E)))))))) (.S 10 24 (.M [(6,20),(33,54),(39,76),(34,62)]))) (.S 33 54
  (.S 34 62 (.S 78 84 (.S 23 37 (.D 58 10 (.S 24 74 (.E))))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_8 : verify cert_o0_8 0xe10de0f455195a601d09c42 15 = true := by decide +kernel

private def cert_o0_9 : Cert :=
  .S 11 64 (.F 53 42 67 (.F 22 28 48 (.F 23 73 84 (.F 54 6 33 (.F 2 62 79 (.D 58 20 (.S 39 76 (.S 58 0 (.F
  74 24 80 (.C [(66,38,44,1,69),(15,65,12,47,75)] [(56,91)]) (.F 1 15 44 (.D 65 12 (.S 47 75 (.S 56 91
  (.E)))) (.E)))))) (.D 39 20 (.S 39 0 (.C [(91,38,24,69,56),(1,15,75,47,44)] [(66,80)])))) (.S 58 62 (.D
  79 65 (.S 79 0 (.M [(1,44),(15,75),(24,38),(56,91),(66,69),(74,80)]))))) (.D 6 2 (.S 6 0 (.D 39 33 (.S 39
  0 (.S 58 62 (.S 74 80 (.M [(1,15),(38,44),(47,75),(56,91),(66,69)])))))))) (.S 1 15 (.D 79 2 (.S 23 84
  (.S 79 0 (.C [(74,24,38,66,80)] [(6,12),(20,39),(33,54),(47,75),(58,62)])))))) (.S 2 62 (.D 58 20 (.D 54
  33 (.D 76 48 (.S 54 0 (.S 58 0 (.D 84 65 (.S 12 47 (.S 76 0 (.S 84 0 (.C [(75,15,1,44,38)]
  [(24,74),(66,80),(56,69)]))))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_9 : verify cert_o0_9 0x8119e2f456194c211d09846 15 = true := by decide +kernel

private def cert_o0_10 : Cert :=
  .S 53 0 (.D 79 65 (.S 79 0 (.F 11 46 64 (.D 90 22 (.S 90 0 (.F 23 37 84 (.F 28 56 78 (.F 33 39 47 (.F 34
  48 62 (.D 91 38 (.S 91 0 (.F 44 1 89 (.F 15 52 75 (.D 58 10 (.S 58 0 (.C [(74,24,69,66,80)] []))) (.S 10
  80 (.E))) (.C [(74,24,52,66,80)] [(10,58)])))) (.S 1 15 (.D 89 75 (.S 89 0 (.M
  [(10,24),(38,66),(74,80)]))))) (.F 1 15 69 (.F 34 48 62 (.D 91 38 (.S 91 0 (.C [(74,24,52,66,80)]
  [(10,58)]))) (.M [(10,24),(38,66),(74,80)])) (.S 34 62 (.D 58 10 (.S 38 91 (.S 58 0 (.S 74 80 (.E))))))))
  (.S 34 62 (.F 15 52 75 (.D 58 10 (.D 47 33 (.S 39 89 (.S 47 0 (.S 58 0 (.C [(74,24,38,66,80)] []))))))
  (.S 10 80 (.E))))) (.S 28 56 (.D 62 34 (.S 62 0 (.F 10 24 80 (.F 33 39 47 (.F 89 44 75 (.F 1 15 69 (.C
  [(91,38,66,52,48)] []) (.S 38 91 (.E))) (.S 52 66 (.E))) (.F 1 15 69 (.C [(91,38,66,52,48)] []) (.S 38 91
  (.E)))) (.D 91 48 (.S 91 0 (.F 1 15 44 (.C [(89,39,33,47,75)] []) (.S 33 39 (.E)))))))))))) (.S 23 37 (.S
  62 0 (.F 1 44 69 (.C [(10,24,38,66,80),(22,28,56,91,48),(33,39,89,75,47)] []) (.S 10 80 (.S 22 28
  (.E)))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_10 : verify cert_o0_10 0xe11cc274531d0e611c08c02 15 = true := by decide +kernel

private def cert_o0_11 : Cert :=
  .D 54 33 (.S 54 0 (.F 10 24 80 (.F 11 46 64 (.D 74 37 (.S 74 0 (.F 12 62 91 (.D 34 20 (.S 34 0 (.C
  [(15,52,66,69,75),(23,42,28,78,84)] [(2,79),(22,90),(39,76),(53,67)]))) (.S 23 84 (.D 78 28 (.S 53 67 (.D
  39 20 (.S 22 90 (.S 39 0 (.S 78 0 (.S 79 0 (.C [(75,15,52,66,69)] [])))))))))))) (.D 79 2 (.D 91 12 (.S
  22 28 (.S 23 37 (.S 52 66 (.S 53 0 (.S 62 76 (.D 39 20 (.E)))))))))) (.D 75 15 (.S 75 0 (.C
  [(11,46,84,78,64),(23,37,2,79,42)] [(12,91),(20,39),(34,62),(22,28),(76,90),(53,67)])))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_11 : verify cert_o0_11 0xc11dc2d407044a611d09c04 15 = true := by decide +kernel

private def cert_o0_12 : Cert :=
  .S 11 64 (.S 56 0 (.D 93 74 (.S 93 0 (.F 1 15 78 (.D 84 65 (.D 37 2 (.S 37 0 (.S 84 0 (.F 10 24 80 (.F
  38 66 75 (.D 52 48 (.S 52 0 (.F 22 67 90 (.C [(20,34,62,76,39),(12,47,33,54,89)] []) (.S 34 62 (.C
  [(89,12,47,33,54)] []))))) (.S 12 62 (.D 54 33 (.S 54 0 (.F 34 20 48 (.C [(90,22,67,39,76)] []) (.E))))))
  (.F 54 33 89 (.D 75 47 (.S 12 62 (.S 75 0 (.F 34 20 48 (.C [(90,22,67,39,76)] []) (.E))))) (.D 67 22 (.S
  67 0 (.M [(20,90),(34,62),(48,76)]))))))))) (.D 37 2 (.S 37 0 (.C [(80,10,24,38,66),(90,20,34,62,76)]
  [(12,47),(22,67),(33,39),(54,89)])))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_12 : verify cert_o0_12 0x26115c0f415180e601509c06 15 = true := by decide +kernel

private def cert_o0_tail : Cert :=
  .S 11 46 (.S 53 67 (.F 1 15 78 (.F 10 24 80 (.F 54 33 89 (.F 39 20 76 (.D 90 22 (.S 90 0 (.F 28 56 65
  (.D 84 23 (.S 84 0 (.F 34 48 62 (.C [(12,47,75,38,91),(37,2,79,93,74)] [(52,66)]) (.S 37 74 (.D 66 38 (.S
  47 75 (.S 66 0 (.S 79 93 (.E))))))))) (.S 23 93 (.S 47 75 (.S 38 66 (.S 74 0 (.C [(62,2,52,48,34)]
  [])))))))) (.S 22 28 (.S 56 91 (.F 12 47 65 (.D 84 23 (.D 75 38 (.D 66 52 (.S 66 0 (.S 75 0 (.S 84 0 (.C
  [(79,2,37,74,93)] []))))))) (.S 2 52 (.S 23 93 (.S 38 66 (.E)))))))) (.F 20 34 90 (.F 22 28 48 (.S 56 91
  (.S 38 66 (.D 52 2 (.S 52 0 (.S 62 76 (.C [(84,23,93,79,65)] [(37,74)])))))) (.D 62 2 (.D 84 23 (.S 37 74
  (.S 38 66 (.E)))))) (.M [(2,37),(23,84),(28,56),(38,91),(65,79),(74,93),(52,66)]))) (.F 54 33 89 (.D 75
  47 (.S 75 0 (.F 39 20 76 (.D 90 22 (.S 90 0 (.F 28 56 65 (.D 84 23 (.D 37 2 (.S 37 0 (.S 79 93 (.S 84 0
  (.C [(91,12,62,34,48)] [])))))) (.S 2 62 (.S 23 93 (.E)))))) (.S 22 28 (.S 56 91 (.S 12 65 (.D 84 23 (.D
  37 2 (.S 37 0 (.S 79 93 (.E))))))))))) (.C [(93,23,37,2,79)]
  [(20,90),(34,62),(22,28),(48,76),(56,91),(65,84)]))) (.S 22 90 (.S 56 91 (.C
  [(79,2,37,23,93),(10,24,38,66,80),(20,34,62,76,39),(12,47,33,54,89)] [])))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o0_tail : verify cert_o0_tail 0x2e11dc0e4171c0e611d09c06 16 = true := by decide +kernel

private lemma P_orb0_in : P 0x3af37df2f4d71d7e793f79c66 16 := by
  have hinv_0 : ∀ x : Fin 98, (0x3af37df2f4d71d7e793f79c66 : ℕ).testBit (invV 57 x).val = (0x3af37df2f4d71d7e793f79c66 : ℕ).testBit x.val := by decide +kernel
  have hin_0 : P (clrv 0x3af37df2f4d71d7e793f79c66 5) 15 := by
    have heq : clrv 0x3af37df2f4d71d7e793f79c66 5 = 0x3af23d72b4910d6e782f79440 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_0
  have hrem_0 : rem2 0x3af37df2f4d71d7e793f79c66 5 (invV 57 ⟨5, by omega⟩).val = 0x3af37df2f4571d7e793f79c46 := by decide +kernel
  have hinv_1 : ∀ x : Fin 98, (0x3af37df2f4571d7e793f79c46 : ℕ).testBit (invV 57 x).val = (0x3af37df2f4571d7e793f79c46 : ℕ).testBit x.val := by decide +kernel
  have hin_1 : P (clrv 0x3af37df2f4571d7e793f79c46 25) 15 := by
    have heq : clrv 0x3af37df2f4571d7e793f79c46 25 = 0x32f37912f0551c76711979406 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_1
  have hrem_1 : rem2 0x3af37df2f4571d7e793f79c46 25 (invV 57 ⟨25, by omega⟩).val = 0x3ae37df2f4571d7e791f79c46 := by decide +kernel
  have hinv_2 : ∀ x : Fin 98, (0x3ae37df2f4571d7e791f79c46 : ℕ).testBit (invV 57 x).val = (0x3ae37df2f4571d7e791f79c46 : ℕ).testBit x.val := by decide +kernel
  have hin_2 : P (clrv 0x3ae37df2f4571d7e791f79c46 41) 15 := by
    have heq : clrv 0x3ae37df2f4571d7e791f79c46 41 = 0x3a8275f0f0551558781f71406 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_2
  have hrem_2 : rem2 0x3ae37df2f4571d7e791f79c46 41 (invV 57 ⟨41, by omega⟩).val = 0x3ae37de2f4571d5e791f79c46 := by decide +kernel
  have hinv_3 : ∀ x : Fin 98, (0x3ae37de2f4571d5e791f79c46 : ℕ).testBit (invV 57 x).val = (0x3ae37de2f4571d5e791f79c46 : ℕ).testBit x.val := by decide +kernel
  have hin_3 : P (clrv 0x3ae37de2f4571d5e791f79c46 31) 15 := by
    have heq : clrv 0x3ae37de2f4571d5e791f79c46 31 = 0x3ae244e2f4561d5c301f58c44 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_3
  have hrem_3 : rem2 0x3ae37de2f4571d5e791f79c46 31 (invV 57 ⟨31, by omega⟩).val = 0x3ae33de2f4571d5e711f79c46 := by decide +kernel
  have hinv_4 : ∀ x : Fin 98, (0x3ae33de2f4571d5e711f79c46 : ℕ).testBit (invV 57 x).val = (0x3ae33de2f4571d5e711f79c46 : ℕ).testBit x.val := by decide +kernel
  have hin_4 : P (clrv 0x3ae33de2f4571d5e711f79c46 16) 15 := by
    have heq : clrv 0x3ae33de2f4571d5e711f79c46 16 = 0x38e33ce28455195e711a69842 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_4
  have hrem_4 : rem2 0x3ae33de2f4571d5e711f79c46 16 (invV 57 ⟨16, by omega⟩).val = 0x1ae33de2f4571d5e711f69c46 := by decide +kernel
  have hinv_5 : ∀ x : Fin 98, (0x1ae33de2f4571d5e711f69c46 : ℕ).testBit (invV 57 x).val = (0x1ae33de2f4571d5e711f69c46 : ℕ).testBit x.val := by decide +kernel
  have hin_5 : P (clrv 0x1ae33de2f4571d5e711f69c46 18) 15 := by
    have heq : clrv 0x1ae33de2f4571d5e711f69c46 18 = 0x12e335e234470d5c610f20c46 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_5
  have hrem_5 : rem2 0x1ae33de2f4571d5e711f69c46 18 (invV 57 ⟨18, by omega⟩).val = 0x12e33de2f4571d5e711f29c46 := by decide +kernel
  have hinv_6 : ∀ x : Fin 98, (0x12e33de2f4571d5e711f29c46 : ℕ).testBit (invV 57 x).val = (0x12e33de2f4571d5e711f29c46 : ℕ).testBit x.val := by decide +kernel
  have hin_6 : P (clrv 0x12e33de2f4571d5e711f29c46 21) 15 := by
    have heq : clrv 0x12e33de2f4571d5e711f29c46 21 = 0x12431ce2b417155e310d21c42 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_6
  have hrem_6 : rem2 0x12e33de2f4571d5e711f29c46 21 (invV 57 ⟨21, by omega⟩).val = 0x12e13de2f4571d5e711d29c46 := by decide +kernel
  have hinv_7 : ∀ x : Fin 98, (0x12e13de2f4571d5e711d29c46 : ℕ).testBit (invV 57 x).val = (0x12e13de2f4571d5e711d29c46 : ℕ).testBit x.val := by decide +kernel
  have hin_7 : P (clrv 0x12e13de2f4571d5e711d29c46 17) 15 := by
    have heq : clrv 0x12e13de2f4571d5e711d29c46 17 = 0x12e139e21053155e711409446 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_7
  have hrem_7 : rem2 0x12e13de2f4571d5e711d29c46 17 (invV 57 ⟨17, by omega⟩).val = 0x2e13de2f4571d5e711d09c46 := by decide +kernel
  have hinv_8 : ∀ x : Fin 98, (0x2e13de2f4571d5e711d09c46 : ℕ).testBit (invV 57 x).val = (0x2e13de2f4571d5e711d09c46 : ℕ).testBit x.val := by decide +kernel
  have hin_8 : P (clrv 0x2e13de2f4571d5e711d09c46 32) 15 := by
    have heq : clrv 0x2e13de2f4571d5e711d09c46 32 = 0xe10de0f455195a601d09c42 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_8
  have hrem_8 : rem2 0x2e13de2f4571d5e711d09c46 32 (invV 57 ⟨32, by omega⟩).val = 0x2e11de2f4571d5e611d09c46 := by decide +kernel
  have hinv_9 : ∀ x : Fin 98, (0x2e11de2f4571d5e611d09c46 : ℕ).testBit (invV 57 x).val = (0x2e11de2f4571d5e611d09c46 : ℕ).testBit x.val := by decide +kernel
  have hin_9 : P (clrv 0x2e11de2f4571d5e611d09c46 40) 15 := by
    have heq : clrv 0x2e11de2f4571d5e611d09c46 40 = 0x8119e2f456194c211d09846 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_9
  have hrem_9 : rem2 0x2e11de2f4571d5e611d09c46 40 (invV 57 ⟨40, by omega⟩).val = 0x2e11dc2f4571d4e611d09c46 := by decide +kernel
  have hinv_10 : ∀ x : Fin 98, (0x2e11dc2f4571d4e611d09c46 : ℕ).testBit (invV 57 x).val = (0x2e11dc2f4571d4e611d09c46 : ℕ).testBit x.val := by decide +kernel
  have hin_10 : P (clrv 0x2e11dc2f4571d4e611d09c46 6) 15 := by
    have heq : clrv 0x2e11dc2f4571d4e611d09c46 6 = 0xe11cc274531d0e611c08c02 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_10
  have hrem_10 : rem2 0x2e11dc2f4571d4e611d09c46 6 (invV 57 ⟨6, by omega⟩).val = 0x2e11dc2f4171d4e611d09c06 := by decide +kernel
  have hinv_11 : ∀ x : Fin 98, (0x2e11dc2f4171d4e611d09c06 : ℕ).testBit (invV 57 x).val = (0x2e11dc2f4171d4e611d09c06 : ℕ).testBit x.val := by decide +kernel
  have hin_11 : P (clrv 0x2e11dc2f4171d4e611d09c06 44) 15 := by
    have heq : clrv 0x2e11dc2f4171d4e611d09c06 44 = 0xc11dc2d407044a611d09c04 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_11
  have hrem_11 : rem2 0x2e11dc2f4171d4e611d09c06 44 (invV 57 ⟨44, by omega⟩).val = 0x2e11dc0f4171c4e611d09c06 := by decide +kernel
  have hinv_12 : ∀ x : Fin 98, (0x2e11dc0f4171c4e611d09c06 : ℕ).testBit (invV 57 x).val = (0x2e11dc0f4171c4e611d09c06 : ℕ).testBit x.val := by decide +kernel
  have hin_12 : P (clrv 0x2e11dc0f4171c4e611d09c06 42) 15 := by
    have heq : clrv 0x2e11dc0f4171c4e611d09c06 42 = 0x26115c0f415180e601509c06 := by decide +kernel
    rw [heq]; exact verify_sound _ _ _ ok_o0_12
  have hrem_12 : rem2 0x2e11dc0f4171c4e611d09c06 42 (invV 57 ⟨42, by omega⟩).val = 0x2e11dc0e4171c0e611d09c06 := by decide +kernel
  have htail : P 0x2e11dc0e4171c0e611d09c06 16 := verify_sound _ _ _ ok_o0_tail
  have hp_12 : P 0x2e11dc0f4171c4e611d09c06 16 := P_inv0_step _ 42 15 (by omega) hinv_12 hin_12 (by rw [hrem_12]; exact htail)
  have hp_11 : P 0x2e11dc2f4171d4e611d09c06 16 := P_inv0_step _ 44 15 (by omega) hinv_11 hin_11 (by rw [hrem_11]; exact hp_12)
  have hp_10 : P 0x2e11dc2f4571d4e611d09c46 16 := P_inv0_step _ 6 15 (by omega) hinv_10 hin_10 (by rw [hrem_10]; exact hp_11)
  have hp_9 : P 0x2e11de2f4571d5e611d09c46 16 := P_inv0_step _ 40 15 (by omega) hinv_9 hin_9 (by rw [hrem_9]; exact hp_10)
  have hp_8 : P 0x2e13de2f4571d5e711d09c46 16 := P_inv0_step _ 32 15 (by omega) hinv_8 hin_8 (by rw [hrem_8]; exact hp_9)
  have hp_7 : P 0x12e13de2f4571d5e711d29c46 16 := P_inv0_step _ 17 15 (by omega) hinv_7 hin_7 (by rw [hrem_7]; exact hp_8)
  have hp_6 : P 0x12e33de2f4571d5e711f29c46 16 := P_inv0_step _ 21 15 (by omega) hinv_6 hin_6 (by rw [hrem_6]; exact hp_7)
  have hp_5 : P 0x1ae33de2f4571d5e711f69c46 16 := P_inv0_step _ 18 15 (by omega) hinv_5 hin_5 (by rw [hrem_5]; exact hp_6)
  have hp_4 : P 0x3ae33de2f4571d5e711f79c46 16 := P_inv0_step _ 16 15 (by omega) hinv_4 hin_4 (by rw [hrem_4]; exact hp_5)
  have hp_3 : P 0x3ae37de2f4571d5e791f79c46 16 := P_inv0_step _ 31 15 (by omega) hinv_3 hin_3 (by rw [hrem_3]; exact hp_4)
  have hp_2 : P 0x3ae37df2f4571d7e791f79c46 16 := P_inv0_step _ 41 15 (by omega) hinv_2 hin_2 (by rw [hrem_2]; exact hp_3)
  have hp_1 : P 0x3af37df2f4571d7e793f79c46 16 := P_inv0_step _ 25 15 (by omega) hinv_1 hin_1 (by rw [hrem_1]; exact hp_2)
  have hp_0 : P 0x3af37df2f4d71d7e793f79c66 16 := P_inv0_step _ 5 15 (by omega) hinv_0 hin_0 (by rw [hrem_0]; exact hp_1)
  exact hp_0

/- Orbit 1 (size 24, rep=8). -/

private def cert_o1 : Cert :=
  .B 15 (.F 79 31 42 (.D 91 48 (.S 91 0 (.F 28 5 32 (.F 44 25 47 (.C [(6,20,7,33,54),(16,10,24,27,46)]
  [(17,62),(23,37),(36,84),(39,51),(40,90),(74,80)]) (.S 54 0 (.M
  [(7,37),(10,24),(16,46),(20,90),(23,84),(27,80),(36,40)]))) (.D 90 20 (.S 6 25 (.D 16 10 (.S 16 0 (.D 74
  37 (.S 44 47 (.S 74 0 (.S 90 0 (.M [(7,33),(17,62),(23,27),(36,39)])))))))))))) (.D 74 24 (.S 27 33 (.S
  32 0 (.S 62 0 (.S 74 0 (.M [(5,48),(40,90),(10,16),(20,39),(44,47),(51,54)]))))))) (.B 42 (.F 64 16 90
  (.F 20 17 39 (.F 9 44 54 (.F 51 1 47 (.F 21 24 25 (.D 62 41 (.S 62 0 (.M
  [(5,75),(10,29),(18,32),(27,33),(31,84),(37,40),(48,52),(74,80)]))) (.D 33 29 (.E))) (.D 62 25 (.S 62 0
  (.S 84 0 (.M [(10,24),(18,32),(29,74),(37,40),(48,52)]))))) (.S 21 24 (.D 75 27 (.D 62 41 (.D 84 31 (.D
  52 40 (.S 52 0 (.S 62 0 (.S 75 0 (.S 84 0 (.M [(10,29),(18,32),(37,74)]))))))))))) (.S 21 24 (.M
  [(1,5),(10,29),(18,32),(27,75),(37,41),(40,52),(44,48),(74,80)]))) (.C [(62,17,47,21,25),(75,5,54,33,27)]
  [(1,51),(31,84),(9,39),(18,37),(24,52),(29,32),(74,80),(44,48)])) (.F 91 21 48 (.B 31 (.F 18 24 32 (.F 44
  9 47 (.C [(62,7,20,6,41),(63,10,16,19,33)] [(5,75),(40,46),(23,27),(29,74),(36,39),(51,54),(64,90)]) (.D
  62 7 (.S 27 46 (.D 74 29 (.S 6 20 (.D 63 10 (.S 62 0 (.S 63 0 (.S 74 0 (.M
  [(5,19),(16,64),(36,40)])))))))))) (.M
  [(6,20),(7,75),(33,63),(9,23),(16,19),(36,39),(40,90),(41,62),(51,54),(44,47)])) (.B 7 (.D 63 25 (.S 63 0
  (.F 45 39 90 (.C [(64,16,46,40,36),(19,5,24,27,80),(18,32,28,9,79),(41,6,54,17,47)]
  [(23,51),(29,74),(44,92)]) (.S 44 47 (.M
  [(5,19),(6,54),(29,74),(16,46),(17,23),(18,24),(27,80),(28,32)]))))) (.F 52 24 40 (.B 41 (.S 18 32 (.F 45
  10 39 (.F 46 16 74 (.D 80 19 (.D 64 36 (.S 64 0 (.S 80 0 (.F 20 17 63 (.M
  [(1,5),(9,23),(25,75),(44,92),(29,33),(51,54)]) (.D 51 1 (.D 75 5 (.S 9 44 (.E))))))))) (.D 75 5 (.D 63
  33 (.D 92 44 (.S 63 0 (.S 75 0 (.S 92 0 (.M [(1,36),(9,23),(17,54)])))))))) (.D 44 1 (.D 19 5 (.E)))))
  (.F 62 17 25 (.B 33 (.D 75 5 (.S 6 20 (.D 92 44 (.S 75 0 (.S 92 0 (.F 1 36 51 (.C
  [(28,9,79,18,32),(23,37,74,46,84)] [(10,80),(16,64),(45,90)]) (.D 90 45 (.S 90 0 (.C [(79,9,28,32,18)]
  [(10,80),(16,46),(37,74)]))))))))) (.F 63 10 20 (.F 6 29 54 (.F 45 39 90 (.F 64 16 36 (.F 19 5 80 (.D 92
  44 (.S 92 0 (.C [(75,27,1,51,47),(28,9,79,18,32),(23,37,74,46,84)] []))) (.S 46 0 (.M
  [(9,79),(23,51),(18,37),(44,47)]))) (.F 51 23 47 (.C [(80,32,18,37,74)] [(5,28),(9,79),(44,92),(27,75)])
  (.D 92 5 (.D 79 18 (.S 28 32 (.E)))))) (.D 79 18 (.S 79 0 (.C [(16,19,5,84,46),(1,27,75,47,44)]
  [(23,37),(28,32),(74,80)])))) (.S 18 37 (.S 28 0 (.F 19 16 80 (.C [(75,27,1,44,47)]
  [(36,64),(39,92),(45,90),(46,84)]) (.D 84 36 (.S 1 44 (.D 92 39 (.S 45 90 (.S 47 75 (.E)))))))))) (.D 19
  5 (.S 19 0 (.D 64 36 (.D 92 44 (.S 64 0 (.S 92 0 (.C [(1,27,75,47,51),(28,9,79,18,32),(23,37,74,46,84)]
  []))))))))) (.D 51 1 (.D 92 5 (.D 37 18 (.S 37 0 (.D 84 46 (.S 51 0 (.S 84 0 (.S 92 0 (.M
  [(9,28),(10,80),(16,64),(27,33),(29,32),(45,90)]))))))))))) (.D 64 16 (.D 45 39 (.D 92 44 (.S 1 51 (.S 45
  0 (.S 64 0 (.S 92 0 (.F 75 25 47 (.F 19 33 80 (.D 63 20 (.S 63 0 (.F 32 28 29 (.C [(84,23,9,79,41)]
  [(6,54),(17,62)]) (.D 54 17 (.E))))) (.M [(6,20),(9,79),(23,84),(17,62),(28,41)])) (.D 54 9 (.S 20 0 (.D
  84 23 (.S 28 32 (.S 29 79 (.E))))))))))))))))) (.D 75 27 (.S 75 0 (.F 62 17 41 (.F 92 31 39 (.F 1 36 51
  (.F 28 9 32 (.D 79 29 (.S 79 0 (.F 6 20 54 (.C [(23,37,40,46,84),(33,19,16,10,63)] [(64,90),(74,80)]) (.S
  19 80 (.S 10 40 (.S 64 0 (.C [(84,23,37,74,46)] []))))))) (.S 6 20 (.D 74 37 (.S 74 0 (.S 84 0 (.M
  [(10,63),(16,64),(19,33),(40,90)])))))) (.D 90 20 (.S 6 29 (.D 79 9 (.S 28 32 (.S 37 74 (.D 46 16 (.S 46
  0 (.S 79 0 (.S 90 0 (.C [(80,10,63,33,19)] []))))))))))) (.D 54 6 (.D 63 10 (.D 19 16 (.S 19 0 (.S 23 29
  (.S 32 46 (.E)))))))) (.S 1 51 (.S 9 39 (.D 64 16 (.S 64 0 (.S 92 0 (.M
  [(10,63),(29,32),(19,33),(74,80),(40,46)])))))))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o1 : verify cert_o1 0x1c118c01c059f7b3bbbf86e2 16 = true := by decide +kernel

private lemma P_orb1_in : P 0x1c118c01c059f7b3bbbf86e2 16 := verify_sound _ _ _ ok_o1

/- Orbit 2 (size 8, rep=2). -/

private def cert_o2 : Cert :=
  .S 54 0 (.M [(1,7),(11,25),(15,19),(28,56),(31,84),(41,53),(42,91),(64,90),(74,80)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o2 : verify cert_o2 0x1c110c010160060092088882 16 = true := by decide +kernel

private lemma P_orb2_in : P 0x1c110c010160060092088882 16 := verify_sound _ _ _ ok_o2

/- Orbit 3 (size 8, rep=1). -/

private def cert_o3 : Cert :=
  .S 6 54 (.S 11 64 (.S 19 80 (.S 21 91 (.S 28 56 (.S 37 74 (.S 45 90 (.E)))))))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private lemma ok_o3 : verify cert_o3 0x1c118c01c170202010280840 16 = true := by decide +kernel

private lemma P_orb3_in : P 0x1c118c01c170202010280840 16 := verify_sound _ _ _ ok_o3

private lemma P_tail_16 : P 0x1c118c01c178000000000000 17 := smallMask_sound 17 0x1c118c01c178000000000000 (by decide +kernel)

private lemma P_non0 : P 0x3bfbfdfafef79f7f7bbff9fe6 17 := by
  have hinv_0 : ∀ j : Fin 24, ∀ x : Fin 98, (0x3bfbfdfafef79f7f7bbff9fe6 : ℕ).testBit (stab j x).val = (0x3bfbfdfafef79f7f7bbff9fe6 : ℕ).testBit x.val := by decide +kernel
  have horb_0 : ∀ x : Fin 98, (0x3bfbfdfafef79f7f7bbff9fe6 : ℕ).testBit x.val = true → (0x1c118c01c179f7f7bbff9fe6 : ℕ).testBit x.val = true ∨ ∃ j : Fin 24, stab j x = ⟨57, by omega⟩ := by decide +kernel
  have hin_0 : P (clrv 0x3bfbfdfafef79f7f7bbff9fe6 57) 16 := by
    have heq : clrv 0x3bfbfdfafef79f7f7bbff9fe6 57 = 0x3af37df2f4d71d7e793f79c66 := by decide +kernel
    rw [heq]; exact P_orb0_in
  have hinv_1 : ∀ j : Fin 24, ∀ x : Fin 98, (0x1c118c01c179f7f7bbff9fe6 : ℕ).testBit (stab j x).val = (0x1c118c01c179f7f7bbff9fe6 : ℕ).testBit x.val := by decide +kernel
  have horb_1 : ∀ x : Fin 98, (0x1c118c01c179f7f7bbff9fe6 : ℕ).testBit x.val = true → (0x1c118c01c1782620922888e6 : ℕ).testBit x.val = true ∨ ∃ j : Fin 24, stab j x = ⟨8, by omega⟩ := by decide +kernel
  have hin_1 : P (clrv 0x1c118c01c179f7f7bbff9fe6 8) 16 := by
    have heq : clrv 0x1c118c01c179f7f7bbff9fe6 8 = 0x1c118c01c059f7b3bbbf86e2 := by decide +kernel
    rw [heq]; exact P_orb1_in
  have hinv_2 : ∀ j : Fin 24, ∀ x : Fin 98, (0x1c118c01c1782620922888e6 : ℕ).testBit (stab j x).val = (0x1c118c01c1782620922888e6 : ℕ).testBit x.val := by decide +kernel
  have horb_2 : ∀ x : Fin 98, (0x1c118c01c1782620922888e6 : ℕ).testBit x.val = true → (0x1c118c01c178202010280842 : ℕ).testBit x.val = true ∨ ∃ j : Fin 24, stab j x = ⟨2, by omega⟩ := by decide +kernel
  have hin_2 : P (clrv 0x1c118c01c1782620922888e6 2) 16 := by
    have heq : clrv 0x1c118c01c1782620922888e6 2 = 0x1c110c010160060092088882 := by decide +kernel
    rw [heq]; exact P_orb2_in
  have hinv_3 : ∀ j : Fin 24, ∀ x : Fin 98, (0x1c118c01c178202010280842 : ℕ).testBit (stab j x).val = (0x1c118c01c178202010280842 : ℕ).testBit x.val := by decide +kernel
  have horb_3 : ∀ x : Fin 98, (0x1c118c01c178202010280842 : ℕ).testBit x.val = true → (0x1c118c01c178000000000000 : ℕ).testBit x.val = true ∨ ∃ j : Fin 24, stab j x = ⟨1, by omega⟩ := by decide +kernel
  have hin_3 : P (clrv 0x1c118c01c178202010280842 1) 16 := by
    have heq : clrv 0x1c118c01c178202010280842 1 = 0x1c118c01c170202010280840 := by decide +kernel
    rw [heq]; exact P_orb3_in
  have ho_3 : P 0x1c118c01c178202010280842 17 := P_orbit_step _ 0x1c118c01c178000000000000 1 16 (by omega) hinv_3 horb_3 hin_3 P_tail_16
  have ho_2 : P 0x1c118c01c1782620922888e6 17 := P_orbit_step _ 0x1c118c01c178202010280842 2 16 (by omega) hinv_2 horb_2 hin_2 ho_3
  have ho_1 : P 0x1c118c01c179f7f7bbff9fe6 17 := P_orbit_step _ 0x1c118c01c1782620922888e6 8 16 (by omega) hinv_1 horb_1 hin_1 ho_2
  have ho_0 : P 0x3bfbfdfafef79f7f7bbff9fe6 17 := P_orbit_step _ 0x1c118c01c179f7f7bbff9fe6 57 16 (by omega) hinv_0 horb_0 hin_0 ho_1
  exact ho_0

private lemma mem_non0 : ∀ x : Fin 98, x ≠ 0 → (R 0).testBit x.val = false →
    (0x3bfbfdfafef79f7f7bbff9fe6 : ℕ).testBit x.val = true := by decide +kernel

private lemma indep_le_17 (s : Finset (Fin 98)) (hind : G.IsIndepSet (s : Set (Fin 98))) :
    s.card ≤ 17 := by
  by_contra! hgt
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < s.card)
  let s' := s.image (shift a)
  have hs'_card : s'.card = s.card := card_image_of_injective s (shift_inj a)
  have h0_mem : (0 : Fin 98) ∈ s' := by
    rw [mem_image]; exact ⟨a, ha, Fin.ext (sub98_self a.val a.isLt)⟩
  have hs'_ind : Indep s' := by
    intro x hx y hy hne
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    change t (shift a u) (shift a v) = false
    rw [shift_adj]
    exact Bool.eq_false_iff.mpr (hind hu hv (fun h => hne (congrArg _ h)))
  have hsub : ∀ x ∈ s'.erase 0, (0x3bfbfdfafef79f7f7bbff9fe6 : ℕ).testBit x.val = true := fun x hx => by
    obtain ⟨hx0, hxs⟩ := mem_erase.mp hx
    exact mem_non0 x hx0 (hs'_ind 0 h0_mem x hxs hx0.symm)
  have hlt := P_non0 (s'.erase 0) hsub (indep_mono (erase_subset _ _) hs'_ind)
  have := card_erase_add_one h0_mem
  omega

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

private theorem H_le_17_of_le_98 {n : ℕ} (hn : n ≤ 98) : Erdos151.H n ≤ 17 := by
  let e := Fin.castLEEmb hn
  let F := G.comap e
  have hF : F.CliqueFree 3 := triangle_free.comap (SimpleGraph.Embedding.comap e G).isContained
  obtain ⟨s, hI⟩ := H_attained F hF
  have hi : G.IsIndepSet ((s.map e : Finset (Fin 98)) : Set (Fin 98)) := by
    intro x hx y hy hne hab
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    exact hI.isIndepSet hu hv (fun h => hne (congrArg e h)) hab
  simpa [hI.card_eq] using indep_le_17 (s.map e) hi

private theorem R318_ge_99 (n : ℕ) (hH : Erdos151.H n = 18) : 99 ≤ n := by
  by_contra hlt
  have hle := H_le_17_of_le_98 (n := n) (by omega)
  omega

end R318Witness


open Finset SimpleGraph
open scoped Classical

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H n = 19` (entire `H(n) = 18`
pure-triangle case unconditionally eliminated). -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 19 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (let k := Erdos151.H n - 1
     Erdos151.H n ≤ n →
     2 * (n - 1) * (n - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * n) ((k - 4) ^ 2 / 2)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

/-- Residual pure-triangle `K_4`-free graphs at `20 ≤ Erdos151.H n`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 20 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = Erdos151.H n → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (Erdos151.H n - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (let k := Erdos151.H n - 1
     Erdos151.H n ≤ n →
     2 * (n - 1) * (n - k) ≤ k * (k - 1) * max (k * (k + 1) + 2 - 2 * n) ((k - 4) ^ 2 / 2)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1.H2 := by
  intro h19 hge20 n hH18 G h4 hdeg hcod hcovered hfolk htau2 hkns hpeel
  by_cases hEq18 : Erdos151.H n = 18
  · have h99 : 99 ≤ n := R318Witness.R318_ge_99 n hEq18
    have h116 : n ≤ 116 := by
      have hp := hpeel (by omega)
      rw [hEq18] at hp
      by_contra! hge
      change 2 * (n - 1) * (n - 17) ≤ 17 * 16 * max (17 * (17 + 1) + 2 - 2 * n) ((17 - 4) ^ 2 / 2) at hp
      have hmax : max (17 * (17 + 1) + 2 - 2 * n) ((17 - 4) ^ 2 / 2) = 84 := by omega
      rw [hmax] at hp
      have hprod : 2 * 116 * 100 ≤ 2 * (n - 1) * (n - 17) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
      omega
    rw [hEq18]
    by_contra hfail
    have halpha : Threshold18.AllHaveTriangle G := by
      intro U hU
      by_contra hfree
      push Not at hfree
      have htr := Threshold18.transversal_of_free U
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => hfree a ha b hb c hc hab hac hbc)
        (fun a _ b _ hab => hcovered a b hab)
      rw [hU] at htr
      exact hfail htr
    have hdeg17 : ∀ v, (univ.filter (G.Adj v)).card ≤ 17 := fun v => by
      have := hdeg v; omega
    have hkns18 : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 17 + 6 * t → t0 ≤ t) →
        t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card := fun m0 t0 hm3 hmn ht0 =>
      hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega))
    exact Threshold18.threshold_bound h99 h116 h4 hdeg17 halpha hkns18
  · by_cases hEq19 : Erdos151.H n = 19
    · exact h19 n hEq19 G h4 hdeg hcod hcovered hfolk htau2 hkns hpeel
    · exact hge20 n (by omega) G h4 hdeg hcod hcovered hfolk htau2 hkns hpeel

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1
