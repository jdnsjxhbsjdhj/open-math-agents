import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Pure-Triangle `H(n) = 19` Closure of `n = 108`

Eliminates `n = 108` unconditionally from `106 ≤ n ≤ 108` (`...R1.H1.R1.H3.R1.H2.R1.H1.R1.H1`),
reducing the entire pure-triangle `H(n) = 19` branch to ONLY TWO SINGLETON ORDERS:
- `H1`: pure-triangle `K_4`-free graphs at `n = 106`,
- `H2`: pure-triangle `K_4`-free graphs at `n = 107`.

Uses our **Joint `(U₀, R \ A)` Ramsey Theorem**: for a maximum independent set `I₁ ⊆ U₀` (`a = |I₁|`),
every independent set `I₂ ⊆ (R \ A) \ I₁` makes `N ∪ I₁ ∪ I₂` triangle-free, forcing
`|R \ A| ≤ a + R(4, 19 - d - a) - 1` simultaneously with sharp `|U₀|` bounds (`0, 3, 8, (19 - d) + 8`
for `a = 0..3`). Combined with `B`-split tangents (`(15, 36)` for `d ≤ 13`, `(13, 31)` for `d ≥ 14`),
`48 * t ≤ ∑ S + 20 * ∑ d`, and KNS `27/7/6` at `m₀ = 37, t₀ = 43`, this proves
`30 * T + 2 * S + 40 * d ≤ 2887`, contradicting `46 * 43 * 107 * 106 = 22,434,476 > 22,431,990 = 7770 * 2887`.
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Joint19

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

private lemma sum_twoS_lower_r4 {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4) :
    48 * (G.cliqueFinset 3).card ≤
      (∑ w : Fin m,
        let N := univ.filter (G.Adj w)
        ∑ z ∈ (univ.erase w) \ N,
          ∑ a ∈ N.filter (G.Adj z), ((N.filter (G.Adj z)).filter (G.Adj a)).card) +
      20 * ∑ w : Fin m, (univ.filter (G.Adj w)).card := by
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
  have hpt : ∀ c : ℕ, 8 * c ≤ c * (c - 1) + 20 := by
    intro c
    rcases le_or_gt c 4 with h | h
    · interval_cases c <;> omega
    · obtain ⟨k, rfl⟩ : ∃ k, c = k + 5 := ⟨c - 5, by omega⟩
      have hsub : k + 5 - 1 = k + 4 := by omega
      rw [hsub]
      nlinarith
  have hagg :
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), 8 * (C a b).card ≤
      ∑ a : Fin m, ∑ b ∈ univ.filter (G.Adj a), ((C a b).card * ((C a b).card - 1) + 20) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hpt (C a b).card
  simp_rw [← Finset.mul_sum] at hagg
  rw [hsum_c] at hagg
  simp_rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm _ 20] at hagg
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


end Joint19

end


section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Joint19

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

/-- Ramsey upper bound table `R(4, k) - 1` for `k = 1..7` (infinity `m` for `k ≥ 8`). -/
private def r4Pred19 (m k : ℕ) : ℕ :=
  match k with
  | 0 | 1 => 0
  | 2 => 3
  | 3 => 8
  | 4 => 17
  | 5 => 30
  | 6 => 49
  | 7 => 74
  | _ => m

/-- Joint `(U₀, R \ A)` Ramsey Theorem:
Let `I₁ ⊆ U₀` be a maximum independent set (`a = |I₁|`). For EVERY independent set
`I₂ ⊆ (R \ A) \ I₁`, the union `N ∪ I₁ ∪ I₂` is triangle-free (since `U₀` has zero edges to `N`,
`R \ A` has no edges inside `N(z) ∩ N`, and `I₁ ∪ I₂` is bipartite!). Hence `a + |I₂| ≤ r - 1`,
forcing BOTH `|R \ A| ≤ a + R(4, r - a) - 1` AND sharp bounds on `|U₀|` (`0, 3, 8, r + 8` for
`a = 0, 1, 2, 3`, and `|U₀| ≤ |R \ A|` for `a ≥ 4`) simultaneously! -/
private lemma joint_u0_ra_le_19 {m : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle G)
    {N R A : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R) (_hAR : A ⊆ R)
    (hA_zero : ∀ z ∈ R \ A, twiceEdges G (N.filter (G.Adj z)) = 0)
    (hU0_sub : R.filter (fun z => (N.filter (G.Adj z)).card = 0) ⊆ R \ A)
    (hdlo : 10 ≤ N.card) (hdhi : N.card ≤ 18) :
    let U₀ := R.filter (fun z => (N.filter (G.Adj z)).card = 0)
    let r := 19 - N.card
    (U₀.card = 0 ∧ (R \ A).card ≤ r4Pred19 m r) ∨
    (U₀.card ≤ 3 ∧ 2 ≤ r ∧ (R \ A).card ≤ 1 + r4Pred19 m (r - 1)) ∨
    (U₀.card ≤ 34 ∧ 3 ≤ r ∧ (R \ A).card ≤ 2 + r4Pred19 m (r - 2)) := by
  let U₀ := R.filter (fun z => (N.filter (G.Adj z)).card = 0)
  let r := 19 - N.card
  change (U₀.card = 0 ∧ (R \ A).card ≤ r4Pred19 m r) ∨
    (U₀.card ≤ 3 ∧ 2 ≤ r ∧ (R \ A).card ≤ 1 + r4Pred19 m (r - 1)) ∨
    (U₀.card ≤ 34 ∧ 3 ≤ r ∧ (R \ A).card ≤ 2 + r4Pred19 m (r - 2))
  -- Every z ∈ R \ A has N(z) ∩ N independent
  have hRA_ind : ∀ z ∈ R \ A, ∀ x ∈ N, ∀ y ∈ N, G.Adj z x → G.Adj z y → ¬ G.Adj x y := by
    intro z hz x hx y hy hzx hzy hxy
    have h0 := hA_zero z hz
    have hmem_x : x ∈ N.filter (G.Adj z) := mem_filter.mpr ⟨hx, hzx⟩
    have hmem_y : y ∈ (N.filter (G.Adj z)).filter (G.Adj x) :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨hy, hzy⟩, hxy⟩
    have hpos : 0 < ((N.filter (G.Adj z)).filter (G.Adj x)).card := card_pos.mpr ⟨y, hmem_y⟩
    have hle : ((N.filter (G.Adj z)).filter (G.Adj x)).card ≤ twiceEdges G (N.filter (G.Adj z)) := by
      dsimp only [twiceEdges]
      exact Finset.single_le_sum (f := fun u => ((N.filter (G.Adj z)).filter (G.Adj u)).card)
        (fun _ _ => Nat.zero_le _) hmem_x
    omega
  have hU₀_noEdge : ∀ a ∈ N, ∀ b ∈ U₀, ¬ G.Adj a b := by
    intro a ha b hb hab
    have h0 := (mem_filter.mp hb).2
    have hpos := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hab.symm⟩⟩
    omega
  have hU₀_no_tri : ∀ T ⊆ U₀, NoTriangle G T → T.card ≤ r - 1 := by
    intro T hTsub hTtri
    have hNTdisj : Disjoint N T := Disjoint.mono_right (hTsub.trans (filter_subset _ _)) hNR
    have hUnionTri : NoTriangle G (N ∪ T) := by
      intro a ha b hb c hc ⟨hab, hac, hbc⟩
      rcases mem_union.mp ha with ha | ha <;>
        rcases mem_union.mp hb with hb | hb <;>
        rcases mem_union.mp hc with hc | hc
      · exact hN a ha b hb c hc ⟨hab, hac, hbc⟩
      · exact hU₀_noEdge a ha c (hTsub hc) hac
      · exact hU₀_noEdge a ha b (hTsub hb) hab
      · exact hU₀_noEdge a ha b (hTsub hb) hab
      · exact hU₀_noEdge b hb a (hTsub ha) hab.symm
      · exact hU₀_noEdge b hb a (hTsub ha) hab.symm
      · exact hU₀_noEdge c hc a (hTsub ha) hac.symm
      · exact hTtri a ha b hb c hc ⟨hab, hac, hbc⟩
    have hle := card_triangle_free_le halpha hUnionTri
    rw [card_union_of_disjoint hNTdisj] at hle
    omega
  let Inds := U₀.powerset.filter (fun I => ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
  have hIndsNe : Inds.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
  obtain ⟨I₁, hI₁mem, hI₁max⟩ := exists_max_image Inds Finset.card hIndsNe
  have hI₁sub : I₁ ⊆ U₀ := mem_powerset.mp (mem_filter.mp hI₁mem).1
  have hI₁ind : ∀ a ∈ I₁, ∀ b ∈ I₁, ¬ G.Adj a b := (mem_filter.mp hI₁mem).2
  have hI₁subRA : I₁ ⊆ R \ A := hI₁sub.trans hU0_sub
  have hNoBig1 : ∀ J ⊆ U₀, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ I₁.card := fun J hJ hJind =>
    hI₁max J (mem_filter.mpr ⟨mem_powerset.mpr hJ, hJind⟩)
  -- Key joint theorem: for ANY independent I₂ ⊆ (R \ A) \ I₁, N ∪ (I₁ ∪ I₂) is triangle-free!
  have hNoBig_RA : ∀ I₂ ⊆ (R \ A) \ I₁, (∀ a ∈ I₂, ∀ b ∈ I₂, ¬ G.Adj a b) →
      I₁.card + I₂.card ≤ r - 1 := by
    intro I₂ hI₂sub hI₂ind
    have hI₂RA : I₂ ⊆ R \ A := hI₂sub.trans sdiff_subset
    have hDisj12 : Disjoint I₁ I₂ := Disjoint.mono_right hI₂sub disjoint_sdiff_self_right
    have hDisjN12 : Disjoint N (I₁ ∪ I₂) :=
      Disjoint.mono_right ((union_subset hI₁subRA hI₂RA).trans sdiff_subset) hNR
    have hTri : NoTriangle G (N ∪ (I₁ ∪ I₂)) := by
      intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
      rcases mem_union.mp hx with hx | hx <;>
        rcases mem_union.mp hy with hy | hy <;>
        rcases mem_union.mp hz with hz | hz
      · exact hN x hx y hy z hz ⟨hxy, hxz, hyz⟩
      · rcases mem_union.mp hz with hz | hz
        · exact hU₀_noEdge x hx z (hI₁sub hz) hxz
        · exact hRA_ind z (hI₂RA hz) x hx y hy hxz.symm hyz.symm hxy
      · rcases mem_union.mp hy with hy | hy
        · exact hU₀_noEdge x hx y (hI₁sub hy) hxy
        · exact hRA_ind y (hI₂RA hy) x hx z hz hxy.symm hyz hxz
      · rcases mem_union.mp hy with hy | hy <;> rcases mem_union.mp hz with hz | hz
        · exact hU₀_noEdge x hx y (hI₁sub hy) hxy
        · exact hU₀_noEdge x hx y (hI₁sub hy) hxy
        · exact hU₀_noEdge x hx z (hI₁sub hz) hxz
        · exact hI₂ind y hy z hz hyz
      · rcases mem_union.mp hx with hx | hx
        · exact hU₀_noEdge y hy x (hI₁sub hx) hxy.symm
        · exact hRA_ind x (hI₂RA hx) y hy z hz hxy hxz hyz
      · rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hz with hz | hz
        · exact hU₀_noEdge y hy x (hI₁sub hx) hxy.symm
        · exact hU₀_noEdge y hy x (hI₁sub hx) hxy.symm
        · exact hU₀_noEdge y hy z (hI₁sub hz) hyz
        · exact hI₂ind x hx z hz hxz
      · rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact hU₀_noEdge z hz x (hI₁sub hx) hxz.symm
        · exact hU₀_noEdge z hz x (hI₁sub hx) hxz.symm
        · exact hU₀_noEdge z hz y (hI₁sub hy) hyz.symm
        · exact hI₂ind x hx y hy hxy
      · rcases mem_union.mp hx with hx | hx <;>
          rcases mem_union.mp hy with hy | hy <;>
          rcases mem_union.mp hz with hz | hz
        · exact hI₁ind x hx y hy hxy
        · exact hI₁ind x hx y hy hxy
        · exact hI₁ind x hx z hz hxz
        · exact hI₂ind y hy z hz hyz
        · exact hI₁ind y hy z hz hyz
        · exact hI₂ind x hx z hz hxz
        · exact hI₂ind x hx y hy hxy
        · exact hI₂ind x hx y hy hxy
    have hle := card_triangle_free_le halpha hTri
    rw [card_union_of_disjoint hDisjN12, card_union_of_disjoint hDisj12] at hle
    omega
  have hI₁lt : I₁.card < r := by
    have := hNoBig_RA ∅ (empty_subset _) (by simp); omega
  have hR1 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 1) → S.card < 1 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_1 G S hge; have := h J hJ hJi; omega
  have hR2 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 2) → S.card < 4 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_2 hG S hge; have := h J hJ hJi; omega
  have hR3 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 3) → S.card < 9 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_3 hG S hge; have := h J hJ hJi; omega
  have hR4 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 4) → S.card < 18 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_4 hG S hge; have := h J hJ hJi; omega
  have hR5 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 5) → S.card < 31 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_5_31 hG S hge; have := h J hJ hJi; omega
  have hR6 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 6) → S.card < 50 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_6_50 hG S hge; have := h J hJ hJi; omega
  have hR7 : ∀ S : Finset (Fin m), (∀ J ⊆ S, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < 7) → S.card < 75 := by
    intro S h; by_contra! hge; obtain ⟨J, hJ, hJc, hJi⟩ := ramsey_4_7_75 hG S hge; have := h J hJ hJi; omega
  have hRA_bound : (R \ A).card ≤ I₁.card + r4Pred19 m (r - I₁.card) := by
    have hsplit := card_sdiff_add_card_eq_card hI₁subRA
    have hk_le : r - I₁.card ≤ 9 := by omega
    have hrest_le : ((R \ A) \ I₁).card ≤ r4Pred19 m (r - I₁.card) := by
      have hcard_univ : ((R \ A) \ I₁).card ≤ m := by
        simpa [Fintype.card_fin] using card_le_univ ((R \ A) \ I₁)
      generalize hk_eq : r - I₁.card = kk at hk_le ⊢
      have hno : ∀ J ⊆ (R \ A) \ I₁, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card < kk := fun J hJ hJi => by
        have := hNoBig_RA J hJ hJi; omega
      interval_cases kk
      · omega
      · have := hR1 _ hno; simp only [r4Pred19]; omega
      · have := hR2 _ hno; simp only [r4Pred19]; omega
      · have := hR3 _ hno; simp only [r4Pred19]; omega
      · have := hR4 _ hno; simp only [r4Pred19]; omega
      · have := hR5 _ hno; simp only [r4Pred19]; omega
      · have := hR6 _ hno; simp only [r4Pred19]; omega
      · have := hR7 _ hno; simp only [r4Pred19]; omega
      · simp only [r4Pred19]; exact hcard_univ
      · simp only [r4Pred19]; exact hcard_univ
    omega
  have hU0_le_RA : U₀.card ≤ (R \ A).card := card_le_card hU0_sub
  by_cases ha0 : I₁.card = 0
  · left
    have h0 : U₀.card = 0 := by
      have := hR1 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
    rw [ha0] at hRA_bound
    exact ⟨h0, by simpa using hRA_bound⟩
  · by_cases ha1 : I₁.card = 1
    · right; left
      have h3 : U₀.card ≤ 3 := by
        have := hR2 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
      rw [ha1] at hRA_bound hI₁lt
      exact ⟨h3, by omega, hRA_bound⟩
    · right; right
      have hU34 : U₀.card ≤ 34 := by
        by_cases ha2 : I₁.card = 2
        · have := hR3 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
        · by_cases ha3 : I₁.card = 3
          · have := hR4 U₀ (fun J hJ hJi => by have := hNoBig1 J hJ hJi; omega); omega
          · -- 4 ≤ I₁.card < r ≤ 9 => r - I₁.card ≤ 5 => (R \ A).card ≤ I₁.card + r4Pred19 m (r - I₁.card) ≤ 34!
            have hr9 : r ≤ 9 := by omega
            have ha_lo : 4 ≤ I₁.card := by omega
            have ha_hi : I₁.card ≤ 8 := by omega
            generalize hreq : r = rr at hr9 hI₁lt hRA_bound
            generalize haeq : I₁.card = aa at ha_lo ha_hi hI₁lt hRA_bound
            interval_cases rr <;> interval_cases aa <;> simp only [r4Pred19] at hRA_bound <;> omega
      have hRA2 : (R \ A).card ≤ 2 + r4Pred19 m (r - 2) := by
        have hr9 : r ≤ 9 := by omega
        have ha_lo : 2 ≤ I₁.card := by omega
        have ha_hi : I₁.card ≤ 8 := by omega
        generalize hreq : r = rr at hr9 hI₁lt hRA_bound ⊢
        generalize haeq : I₁.card = aa at ha_lo ha_hi hI₁lt hRA_bound
        interval_cases rr <;> interval_cases aa <;> simp only [r4Pred19] at hRA_bound ⊢ <;> omega
      exact ⟨hU34, by omega, hRA2⟩

private lemma local_count_arith108_lo {m d T S aCard bCard u0 u1 pos sumA sumRA : ℕ}
    (hm : 108 ≤ m) (hd10 : 10 ≤ d) (hd13 : d ≤ 13)
    (hMantelT : 2 * T ≤ d * d) (hEvenT : Even T)
    (hcross : sumA + sumRA + T ≤ 17 * d)
    (hJoint : (u0 = 0 ∧ pos + u0 ≤ r4Pred19 m (19 - d)) ∨
              (u0 ≤ 3 ∧ pos + u0 ≤ 1 + r4Pred19 m (18 - d)) ∨
              (u0 ≤ 34 ∧ pos + u0 ≤ 2 + r4Pred19 m (17 - d)))
    (hSwap : 2 * bCard + u1 ≤ d * (19 - d))
    (hBA : bCard ≤ aCard)
    (hA_charge : 3 * aCard ≤ sumA + bCard)
    (hPosCard : pos + aCard + u0 = m - 1 - d)
    (hPosCharge : 2 * pos ≤ sumRA + u1)
    (hPos1 : pos ≤ sumRA)
    (hA2 : 2 * aCard ≤ sumA) :
    T ≤ 72 ∧
      (2 * S + 36 * (aCard - bCard) ≤ 4 * bCard + 15 * (sumA - 2 * bCard) →
       30 * T + 2 * S + 40 * d ≤ 2887) := by
  obtain ⟨qT, hqT⟩ := hEvenT
  have hT : T ≤ 72 := by
    interval_cases d
    · omega
    · omega
    · omega
    · rcases hJoint with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [r4Pred19] at h2 <;> omega
  refine ⟨hT, fun hlo => ?_⟩
  interval_cases d <;> rcases hJoint with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    simp only [r4Pred19] at h2 <;> omega

private lemma local_count_arith108_hi {m d T S aCard bCard u0 u1 pos sumA sumRA : ℕ}
    (hm : 108 ≤ m) (hd14 : 14 ≤ d) (hd18 : d ≤ 18)
    (hMantelT : 2 * T ≤ d * d) (hEvenT : Even T)
    (hcross : sumA + sumRA + T ≤ 17 * d)
    (hJoint : (u0 = 0 ∧ pos + u0 ≤ r4Pred19 m (19 - d)) ∨
              (u0 ≤ 3 ∧ 2 ≤ 19 - d ∧ pos + u0 ≤ 1 + r4Pred19 m (18 - d)) ∨
              (u0 ≤ 34 ∧ 3 ≤ 19 - d ∧ pos + u0 ≤ 2 + r4Pred19 m (17 - d)))
    (hSwap : 2 * bCard + u1 ≤ d * (19 - d))
    (hBA : bCard ≤ aCard)
    (hA_charge : 3 * aCard ≤ sumA + bCard)
    (hPosCard : pos + aCard + u0 = m - 1 - d)
    (hPosCharge : 2 * pos ≤ sumRA + u1)
    (hPos1 : pos ≤ sumRA)
    (hA2 : 2 * aCard ≤ sumA) :
    T ≤ 48 ∧
      (2 * S + 31 * (aCard - bCard) ≤ 4 * bCard + 13 * (sumA - 2 * bCard) →
       30 * T + 2 * S + 40 * d ≤ 2887) := by
  obtain ⟨qT, hqT⟩ := hEvenT
  have hT : T ≤ 48 := by
    interval_cases d <;> rcases hJoint with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      simp only [r4Pred19] at * <;> omega
  refine ⟨hT, fun hhi => ?_⟩
  interval_cases d <;> rcases hJoint with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
    simp only [r4Pred19] at * <;> omega

private lemma local_count108 {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 108 ≤ m)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 18)
    (halpha : AllHaveTriangle G) (w : Fin m) :
    let N := univ.filter (G.Adj w)
    let T := twiceEdges G N
    let S := ∑ z ∈ (univ.erase w) \ N, twiceEdges G (N.filter (G.Adj z))
    30 * T + 2 * S + 40 * N.card ≤ 2887 := by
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
  change 30 * T + 2 * S + 40 * d ≤ 2887
  change (2 * T ≤ d * d) ∧ Even T ∧ (S = ∑ z ∈ A, E z) ∧ Even S ∧
    ((∑ z ∈ R, kz z) + T ≤ 17 * d) ∧ (∀ z ∈ A, 2 ≤ kz z) ∧
    (∀ z ∈ R, 2 * E z ≤ kz z * kz z) ∧ (∀ z ∈ R, E z ≤ T) ∧
    (∀ z ∈ R, Even (E z)) ∧ _ at hsetup
  obtain ⟨hMantelT, hEvenT, hS, _, hcross, hmin, hMantelE, hEt, hEvenE, _⟩ := hsetup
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
  · have hN : NoTriangle G N :=
      no_tri_of_adj_cliqueFree4 hG w (fun x hx => (mem_filter.mp hx).2)
    let B := A.filter (fun z => kz z = 2)
    let U₁ := (R \ A).filter (fun z => kz z = 1)
    let U₀ := R.filter (fun z => kz z = 0)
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
    have hDisjAU₀ : Disjoint A U₀ := by
      rw [Finset.disjoint_left]
      intro z hzA hzU
      have h2 := hmin z hzA
      have h0 := (mem_filter.mp hzU).2
      omega
    have hU0_sub : U₀ ⊆ R \ A := fun z hz =>
      mem_sdiff.mpr ⟨(mem_filter.mp hz).1, fun ha => (Finset.disjoint_left.mp hDisjAU₀) ha hz⟩
    have hA_zero : ∀ z ∈ R \ A, twiceEdges G (N.filter (G.Adj z)) = 0 := fun z hz => by
      have hzR := (mem_sdiff.mp hz).1
      have hzNotA := (mem_sdiff.mp hz).2
      by_contra hne
      exact hzNotA (mem_filter.mpr ⟨hzR, Nat.pos_of_ne_zero hne⟩)
    have hJoint_raw :=
      joint_u0_ra_le_19 hG halpha hN (R := R) (A := A) disjoint_sdiff_self_right (filter_subset _ _)
        hA_zero hU0_sub (by omega) hd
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
    have hRA_eq : (R \ A).card = (R \ (A ∪ U₀)).card + U₀.card := by
      have h1 := card_sdiff_add_card_eq_card (filter_subset (fun z => 0 < E z) R)
      change (R \ A).card + A.card = R.card at h1
      omega
    have hJoint : (U₀.card = 0 ∧ (R \ (A ∪ U₀)).card + U₀.card ≤ r4Pred19 m (19 - d)) ∨
        (U₀.card ≤ 3 ∧ 2 ≤ 19 - d ∧ (R \ (A ∪ U₀)).card + U₀.card ≤ 1 + r4Pred19 m (18 - d)) ∨
        (U₀.card ≤ 34 ∧ 3 ≤ 19 - d ∧ (R \ (A ∪ U₀)).card + U₀.card ≤ 2 + r4Pred19 m (17 - d)) := by
      have h18 : 19 - d - 1 = 18 - d := by omega
      have h17 : 19 - d - 2 = 17 - d := by omega
      dsimp only at hJoint_raw
      rw [hRA_eq, h18, h17] at hJoint_raw
      exact hJoint_raw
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
    by_cases hd13 : d ≤ 13
    · have hJointLo : (U₀.card = 0 ∧ (R \ (A ∪ U₀)).card + U₀.card ≤ r4Pred19 m (19 - d)) ∨
          (U₀.card ≤ 3 ∧ (R \ (A ∪ U₀)).card + U₀.card ≤ 1 + r4Pred19 m (18 - d)) ∨
          (U₀.card ≤ 34 ∧ (R \ (A ∪ U₀)).card + U₀.card ≤ 2 + r4Pred19 m (17 - d)) := by
        rcases hJoint with h | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
      have harith := local_count_arith108_lo hm (by omega) hd13 hMantelT hEvenT (by omega)
        hJointLo hSwap hBA hA_charge hPosCard hPosCharge hPos1 hA2 (S := S)
      have hT72 := harith.1
      have hpt : ∀ z ∈ A \ B, 2 * E z + 36 ≤ 15 * kz z := fun z hz => by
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
          _ ≤ 15 * ∑ z ∈ A \ B, kz z := by rw [mul_sum]; exact sum_le_sum hpt
      rw [hCardAB, hKAB] at hsumG
      exact harith.2 (by omega)
    · have harith := local_count_arith108_hi hm (by omega) hd hMantelT hEvenT (by omega)
        hJoint hSwap hBA hA_charge hPosCard hPosCharge hPos1 hA2 (S := S)
      have hT48 := harith.1
      have hpt : ∀ z ∈ A \ B, 2 * E z + 31 ≤ 13 * kz z := fun z hz => by
        have hzR := (mem_filter.mp (mem_sdiff.mp hz).1).1
        have hmE := hMantelE z hzR
        obtain ⟨qE, hqE⟩ := hEvenE z hzR
        have hlo := hminAB z hz
        have hle := hEt z hzR
        by_cases hsmall : kz z ≤ 10
        · interval_cases kz z <;> omega
        · omega
      have hsumG : 2 * (∑ z ∈ A \ B, E z) + 31 * (A \ B).card ≤ 13 * ∑ z ∈ A \ B, kz z := by
        calc 2 * (∑ z ∈ A \ B, E z) + 31 * (A \ B).card
            = ∑ z ∈ A \ B, (2 * E z + 31) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm (A \ B).card 31]
          _ ≤ 13 * ∑ z ∈ A \ B, kz z := by rw [mul_sum]; exact sum_le_sum hpt
      rw [hCardAB, hKAB] at hsumG
      exact harith.2 (by omega)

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

/-- Unconditional impossibility of any pure-triangle `K_4`-free counterexample on `m ≥ 108`
vertices at `H(m) = 19` (closes BOTH `m = 108` and `m = 109` simultaneously!). -/
private lemma threshold_bound108 {m : ℕ} {G : SimpleGraph (Fin m)} (hm : 108 ≤ m)
    (hG : G.CliqueFree 4) (hdegree : ∀ v, (univ.filter (G.Adj v)).card ≤ 18)
    (halpha : AllHaveTriangle G)
    (hcount : ∀ m0 t0, 3 ≤ m0 → m0 ≤ m →
      (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
      t0 * m.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hT := sum_link_ordered_edges_eq_six_tri G
  have hS := sum_twoS_lower_r4 hG
  have hUpper : (∑ w : Fin m, (30 * twiceEdges G (univ.filter (G.Adj w)) +
      2 * (∑ z ∈ (univ.erase w) \ univ.filter (G.Adj w),
        twiceEdges G ((univ.filter (G.Adj w)).filter (G.Adj z))) +
      40 * (univ.filter (G.Adj w)).card)) ≤ 2887 * m := by
    calc _ ≤ ∑ _w : Fin m, (2887 : ℕ) := sum_le_sum fun w _ => local_count108 hm hG hdegree halpha w
      _ = 2887 * m := by simp [mul_comm]
  simp_rw [sum_add_distrib, ← mul_sum] at hUpper
  dsimp only [twiceEdges] at hUpper
  dsimp only at hT hS
  have htri_le : 276 * (G.cliqueFinset 3).card ≤ 2887 * m := by omega
  have hk := hcount 37 43 (by omega) (by omega) (fun t ht => by omega)
  have h37 : (37 : ℕ).choose 3 = 7770 := by decide
  rw [h37] at hk
  have hmul : 46 * 43 * (6 * m.choose 3) ≤ 7770 * (276 * (G.cliqueFinset 3).card) := by linarith
  rw [six_mul_choose_three m] at hmul
  have hstep : m * (46 * 43 * (m - 1) * (m - 2)) ≤ m * (7770 * 2887) := by nlinarith
  have hcut := Nat.le_of_mul_le_mul_left hstep (by omega)
  have hlow : 46 * 43 * 107 * 106 ≤ 46 * 43 * (m - 1) * (m - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left (46 * 43) (by omega)) (by omega)
  omega

end Joint19

end

open Finset SimpleGraph
open scoped Classical

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H 106 = 19` (single order `n = 106`). -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 106)),
    Erdos151.H 106 = 19 →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 19) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin 106), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H 105 = 19 → ∀ v, ¬ ∃ R : SimpleGraph (Fin 106), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ 106 → (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
      t0 * (106 : ℕ).choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    cliqueTransversalNumber G ≤ 106 - 19

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H 107 = 19` (single order `n = 107`). -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 107)),
    Erdos151.H 107 = 19 →
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 19) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin 107), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H 106 = 19 → ∀ v, ¬ ∃ R : SimpleGraph (Fin 107), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ 107 → (∀ t, 20 * m0 ≤ 27 * 18 + 6 * t → t0 ≤ t) →
      t0 * (107 : ℕ).choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    cliqueTransversalNumber G ≤ 107 - 19

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro h106 h107 n hEq19 hlo hhi G h4 hdeg hcod hcovered hfolk htau2 hkns
  by_cases hn108 : n = 108
  · by_contra hfail
    have halpha : Joint19.AllHaveTriangle G := by
      intro U hU
      by_contra hfree
      push Not at hfree
      have htr := Joint19.transversal_of_free U
        (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => hfree a ha b hb c hc hab hac hbc)
        (fun a _ b _ hab => hcovered a b hab)
      rw [hU] at htr
      exact hfail htr
    have hdeg18 : ∀ v, (univ.filter (G.Adj v)).card ≤ 18 := fun v => by
      have := hdeg v; omega
    exact Joint19.threshold_bound108 (by omega) h4 hdeg18 halpha hkns
  · by_cases hn106 : n = 106
    · subst hn106
      exact h106 G hEq19 h4 hdeg hcod hcovered hfolk (fun h => htau2 h) hkns
    · have hn107 : n = 107 := by omega
      subst hn107
      exact h107 G hEq19 h4 hdeg hcod hcovered hfolk (fun h => htau2 h) hkns

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
