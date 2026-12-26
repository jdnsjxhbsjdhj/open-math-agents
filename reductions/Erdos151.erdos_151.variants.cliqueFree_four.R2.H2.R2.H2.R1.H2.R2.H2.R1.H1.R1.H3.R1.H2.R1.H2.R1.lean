import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős 151, Four-Clique-Free Variant: Universal Parametric Pure-Triangle Bound for All `H(n) ≥ 20`

Strengthens the entire infinite pure-triangle branch `20 ≤ Erdos151.H n`
(`...R1.H1.R1.H3.R1.H2.R1.H2`) simultaneously and eliminates all `n ≥ 132` at `H(n) = 20`:

1. **Universal vertex-link triangle cap (`6 * t + 2 * n^2 ≤ n * (H^2 + 1)`)**:
   For any pure-triangle `K_4`-free counterexample `G` on `n` vertices at threshold `H = Erdos151.H n`
   and any vertex `w` of degree `d < H` (`r = H - d ≥ 1`):
   - `zero_nbr_bipartite_le`: taking nested maximal independent sets `I₁ ⊆ U₀` (`|I₁| = a`) and
     `I₂ ⊆ U₀ \ I₁` (`|I₂| = b`, `a + b ≤ r - 1`), neighborhood triangle-freeness gives
     `|U₀| ≤ a * r` and `|U₀| ≤ a + (r - 1 - a) * (r - 1)`, whose exact linear combination cancels
     `a` identically to yield `2 * |U₀| ≤ r * (r - 1)`.
   - `two_and_single_neighbor_swap`: `2 * |B| + |U₁| ≤ d * r` (hence `|U₁| ≤ d * r`).
   - Combining with `∑_{z ∈ R} kz(z) + T(w) ≤ (H - 2) * d` and `2 * |R \ U₀| ≤ ∑_{z ∈ R} kz(z) + |U₁|`,
     all `d^2` and `H * d` terms cancel identically to give `T(w) + 2 * n ≤ H^2 + 1`, and summing
     over `w` yields `6 * t + 2 * n^2 ≤ n * (H^2 + 1)`.
   - Plugging into KNS `27/7/6` at `m₀ = 2 * H` gives the explicit subtraction-free polynomial bound
     `(13 * H + 27) * (n - 1) * (n - 2) + (2 * H) * (2 * H - 1) * (2 * H - 2) * (2 * n) ≤ (2 * H) * (2 * H - 1) * (2 * H - 2) * (H^2 + 1)`,
     strictly improving Full-Link Peeling for every `H ≥ 21` (shrinking the asymptotic upper bound
     from `0.500 H^2` down to `~0.3816 H^2`).

2. **Closure of all `n ≥ 132` at `H(n) = 20`**:
   Combining `two_and_single_neighbor_swap`, `zero_nbr_bipartite_le`, and the binomial Ramsey bound
   `R(4, r) ≤ r * (r + 1) * (r + 2) / 6` forces `T(w) ≤ 80` for every vertex `w` whenever `n ≥ 132`,
   contradicting KNS `27/7/6` at `m₀ = 39, t₀ = 45` (`45 * 131 * 130 = 766,350 > 731,120 = C(39, 3) * 80`).
   This cuts `H(n) = 20` from `n ≤ 148` down to `n ≤ 131` (17 additional orders closed).
-/

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

section

open Finset SimpleGraph
open scoped BigOperators Classical

namespace ParametricGe20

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

private abbrev NoTriangle {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)

private abbrev AllHaveTriangle {m : ℕ} (h : ℕ) (G : SimpleGraph (Fin m)) : Prop :=
  ∀ U : Finset (Fin m), U.card = h →
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c

private noncomputable abbrev twiceEdges {m : ℕ} (G : SimpleGraph (Fin m)) (S : Finset (Fin m)) : ℕ :=
  ∑ x ∈ S, (S.filter (G.Adj x)).card

private lemma card_triangle_free_le {m h : ℕ} {G : SimpleGraph (Fin m)}
    {U : Finset (Fin m)} (halpha : AllHaveTriangle h G) (hU : NoTriangle G U) : U.card ≤ h - 1 := by
  by_contra! hlt
  have hge : h ≤ U.card := by omega
  obtain ⟨V, hVU, hV⟩ := le_card_iff_exists_subset_card.mp hge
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

/-- Simultaneous two-neighbor + single-neighbor swap (parametric in `h`). -/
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

private lemma count_two_and_single_rows {m h : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle h G)
    {N B U₁ : Finset (Fin m)} (hN : NoTriangle G N)
    (hNB : Disjoint N B) (hNU₁ : Disjoint N U₁) (hBU₁ : Disjoint B U₁)
    (hB : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)))
    (hU₁ : ∀ z ∈ U₁, (N.filter (G.Adj z)).card = 1) :
    2 * B.card + U₁.card ≤ N.card * (h - N.card) := by
  have hrow : ∀ p ∈ N, ((B ∪ U₁).filter (G.Adj p)).card ≤ h - N.card := by
    intro p hp
    have hle := card_triangle_free_le halpha (two_and_single_neighbor_swap hG hN hB hU₁ p hp)
    have hdisj : Disjoint (N.erase p) ((B ∪ U₁).filter (G.Adj p)) :=
      Disjoint.mono (erase_subset _ _) (filter_subset _ _) (disjoint_union_right.mpr ⟨hNB, hNU₁⟩)
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hp] at hle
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
          by_cases hadj : G.Adj p z
          · simp [hadj, hadj.symm]
          · simp [hadj, show ¬ G.Adj z p from fun hzp => hadj hzp.symm]))
    _ ≤ N.card * (h - N.card) := by
        simpa only [sum_const, smul_eq_mul] using sum_le_sum hrow

/-- Universal zero-neighbor outsider bound `2 * |U₀| ≤ (h - d) * (h - d - 1)` for arbitrary `h`
and `d < h`, via nested maximal independent sets `I₁ ⊆ U₀`, `I₂ ⊆ U₀ \ I₁`. -/
private lemma zero_nbr_bipartite_le {m h : ℕ} {G : SimpleGraph (Fin m)}
    (hG : G.CliqueFree 4) (halpha : AllHaveTriangle h G)
    {N R : Finset (Fin m)} (hN : NoTriangle G N) (hNR : Disjoint N R)
    (hdlt : N.card < h) :
    2 * (R.filter (fun z => (N.filter (G.Adj z)).card = 0)).card ≤
      (h - N.card) * (h - N.card - 1) := by
  let U₀ := R.filter (fun z => (N.filter (G.Adj z)).card = 0)
  let r := h - N.card
  change 2 * U₀.card ≤ r * (r - 1)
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
  by_cases hr1 : r ≤ 1
  · have hU0_empty : U₀ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hsing := hU₀_no_tri {v} (singleton_subset_iff.mpr hv) (by
        intro a ha b hb c hc ⟨hab, _, _⟩
        rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab
        exact G.irrefl hab)
      simp at hsing
      omega
    simp [hU0_empty]
  · have hr2 : 2 ≤ r := by omega
    let Inds1 := U₀.powerset.filter (fun I => ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
    have hInds1Ne : Inds1.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
    obtain ⟨I₁, hI₁mem, hI₁max⟩ := exists_max_image Inds1 Finset.card hInds1Ne
    have hI₁sub : I₁ ⊆ U₀ := mem_powerset.mp (mem_filter.mp hI₁mem).1
    have hI₁ind : ∀ a ∈ I₁, ∀ b ∈ I₁, ¬ G.Adj a b := (mem_filter.mp hI₁mem).2
    have hI₁dom : ∀ u ∈ U₀ \ I₁, ∃ x ∈ I₁, G.Adj x u := by
      intro u hu
      obtain ⟨huU, huNot⟩ := mem_sdiff.mp hu
      by_contra hnone
      push Not at hnone
      have hmem : insert u I₁ ∈ Inds1 := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset huU hI₁sub), ?_⟩
        intro a ha b hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _
        · exact fun h => hnone b hb' h.symm
        · exact hnone a ha'
        · exact hI₁ind a ha' b hb'
      have hle := hI₁max (insert u I₁) hmem
      rw [card_insert_of_notMem huNot] at hle
      omega
    let W := U₀ \ I₁
    let Inds2 := W.powerset.filter (fun I => ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
    have hInds2Ne : Inds2.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp⟩⟩
    obtain ⟨I₂, hI₂mem, hI₂max⟩ := exists_max_image Inds2 Finset.card hInds2Ne
    have hI₂sub : I₂ ⊆ W := mem_powerset.mp (mem_filter.mp hI₂mem).1
    have hI₂ind : ∀ a ∈ I₂, ∀ b ∈ I₂, ¬ G.Adj a b := (mem_filter.mp hI₂mem).2
    have hI₂dom : ∀ v ∈ W \ I₂, ∃ y ∈ I₂, G.Adj y v := by
      intro v hv
      obtain ⟨hvW, hvNot⟩ := mem_sdiff.mp hv
      by_contra hnone
      push Not at hnone
      have hmem : insert v I₂ ∈ Inds2 := by
        refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvW hI₂sub), ?_⟩
        intro a ha b hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact G.loopless.irrefl _
        · exact fun h => hnone b hb' h.symm
        · exact hnone a ha'
        · exact hI₂ind a ha' b hb'
      have hle := hI₂max (insert v I₂) hmem
      rw [card_insert_of_notMem hvNot] at hle
      omega
    have hab : I₁.card + I₂.card ≤ r - 1 := by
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
    have hNb_U0 : ∀ x : Fin m, (U₀.filter (G.Adj x)).card ≤ r - 1 := fun x =>
      hU₀_no_tri _ (filter_subset _ _) (no_tri_of_adj_cliqueFree4 hG x (fun v hv => (mem_filter.mp hv).2))
    -- Bound 1: U₀.card ≤ I₁.card * r
    have hB1 : U₀.card ≤ I₁.card * r := by
      have hcov : W ⊆ I₁.biUnion (fun x => U₀.filter (G.Adj x)) := by
        intro u hu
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
    -- Bound 2: W.card ≤ I₂.card * (r - 1), since each y ∈ I₂ has ≥ 1 neighbor in I₁
    have hB2 : U₀.card ≤ I₁.card + I₂.card * (r - 1) := by
      have hcov : W \ I₂ ⊆ I₂.biUnion (fun y => W.filter (G.Adj y)) := by
        intro v hv
        obtain ⟨y, hy, hyv⟩ := hI₂dom v hv
        exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨(mem_sdiff.mp hv).1, hyv⟩⟩
      have hNb_W : ∀ y ∈ I₂, (W.filter (G.Adj y)).card ≤ r - 2 := by
        intro y hy
        obtain ⟨x, hx, hxy⟩ := hI₁dom y (hI₂sub hy)
        have hxU : x ∈ U₀.filter (G.Adj y) := mem_filter.mpr ⟨hI₁sub hx, hxy.symm⟩
        have hxNotW : x ∉ W.filter (G.Adj y) := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hx
        have hsub : W.filter (G.Adj y) ⊆ (U₀.filter (G.Adj y)).erase x := by
          intro v hv
          obtain ⟨hvW, hyv⟩ := mem_filter.mp hv
          exact mem_erase.mpr ⟨fun h => hxNotW (h ▸ hv), mem_filter.mpr ⟨(mem_sdiff.mp hvW).1, hyv⟩⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hxU] at h1
        have h2 := hNb_U0 y
        omega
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
    -- Exact algebraic cancellation of I₁.card: (r - 2) * hB1 + r * hB2 => 2 * U₀.card ≤ r * (r - 1)
    have hI2_le : I₂.card * (r - 1) ≤ (r - 1 - I₁.card) * (r - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hB2' : U₀.card ≤ I₁.card + (r - 1 - I₁.card) * (r - 1) := hB2.trans (Nat.add_le_add_left hI2_le _)
    have hlin : (r - 2) * U₀.card + r * U₀.card ≤
        (r - 2) * (I₁.card * r) + r * (I₁.card + (r - 1 - I₁.card) * (r - 1)) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hB1) (Nat.mul_le_mul_left _ hB2')
    have hcomb : (r - 1) * (2 * U₀.card) ≤ (r - 1) * (r * (r - 1)) := by
      have ha_le : I₁.card ≤ r - 1 := by omega
      zify [hr2, ha_le, show 1 ≤ r by omega] at hlin ⊢
      nlinarith
    exact Nat.le_of_mul_le_mul_left hcomb (by omega)

/-- Binomial Ramsey bound `R(3, r) ≤ r * (r + 1) / 2` for triangle-free induced subgraphs. -/
private lemma ramsey_3_binom {m : ℕ} {G : SimpleGraph (Fin m)} :
    ∀ (r : ℕ) (S : Finset (Fin m)), NoTriangle G S → r * (r + 1) / 2 ≤ S.card →
      ∃ I ⊆ S, I.card = r ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  intro r
  induction r with
  | zero =>
    intro S _ _
    exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ r ih =>
    intro S h3 hS
    have hstep : (r + 1) * (r + 1 + 1) / 2 = (r + 1) + r * (r + 1) / 2 := by
      have h1 : (r + 1) * (r + 1 + 1) = 2 * (r + 1) + r * (r + 1) := by ring
      rw [h1, Nat.mul_add_div (by omega)]
    have hpos : 0 < S.card := by omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    let N := (S.erase v).filter (G.Adj v)
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hNM : N.card + M.card = S.card - 1 := by
      rw [card_filter_add_not, card_erase_of_mem hv]
    by_cases hN : r + 1 ≤ N.card
    · obtain ⟨I, hIN, hIc⟩ := exists_subset_card_eq hN
      refine ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIc, ?_⟩
      intro a ha b hb hab
      have haN := mem_filter.mp (hIN ha)
      have hbN := mem_filter.mp (hIN hb)
      exact h3 v hv a (mem_of_mem_erase haN.1) b (mem_of_mem_erase hbN.1) ⟨haN.2, hbN.2, hab⟩
    · have hM : r * (r + 1) / 2 ≤ M.card := by omega
      have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      obtain ⟨J, hJM, hJc, hJind⟩ := ih M
        (fun a ha b hb c hc => h3 a (hMsub ha) b (hMsub hb) c (hMsub hc)) hM
      have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
      refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
        by rw [card_insert_of_notMem hvJ, hJc], ?_⟩
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
      · exact G.loopless.irrefl _
      · exact (mem_filter.mp (hJM hbJ)).2
      · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
      · exact hJind a haJ b hbJ

/-- Binomial Ramsey bound `R(4, r) ≤ r * (r + 1) * (r + 2) / 6` for `K_4`-free graphs. -/
private lemma ramsey_4_binom {m : ℕ} {G : SimpleGraph (Fin m)} (h4 : G.CliqueFree 4) :
    ∀ (r : ℕ) (S : Finset (Fin m)), r * (r + 1) * (r + 2) / 6 ≤ S.card →
      ∃ I ⊆ S, I.card = r ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  intro r
  induction r with
  | zero =>
    intro S _
    exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ r ih =>
    intro S hS
    have hdiv2 : 2 ∣ (r + 1) * (r + 2) := by
      rcases Nat.even_or_odd r with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
    obtain ⟨q, hq⟩ := hdiv2
    have hstep : (r + 1) * (r + 1 + 1) * (r + 1 + 2) / 6 =
        (r + 1) * (r + 2) / 2 + r * (r + 1) * (r + 2) / 6 := by
      have h1 : (r + 1) * (r + 1 + 1) * (r + 1 + 2) = 6 * q + r * (r + 1) * (r + 2) := by
        calc (r + 1) * (r + 1 + 1) * (r + 1 + 2)
            = 3 * ((r + 1) * (r + 2)) + r * (r + 1) * (r + 2) := by ring
          _ = 3 * (2 * q) + r * (r + 1) * (r + 2) := by rw [hq]
          _ = 6 * q + r * (r + 1) * (r + 2) := by ring
      have h2 : (r + 1) * (r + 2) / 2 = q := by rw [hq]; omega
      rw [h1, h2, Nat.mul_add_div (by omega)]
    have hpos : 0 < S.card := by
      have : 1 ≤ (r + 1) * (r + 2) / 2 := by
        have : 2 ≤ (r + 1) * (r + 2) := by nlinarith
        omega
      omega
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    let N := (S.erase v).filter (G.Adj v)
    let M := (S.erase v).filter (fun u => ¬ G.Adj v u)
    have hNM : N.card + M.card = S.card - 1 := by
      rw [card_filter_add_not, card_erase_of_mem hv]
    by_cases hN : (r + 1) * (r + 2) / 2 ≤ N.card
    · obtain ⟨I, hIN, hIc, hIind⟩ := ramsey_3_binom (r + 1) N
        (no_tri_of_adj_cliqueFree4 h4 v (fun x hx => (mem_filter.mp hx).2)) hN
      exact ⟨I, hIN.trans ((filter_subset _ _).trans (erase_subset _ _)), hIc, hIind⟩
    · have hM : r * (r + 1) * (r + 2) / 6 ≤ M.card := by omega
      have hMsub : M ⊆ S := (filter_subset _ _).trans (erase_subset _ _)
      obtain ⟨J, hJM, hJc, hJind⟩ := ih M hM
      have hvJ : v ∉ J := fun hv' => (mem_erase.mp (mem_filter.mp (hJM hv')).1).1 rfl
      refine ⟨insert v J, insert_subset hv (hJM.trans hMsub),
        by rw [card_insert_of_notMem hvJ, hJc], ?_⟩
      intro a ha b hb
      rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
      · exact G.loopless.irrefl _
      · exact (mem_filter.mp (hJM hbJ)).2
      · exact fun h => (mem_filter.mp (hJM haJ)).2 h.symm
      · exact hJind a haJ b hbJ

/-- Per-vertex universal triangle bound `twiceEdges G (N(w)) + 2 * n ≤ h * h + 1`, holding for
ALL `h ≥ 2`, `n`, and `w : Fin n` with zero casework on `d` or `h`. -/
private lemma vertex_twiceEdges_universal {n h : ℕ} {G : SimpleGraph (Fin n)} (hh : 2 ≤ h)
    (hG : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (halpha : AllHaveTriangle h G) (w : Fin n) :
    twiceEdges G (univ.filter (G.Adj w)) + 2 * n ≤ h * h + 1 := by
  let N := univ.filter (G.Adj w)
  let R := (univ.erase w) \ N
  let T := twiceEdges G N
  let kz : Fin n → ℕ := fun z => (N.filter (G.Adj z)).card
  let d := N.card
  have hd : d ≤ h - 1 := by have := hdeg w; change N.card ≤ h - 1; dsimp only [N]; omega
  have hN : NoTriangle G N :=
    no_tri_of_adj_cliqueFree4 hG w (fun x hx => (mem_filter.mp hx).2)
  have hhw : w ∉ N := fun hw' => G.loopless.irrefl w (mem_filter.mp hw').2
  have hNsub : N ⊆ univ.erase w := fun x hx =>
    mem_erase.mpr ⟨fun heq => hhw (heq ▸ hx), mem_univ x⟩
  have hRcard : R.card + d + 1 = n := by
    have h1 := card_sdiff_add_card_eq_card hNsub
    rw [card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin] at h1
    change R.card + d = n - 1 at h1
    have hn : 1 ≤ n := by have := Fintype.card_pos_iff.mpr ⟨w⟩; simp only [Fintype.card_fin] at this; omega
    omega
  -- Sum of neighbor degrees inside N ∪ R: T + ∑_{z ∈ R} kz z ≤ (h - 2) * d
  have hcross : (∑ z ∈ R, kz z) + T ≤ (h - 2) * d := by
    have hswap : ∑ z ∈ R, kz z = ∑ a ∈ N, (R.filter (G.Adj a)).card := by
      simp_rw [kz, card_filter]
      rw [sum_comm]
      exact sum_congr rfl (fun a _ => sum_congr rfl (fun z _ => by
        by_cases hadj : G.Adj a z
        · simp [hadj, hadj.symm]
        · simp [hadj, show ¬ G.Adj z a from fun hza => hadj hza.symm]))
    rw [hswap, ← sum_add_distrib]
    calc ∑ a ∈ N, ((R.filter (G.Adj a)).card + (N.filter (G.Adj a)).card)
        ≤ ∑ _a ∈ N, (h - 2) := by
          apply sum_le_sum
          intro a ha
          have hdisj : Disjoint (R.filter (G.Adj a)) (N.filter (G.Adj a)) :=
            Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_left
          have hwa : G.Adj a w := (mem_filter.mp ha).2.symm
          have hw_mem : w ∈ univ.filter (G.Adj a) := mem_filter.mpr ⟨mem_univ w, hwa⟩
          have hsub : R.filter (G.Adj a) ∪ N.filter (G.Adj a) ⊆ (univ.filter (G.Adj a)).erase w := by
            intro x hx
            rcases mem_union.mp hx with hx | hx
            · have hxR := (mem_filter.mp hx).1
              have hxw : x ≠ w := (mem_erase.mp (mem_sdiff.mp hxR).1).1
              exact mem_erase.mpr ⟨hxw, mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩⟩
            · have hxN := (mem_filter.mp hx).1
              have hxw : x ≠ w := fun heq => hhw (heq ▸ hxN)
              exact mem_erase.mpr ⟨hxw, mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩⟩
          have hcard := card_le_card hsub
          rw [card_union_of_disjoint hdisj, card_erase_of_mem hw_mem] at hcard
          have hda := hdeg a
          omega
      _ = (h - 2) * d := by simp [d, mul_comm]
  let U₀ := R.filter (fun z => kz z = 0)
  let U₁ := R.filter (fun z => kz z = 1)
  have hU₀ : 2 * U₀.card ≤ (h - d) * (h - d - 1) :=
    zero_nbr_bipartite_le hG halpha hN disjoint_sdiff_self_right (by omega)
  have hU₁ : U₁.card ≤ d * (h - d) := by
    have hsw := count_two_and_single_rows hG halpha hN (disjoint_empty_right N)
      (Disjoint.mono_right (filter_subset _ _) disjoint_sdiff_self_right)
      (disjoint_empty_left U₁) (by simp) (fun z hz => (mem_filter.mp hz).2)
    simpa [d] using hsw
  have hPosCharge : 2 * (R \ U₀).card ≤ (∑ z ∈ R, kz z) + U₁.card := by
    have hpt : ∀ z ∈ R \ U₀, 2 ≤ kz z + if kz z = 1 then 1 else 0 := fun z hz => by
      have hzR : z ∈ R := (mem_sdiff.mp hz).1
      have hne0 : kz z ≠ 0 := fun h0 => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hzR, h0⟩)
      split <;> omega
    have h1 := sum_le_sum hpt
    simp only [sum_const, smul_eq_mul, sum_add_distrib] at h1
    rw [← card_filter] at h1
    have hU₁le : ((R \ U₀).filter (fun z => kz z = 1)).card ≤ U₁.card :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    have hSumle : ∑ z ∈ R \ U₀, kz z ≤ ∑ z ∈ R, kz z := sum_le_sum_of_subset sdiff_subset
    omega
  have hRsplit : (R \ U₀).card + U₀.card = R.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  -- Exact polynomial cancellation: all d^2 and h*d terms cancel!
  change T + 2 * n ≤ h * h + 1
  have hd_int : (d : ℤ) ≤ (h : ℤ) - 1 := by omega
  zify [hh, hd, show d ≤ h by omega, show 1 ≤ h - d by omega] at hcross hU₀ hU₁ hPosCharge hRcard hRsplit ⊢
  nlinarith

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

/-- Universal parametric triangle + KNS polynomial bound for ALL `h ≥ 20`. -/
private lemma universal_bounds {n h : ℕ} {G : SimpleGraph (Fin n)} (hh : 20 ≤ h)
    (hG : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card < h)
    (halpha : AllHaveTriangle h G)
    (hkns : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * (h - 1) + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) :
    6 * (G.cliqueFinset 3).card + 2 * n * n ≤ n * (h * h + 1) ∧
    (2 * h ≤ n →
      (13 * h + 27) * (n - 1) * (n - 2) + (2 * h) * (2 * h - 1) * (2 * h - 2) * (2 * n) ≤
        (2 * h) * (2 * h - 1) * (2 * h - 2) * (h * h + 1)) := by
  have hTri : 6 * (G.cliqueFinset 3).card + 2 * n * n ≤ n * (h * h + 1) := by
    have hsum : ∑ w : Fin n, (twiceEdges G (univ.filter (G.Adj w)) + 2 * n) ≤
        ∑ _w : Fin n, (h * h + 1) :=
      sum_le_sum fun w _ => vertex_twiceEdges_universal (by omega) hG hdeg halpha w
    rw [sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin] at hsum
    simp only [smul_eq_mul] at hsum
    have hT := sum_link_ordered_edges_eq_six_tri G
    dsimp only [twiceEdges] at hsum
    rw [hT] at hsum
    nlinarith
  refine ⟨hTri, fun h2h => ?_⟩
  let t0 := (13 * h + 32) / 6
  have ht0_spec : ∀ t, 20 * (2 * h) ≤ 27 * (h - 1) + 6 * t → t0 ≤ t := fun t ht => by
    dsimp only [t0]; omega
  have ht0_lo : 13 * h + 27 ≤ 6 * t0 := by dsimp only [t0]; omega
  have hk := hkns (2 * h) t0 (by omega) h2h ht0_spec
  have hmul : (6 * t0) * (6 * n.choose 3) ≤ (6 * (2 * h).choose 3) * (6 * (G.cliqueFinset 3).card) := by
    have h1 : 36 * (t0 * n.choose 3) ≤ 36 * ((2 * h).choose 3 * (G.cliqueFinset 3).card) :=
      Nat.mul_le_mul_left 36 hk
    linarith
  rw [six_mul_choose_three n, six_mul_choose_three (2 * h)] at hmul
  have hstep1 : (13 * h + 27) * (n * (n - 1) * (n - 2)) ≤
      (2 * h) * (2 * h - 1) * (2 * h - 2) * (6 * (G.cliqueFinset 3).card) :=
    (Nat.mul_le_mul_right _ ht0_lo).trans hmul
  have hstep2 : n * ((13 * h + 27) * (n - 1) * (n - 2) +
      (2 * h) * (2 * h - 1) * (2 * h - 2) * (2 * n)) ≤
      n * ((2 * h) * (2 * h - 1) * (2 * h - 2) * (h * h + 1)) := by
    have hadd := Nat.add_le_add_right hstep1 ((2 * h) * (2 * h - 1) * (2 * h - 2) * (2 * n * n))
    have htr2 := Nat.mul_le_mul_left ((2 * h) * (2 * h - 1) * (2 * h - 2)) hTri
    nlinarith
  exact Nat.le_of_mul_le_mul_left hstep2 (by omega)

/-- Pure arithmetic kernel for `H = 20, n ≥ 132`: forces `T(w) ≤ 80` for every vertex `w`. -/
private lemma local_T20_arith {n d T aCard bCard u0 u1 pos sumA sumRA : ℕ}
    (hn : 132 ≤ n) (hd13 : 13 ≤ d) (hd19 : d ≤ 19)
    (hMantelT : 2 * T ≤ d * d) (hEvenT : Even T)
    (hcross : sumA + sumRA + T ≤ 18 * d)
    (hRam : n ≤ d + aCard + (20 - d) * (21 - d) * (22 - d) / 6)
    (hU0 : 2 * u0 ≤ (20 - d) * (19 - d))
    (hSwap : 2 * bCard + u1 ≤ d * (20 - d))
    (hA_charge : 3 * aCard ≤ sumA + bCard)
    (hPosCard : pos + aCard + u0 = n - 1 - d)
    (hPosCharge : 2 * pos ≤ sumRA + u1)
    (hPos1 : pos ≤ sumRA)
    (_hA2 : 2 * aCard ≤ sumA) :
    T ≤ 80 := by
  obtain ⟨qT, hqT⟩ := hEvenT
  interval_cases d <;> omega

/-- At `H = 20` and `n ≥ 132`, every vertex has `twiceEdges G (N(w)) ≤ 80`. -/
private lemma vertex_T20_le_80 {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 132 ≤ n)
    (hG : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 19)
    (halpha : AllHaveTriangle 20 G) (w : Fin n) :
    twiceEdges G (univ.filter (G.Adj w)) ≤ 80 := by
  have hsetup := local_peeling_setup_gen (k := 19) (by omega) hG hdeg halpha w
  dsimp only at hsetup ⊢
  let N := univ.filter (G.Adj w)
  let R := (univ.erase w) \ N
  let T := twiceEdges G N
  let E : Fin n → ℕ := fun z => twiceEdges G (N.filter (G.Adj z))
  let kz : Fin n → ℕ := fun z => (N.filter (G.Adj z)).card
  let A := R.filter (fun z => 0 < E z)
  let d := N.card
  change T ≤ 80
  change (2 * T ≤ d * d) ∧ Even T ∧ _ ∧ _ ∧
    ((∑ z ∈ R, kz z) + T ≤ 18 * d) ∧ (∀ z ∈ A, 2 ≤ kz z) ∧
    _ ∧ _ ∧ _ ∧ _ at hsetup
  obtain ⟨hMantelT, hEvenT, _, _, hcross, hmin, _, _, _, hRam⟩ := hsetup
  change ∀ r4 : ℕ, (∀ U : Finset (Fin n), r4 ≤ U.card →
    ∃ I ⊆ U, I.card = (20 : ℕ) - d ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) →
    n ≤ d + A.card + r4 at hRam
  have hd : d ≤ 19 := hdeg w
  by_cases hd12 : d ≤ 12
  · have hd2 : d * d ≤ 144 := Nat.mul_le_mul hd12 hd12
    omega
  · have hRamBin : n ≤ d + A.card + (20 - d) * (21 - d) * (22 - d) / 6 := by
      apply hRam
      intro U hU
      have hr1 : 20 - d + 1 = 21 - d := by omega
      have hr2 : 20 - d + 2 = 22 - d := by omega
      rw [← hr1, ← hr2] at hU
      exact ramsey_4_binom hG (20 - d) U hU
    have hN : NoTriangle G N :=
      no_tri_of_adj_cliqueFree4 hG w (fun x hx => (mem_filter.mp hx).2)
    let B := A.filter (fun z => kz z = 2)
    let U₁ := (R \ A).filter (fun z => kz z = 1)
    let U₀ := R.filter (fun z => kz z = 0)
    have hB_spec : ∀ z ∈ B, (N.filter (G.Adj z)).card = 2 ∧ 0 < twiceEdges G (N.filter (G.Adj z)) :=
      fun z hz => ⟨(mem_filter.mp hz).2, (mem_filter.mp (mem_filter.mp hz).1).2⟩
    have hU₁_spec : ∀ z ∈ U₁, (N.filter (G.Adj z)).card = 1 := fun z hz => (mem_filter.mp hz).2
    have hNB : Disjoint N B :=
      Disjoint.mono_right ((filter_subset _ _).trans (filter_subset _ _)) disjoint_sdiff_self_right
    have hNU₁ : Disjoint N U₁ :=
      Disjoint.mono_right ((filter_subset _ _).trans sdiff_subset) disjoint_sdiff_self_right
    have hBU₁ : Disjoint B U₁ :=
      Disjoint.mono (filter_subset _ _) (filter_subset _ _) disjoint_sdiff_self_right
    have hSwap := count_two_and_single_rows hG halpha hN hNB hNU₁ hBU₁ hB_spec hU₁_spec
    change 2 * B.card + U₁.card ≤ d * (20 - d) at hSwap
    have hU₀ : 2 * U₀.card ≤ (20 - d) * (19 - d) := by
      have h := zero_nbr_bipartite_le hG halpha hN (R := R) disjoint_sdiff_self_right (by omega)
      have heq : 20 - d - 1 = 19 - d := by omega
      simpa only [d, heq] using h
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
    have hRcard : R.card = n - 1 - d := by
      have hwN : w ∉ N := fun h => G.loopless.irrefl w (mem_filter.mp h).2
      have hNsub : N ⊆ univ.erase w := fun x hx =>
        mem_erase.mpr ⟨fun h => hwN (h ▸ hx), mem_univ x⟩
      rw [card_sdiff, inter_eq_left.mpr hNsub, card_erase_of_mem (mem_univ w), card_univ, Fintype.card_fin]
    have hAUsub : A ∪ U₀ ⊆ R := union_subset (filter_subset _ _) (filter_subset _ _)
    have hPosCard : (R \ (A ∪ U₀)).card + A.card + U₀.card = n - 1 - d := by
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
    exact local_T20_arith hn (by omega) hd hMantelT hEvenT (by omega) hRamBin hU₀
      hSwap hA_charge hPosCard hPosCharge hPos1 hA2

/-- Closure of ALL `n ≥ 132` at `H(n) = 20` via `T(w) ≤ 80` and KNS `27/7/6` at `m₀ = 39, t₀ = 45`. -/
private lemma threshold20_ge_132 {n : ℕ} {G : SimpleGraph (Fin n)} (hn : 132 ≤ n)
    (hG : G.CliqueFree 4) (hdeg : ∀ v, (univ.filter (G.Adj v)).card ≤ 19)
    (halpha : AllHaveTriangle 20 G)
    (hkns : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 19 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) : False := by
  have hUpper : 6 * (G.cliqueFinset 3).card ≤ 80 * n := by
    have hsum : ∑ w : Fin n, twiceEdges G (univ.filter (G.Adj w)) ≤ ∑ _w : Fin n, (80 : ℕ) :=
      sum_le_sum fun w _ => vertex_T20_le_80 hn hG hdeg halpha w
    rw [sum_const, card_univ, Fintype.card_fin] at hsum
    simp only [smul_eq_mul] at hsum
    have hT := sum_link_ordered_edges_eq_six_tri G
    dsimp only [twiceEdges] at hsum
    rw [hT] at hsum
    omega
  have hk := hkns 39 45 (by omega) (by omega) (fun t ht => by omega)
  have h39 : (39 : ℕ).choose 3 = 9139 := by decide
  rw [h39] at hk
  have hmul : 45 * (6 * n.choose 3) ≤ 9139 * (6 * (G.cliqueFinset 3).card) := by linarith
  rw [six_mul_choose_three n] at hmul
  have hstep : n * (45 * (n - 1) * (n - 2)) ≤ n * (9139 * 80) := by nlinarith
  have hcut := Nat.le_of_mul_le_mul_left hstep (by omega)
  have hlow : 45 * 131 * 130 ≤ 45 * (n - 1) * (n - 2) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left 45 (by omega)) (by omega)
  omega

end ParametricGe20

end

open Finset SimpleGraph
open scoped Classical

/-- Residual pure-triangle `K_4`-free graphs at `Erdos151.H n = 20`, now restricted to `n ≤ 131`
(all `n ≥ 132` unconditionally eliminated, tightening Full-Link Peeling's `n ≤ 148` by 17 orders)
and carrying the universal triangle upper bound `6 * t + 2 * n^2 ≤ n * 401`. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 20 → n ≤ 131 → ∀ (G : SimpleGraph (Fin n)),
    G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 20) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (∀ u v, G.Adj u v → ∃ z, G.Adj z u ∧ G.Adj z v) →
    (¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (Erdos151.H (n - 1) = 20 → ∀ v, ¬ ∃ R : SimpleGraph (Fin n), R ≤ G ∧ R.CliqueFree 3 ∧
      ∀ a b c, a ≠ v → b ≠ v → c ≠ v →
        G.Adj a b → G.Adj a c → G.Adj b c → R.Adj a b ∨ R.Adj a c ∨ R.Adj b c) →
    (∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 19 + 6 * t → t0 ≤ t) →
      t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card) →
    (6 * (G.cliqueFinset 3).card + 2 * n * n ≤ n * 401) →
    cliqueTransversalNumber G ≤ n - 20

/-- Residual pure-triangle `K_4`-free graphs at `21 ≤ Erdos151.H n`, strengthened simultaneously
for ALL `H ≥ 21` with the universal triangle bound `6 * t + 2 * n^2 ≤ n * (H^2 + 1)` and its
explicit KNS `27/7/6` polynomial consequence (shrinking the asymptotic upper bound from
`0.500 H^2` down to `~0.3816 H^2` for every `H ≥ 21`). -/
def H2 : Prop :=
  ∀ (n : ℕ), 21 ≤ Erdos151.H n → ∀ (G : SimpleGraph (Fin n)),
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
    (6 * (G.cliqueFinset 3).card + 2 * n * n ≤ n * (Erdos151.H n * Erdos151.H n + 1)) →
    (2 * Erdos151.H n ≤ n →
      let H := Erdos151.H n
      (13 * H + 27) * (n - 1) * (n - 2) + (2 * H) * (2 * H - 1) * (2 * H - 2) * (2 * n) ≤
        (2 * H) * (2 * H - 1) * (2 * H - 2) * (H * H + 1)) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

theorem main :
    H1 → H2 →
    OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h20 hge21 n hH20 G h4 hdeg hcod hcovered hfolk htau2 hkns hpeel
  by_contra hfail
  have halpha : ParametricGe20.AllHaveTriangle (Erdos151.H n) G := by
    intro U hU
    by_contra hfree
    push Not at hfree
    have htr := ParametricGe20.transversal_of_free U
      (fun a ha b hb c hc ⟨hab, hac, hbc⟩ => hfree a ha b hb c hc hab hac hbc)
      (fun a _ b _ hab => hcovered a b hab)
    rw [hU] at htr
    exact hfail htr
  obtain ⟨hTri, hPoly⟩ := ParametricGe20.universal_bounds hH20 h4 hdeg halpha hkns
  by_cases hEq20 : Erdos151.H n = 20
  · by_cases h132 : 132 ≤ n
    · have halpha20 : ParametricGe20.AllHaveTriangle 20 G := by rwa [hEq20] at halpha
      have hdeg19 : ∀ v, (univ.filter (G.Adj v)).card ≤ 19 := fun v => by
        have := hdeg v; omega
      have hkns20 : ∀ m0 t0, 3 ≤ m0 → m0 ≤ n → (∀ t, 20 * m0 ≤ 27 * 19 + 6 * t → t0 ≤ t) →
          t0 * n.choose 3 ≤ m0.choose 3 * (G.cliqueFinset 3).card := fun m0 t0 hm3 hmn ht0 =>
        hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega))
      exact ParametricGe20.threshold20_ge_132 h132 h4 hdeg19 halpha20 hkns20
    · have hTri20 : 6 * (G.cliqueFinset 3).card + 2 * n * n ≤ n * 401 := by
        rw [hEq20] at hTri; simpa using hTri
      have hgoal := h20 n hEq20 (by omega) G h4
        (fun v => by have := hdeg v; omega) hcod hcovered hfolk
        (fun h => htau2 (by omega))
        (fun m0 t0 hm3 hmn ht0 => hkns m0 t0 hm3 hmn (fun t ht => ht0 t (by omega)))
        hTri20
      rw [hEq20] at hfail
      exact hfail hgoal
  · exact hfail (hge21 n (by omega) G h4 hdeg hcod hcovered hfolk htau2 hkns hpeel hTri hPoly)

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R2_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
