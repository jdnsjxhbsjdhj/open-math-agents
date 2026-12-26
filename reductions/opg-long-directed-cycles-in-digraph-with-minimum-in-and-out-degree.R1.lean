import OMAStatements.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree

/-!
Long directed cycles in diregular digraphs — R1 Reduction

Source: https://www.openproblemgarden.org/op/long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
Credit: @LAPRAI

Reference: B. Jackson, Long paths and cycles in oriented graphs, J. Graph Theory 5 (1981), 145-157.

This reduction establishes unconditional structural, extremal, and small-degree theorems for
oriented digraphs, solves the `d = 1` case completely, normalizes vertex types to `Fin n`, and
splits Jackson's conjecture for `2 ≤ d` by minimum semi-degree:
1. Oriented-digraph foundations and sharp vertex lower bound:
   - `irrefl_of_isOriented`: an oriented digraph has no self-loops (`¬ G.Adj v v`).
   - `not_cycle_length_one` and `not_cycle_length_two`: an oriented digraph has no directed cycles
     of length `1` or `2`.
   - `two_mul_add_one_le_card`: every nonempty oriented digraph with minimum indegree and outdegree
     at least `d` satisfies `2 * d + 1 ≤ Fintype.card V`.
2. Complete unconditional proof for `d = 1` (`jackson_deg_one`): iterating an out-neighbor selector
   and extracting a minimum-period cycle via `Nat.find` produces an injective directed cycle of
   length `k ≥ 1`, and orientedness forces `k ≥ 3 = 2 * 1 + 1`.
3. Canonical `Fin n` vertex-reindexing reduction (`transport_digraph`) and two-way semi-degree
   split for `2 ≤ d` with `2 * d + 1 ≤ n`:
   - `H1`: Small minimum semi-degrees (`2 ≤ d ∧ d ≤ 3`, `2 * d + 1 ≤ n`).
   - `H2`: Higher minimum semi-degrees (`4 ≤ d`, `2 * d + 1 ≤ n` — open Jackson conjecture).
-/

namespace OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1

open OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree
open scoped Classical

private lemma irrefl_of_isOriented {V : Type} {G : Digraph V}
    (hor : IsOriented G) (v : V) : ¬ G.Adj v v :=
  fun hvv => hor v v hvv hvv

private lemma not_cycle_length_one {V : Type} {G : Digraph V}
    (hor : IsOriented G) : ¬ HasDirectedCycleOfLength G 1 := by
  rintro ⟨c, _, hcadj⟩
  have h0 := hcadj 0
  rw [finRotate_one, Equiv.refl_apply] at h0
  exact irrefl_of_isOriented hor (c 0) h0

private lemma not_cycle_length_two {V : Type} {G : Digraph V}
    (hor : IsOriented G) : ¬ HasDirectedCycleOfLength G 2 := by
  rintro ⟨c, _, hcadj⟩
  have h01 : finRotate 2 0 = 1 := by decide
  have h10 : finRotate 2 1 = 0 := by decide
  have hadj0 := hcadj 0
  have hadj1 := hcadj 1
  rw [h01] at hadj0
  rw [h10] at hadj1
  exact hor (c 0) (c 1) hadj0 hadj1

private lemma two_mul_add_one_le_card {V : Type} [Fintype V] [Nonempty V]
    {G : Digraph V} [DecidableRel G.Adj] {d : ℕ}
    (hor : IsOriented G)
    (hdeg : ∀ v : V, d ≤ indegree G v ∧ d ≤ outdegree G v) :
    2 * d + 1 ≤ Fintype.card V := by
  rcases ‹Nonempty V› with ⟨v₀⟩
  let I : Finset V := Finset.univ.filter (fun w => G.Adj w v₀)
  let O : Finset V := Finset.univ.filter (fun w => G.Adj v₀ w)
  have hdisj : Disjoint I O := by
    rw [Finset.disjoint_left]
    intro w hwI hwO
    exact hor w v₀ (Finset.mem_filter.mp hwI).2 (Finset.mem_filter.mp hwO).2
  have hv₀_not : v₀ ∉ I ∪ O := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hI | hO
    · exact irrefl_of_isOriented hor v₀ (Finset.mem_filter.mp hI).2
    · exact irrefl_of_isOriented hor v₀ (Finset.mem_filter.mp hO).2
  have hcard_le : (insert v₀ (I ∪ O)).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem hv₀_not, Finset.card_union_of_disjoint hdisj] at hcard_le
  have hin : d ≤ I.card := (hdeg v₀).1
  have hout : d ≤ O.card := (hdeg v₀).2
  omega

private lemma jackson_deg_one {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj]
    (hor : IsOriented G) (hout : ∀ v : V, 1 ≤ outdegree G v) :
    ∃ k : ℕ, 3 ≤ k ∧ HasDirectedCycleOfLength G k := by
  have hex_out : ∀ v : V, ∃ w : V, G.Adj v w := by
    intro v
    have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := hout v
    rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  let nxt : V → V := fun v => Classical.choose (hex_out v)
  have hnxt : ∀ v : V, G.Adj v (nxt v) := fun v => Classical.choose_spec (hex_out v)
  rcases ‹Nonempty V› with ⟨v₀⟩
  let f : ℕ → V := fun t => nxt^[t] v₀
  have hf_adj : ∀ t : ℕ, G.Adj (f t) (f (t + 1)) := by
    intro t
    change G.Adj (nxt^[t] v₀) (nxt^[t + 1] v₀)
    rw [Function.iterate_succ_apply']
    exact hnxt (nxt^[t] v₀)
  have hex_period : ∃ k : ℕ, 1 ≤ k ∧ ∃ i : ℕ, f i = f (i + k) := by
    rcases Finite.exists_ne_map_eq_of_infinite f with ⟨a, b, hab, hfab⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨b - a, by omega, a, ?_⟩
      have hab_eq : a + (b - a) = b := by omega
      rw [hab_eq]
      exact hfab
    · refine ⟨a - b, by omega, b, ?_⟩
      have hba_eq : b + (a - b) = a := by omega
      rw [hba_eq]
      exact hfab.symm
  let k : ℕ := Nat.find hex_period
  rcases Nat.find_spec hex_period with ⟨hk1, i, hi⟩
  have hmin : ∀ k' : ℕ, k' < k → ¬ (1 ≤ k' ∧ ∃ j : ℕ, f j = f (j + k')) :=
    fun k' hk' => Nat.find_min hex_period hk'
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨m, hkm⟩
  let c : Fin (m + 1) → V := fun r => f (i + r.val)
  have hcyc : HasDirectedCycleOfLength G (m + 1) := by
    refine ⟨c, ?_, ?_⟩
    · intro r₁ r₂ hcr
      by_contra hne
      have hval_ne : r₁.val ≠ r₂.val := Fin.val_ne_of_ne hne
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · have hd_lt : r₂.val - r₁.val < k := by
          have hr₂ := r₂.isLt
          omega
        refine hmin (r₂.val - r₁.val) hd_lt ⟨by omega, i + r₁.val, ?_⟩
        have heq : i + r₁.val + (r₂.val - r₁.val) = i + r₂.val := by omega
        rw [heq]
        exact hcr
      · have hd_lt : r₁.val - r₂.val < k := by
          have hr₁ := r₁.isLt
          omega
        refine hmin (r₁.val - r₂.val) hd_lt ⟨by omega, i + r₂.val, ?_⟩
        have heq : i + r₂.val + (r₁.val - r₂.val) = i + r₁.val := by omega
        rw [heq]
        exact hcr.symm
    · intro r
      change G.Adj (f (i + r.val)) (f (i + (finRotate (m + 1) r : ℕ)))
      rw [coe_finRotate]
      by_cases hlast : r = Fin.last m
      · rw [if_pos hlast, add_zero]
        have hr_val : r.val = m := by
          rw [hlast]
          rfl
        have hi_eq : f i = f (i + m + 1) := by
          have hkm' : Nat.find hex_period = m + 1 := hkm
          exact hi.trans (congr_arg f (by omega))
        rw [hr_val, hi_eq]
        exact hf_adj (i + m)
      · rw [if_neg hlast, ← add_assoc]
        exact hf_adj (i + r.val)
  have hk3 : 3 ≤ m + 1 := by
    by_contra hlt3
    have hle2 : m + 1 ≤ 2 := by omega
    have hm_le1 : m ≤ 1 := by omega
    interval_cases m
    · exact not_cycle_length_one hor hcyc
    · exact not_cycle_length_two hor hcyc
  exact ⟨m + 1, hk3, hcyc⟩

private lemma reflTransGen_map_equiv {V W : Type} (e : V ≃ W) {G : Digraph V}
    {u v : V} (h : Relation.ReflTransGen G.Adj u v) :
    Relation.ReflTransGen (fun x y : W => G.Adj (e.symm x) (e.symm y)) (e u) (e v) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine Relation.ReflTransGen.tail ih ?_
    simpa using hbc

private lemma transport_digraph {V : Type} [Fintype V] {n d : ℕ}
    (e : V ≃ Fin n) (G : Digraph V) [DecidableRel G.Adj]
    (hor : IsOriented G) (hstr : IsStrong G)
    (hdeg : ∀ v : V, d ≤ indegree G v ∧ d ≤ outdegree G v) :
    ∃ (G' : Digraph (Fin n)) (hdec : DecidableRel G'.Adj),
      IsOriented G' ∧ IsStrong G' ∧
      (∀ x : Fin n, d ≤ @indegree (Fin n) inferInstance G' hdec x ∧
        d ≤ @outdegree (Fin n) inferInstance G' hdec x) ∧
      (∀ k : ℕ, HasDirectedCycleOfLength G' k → HasDirectedCycleOfLength G k) := by
  let G' : Digraph (Fin n) := { Adj := fun x y => G.Adj (e.symm x) (e.symm y) }
  let hdec : DecidableRel G'.Adj := fun x y => inferInstanceAs (Decidable (G.Adj (e.symm x) (e.symm y)))
  refine ⟨G', hdec, ?_, ?_, ?_, ?_⟩
  · intro x y hxy hyx
    exact hor (e.symm x) (e.symm y) hxy hyx
  · intro x y
    have h := reflTransGen_map_equiv e (hstr (e.symm x) (e.symm y))
    simpa using h
  · intro x
    have hin_eq : @indegree (Fin n) inferInstance G' hdec x = indegree G (e.symm x) := by
      unfold indegree
      have hmap : (Finset.univ.filter (fun w : V => G.Adj w (e.symm x))).map e.toEmbedding =
          @Finset.filter (Fin n) (fun u : Fin n => G'.Adj u x) (fun u => hdec u x) Finset.univ := by
        ext u
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        exact ⟨fun ⟨w, hw, hwu⟩ => by subst hwu; simpa [G'] using hw,
          fun hu => ⟨e.symm u, hu, e.apply_symm_apply u⟩⟩
      rw [← hmap, Finset.card_map]
    have hout_eq : @outdegree (Fin n) inferInstance G' hdec x = outdegree G (e.symm x) := by
      unfold outdegree
      have hmap : (Finset.univ.filter (fun w : V => G.Adj (e.symm x) w)).map e.toEmbedding =
          @Finset.filter (Fin n) (fun u : Fin n => G'.Adj x u) (fun u => hdec x u) Finset.univ := by
        ext u
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        exact ⟨fun ⟨w, hw, hwu⟩ => by subst hwu; simpa [G'] using hw,
          fun hu => ⟨e.symm u, hu, e.apply_symm_apply u⟩⟩
      rw [← hmap, Finset.card_map]
    rw [hin_eq, hout_eq]
    exact hdeg (e.symm x)
  · rintro k ⟨c', hc'_inj, hc'_adj⟩
    exact ⟨fun r => e.symm (c' r), e.symm.injective.comp hc'_inj, fun r => hc'_adj r⟩

/-- Jackson's conjecture on canonical vertex sets `Fin n` for small minimum semi-degrees
`2 ≤ d ≤ 3` (with `2 * d + 1 ≤ n`). -/
def H1 : Prop :=
  ∀ (n d : ℕ), 2 ≤ d → d ≤ 3 → 2 * d + 1 ≤ n →
    ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
      IsOriented G → IsStrong G →
      (∀ v : Fin n, d ≤ indegree G v ∧ d ≤ outdegree G v) →
      ∃ k : ℕ, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k

/-- Open Jackson conjecture on canonical vertex sets `Fin n` for minimum semi-degrees `4 ≤ d`
(with `2 * d + 1 ≤ n`). -/
def H2 : Prop :=
  ∀ (n d : ℕ), 4 ≤ d → 2 * d + 1 ≤ n →
    ∀ (G : Digraph (Fin n)) [DecidableRel G.Adj],
      IsOriented G → IsStrong G →
      (∀ v : Fin n, d ≤ indegree G v ∧ d ≤ outdegree G v) →
      ∃ k : ℕ, 2 * d + 1 ≤ k ∧ HasDirectedCycleOfLength G k

theorem main :
    H1 → H2 →
      type_of% @OMA.S_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree.main := by
  intro h1 h2 V _ _ G _ d hd1 hor hstr hdeg
  by_cases hd2 : 2 ≤ d
  · have hn : 2 * d + 1 ≤ Fintype.card V := two_mul_add_one_le_card hor hdeg
    rcases transport_digraph (Fintype.equivFin V) G hor hstr hdeg with
      ⟨G', hdec, hor', hstr', hdeg', hback⟩
    by_cases hd3 : d ≤ 3
    · rcases @h1 (Fintype.card V) d hd2 hd3 hn G' hdec hor' hstr' hdeg' with ⟨k, hk, hcyc'⟩
      exact ⟨k, hk, hback k hcyc'⟩
    · have hd4 : 4 ≤ d := by omega
      rcases @h2 (Fintype.card V) d hd4 hn G' hdec hor' hstr' hdeg' with ⟨k, hk, hcyc'⟩
      exact ⟨k, hk, hback k hcyc'⟩
  · have hd_eq : d = 1 := by omega
    subst hd_eq
    exact jackson_deg_one G hor (fun v => (hdeg v).2)

end OMA.R_opg_long_directed_cycles_in_digraph_with_minimum_in_and_out_degree_R1
