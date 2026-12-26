import OMAReductions.R_opg_seymours_r_graph_conjecture_R3

-- Reduction opg-seymours-r-graph-conjecture.R3.H2.R1 of step opg-seymours-r-graph-conjecture.R3.H2
-- Credit: @ywb10150011

namespace OMA.R_opg_seymours_r_graph_conjecture_R3_H2_R1

/-- Number of edges incident with vertex `v` in a loopless multigraph `(V, E, ends)`. -/
private def deg {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V) (v : V) : ℕ :=
  (Finset.univ.filter fun e => v ∈ ends e).card

/-- Edges with both endpoints inside `X`. -/
private noncomputable def inducedEdges {V E : Type} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (X : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter fun e => ∀ v, v ∈ ends e → v ∈ X

/-- Edges with one endpoint inside `X` and one outside `X`. -/
private noncomputable def cutEdges {V E : Type} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) (X : Finset V) : Finset E := by
  classical
  exact Finset.univ.filter fun e => (∃ v, v ∈ ends e ∧ v ∈ X) ∧ (∃ v, v ∈ ends e ∧ v ∉ X)

/-- Proper partial `k`-edge-coloring: distinct incident edges never share a color. -/
private def IsProperPartial {V E : Type} [DecidableEq V] (ends : E → Sym2 V) {k : ℕ}
    (φ : E → Option (Fin k)) : Prop :=
  ∀ e₁ e₂ c, e₁ ≠ e₂ → (∃ v, v ∈ ends e₁ ∧ v ∈ ends e₂) → φ e₁ = some c → φ e₂ ≠ some c

/-- Colors in `Fin k` missing at vertex `v` under partial coloring `φ`. -/
private noncomputable def missingColors {V E : Type} [Fintype E] [DecidableEq V]
    (ends : E → Sym2 V) {k : ℕ} (φ : E → Option (Fin k)) (v : V) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun c => ∀ e, v ∈ ends e → φ e ≠ some c

/-- Vertices reachable in the maximal `(0,0,0)`-Tashkinov closure `cl_φ(G[g])` (least set
containing the endpoints of `g` and closed under adding edges colored by a color missing at
some vertex already in the set). -/
private def TashkinovReach {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V) {k : ℕ}
    (φ : E → Option (Fin k)) (g : E) (v : V) : Prop :=
  ∀ S : Set V,
    (∀ u, u ∈ ends g → u ∈ S) →
    (∀ e u w c, e ≠ g → ends e = s(u, w) → φ e = some c → u ∈ S →
      (∃ z ∈ S, c ∈ missingColors ends φ z) → w ∈ S) →
    v ∈ S

/-- The vertex set of `cl_φ(G[g])` is `φ`-elementary: no color is missing at two distinct
vertices of `cl_φ(G[g])`. -/
private def IsElementary {V E : Type} [Fintype E] [DecidableEq V] (ends : E → Sym2 V) {k : ℕ}
    (φ : E → Option (Fin k)) (g : E) : Prop :=
  ∀ u v, TashkinovReach ends φ g u → TashkinovReach ends φ g v → u ≠ v →
    Disjoint (missingColors ends φ u) (missingColors ends φ v)

/-- H1 (Tashkinov's Theorem, 2000; Stiebitz et al. 2012, Lemma 5.2; Chen–Hao–Yu–Zang 2024,
Lemma 2.1): for any loopless multigraph with `Δ(G) + 1 ≤ k`, if the Tashkinov closure
`cl_φ(G[g])` of an uncolored edge `g` under a proper partial `k`-edge-coloring `φ` is not
`φ`-elementary, then there is a proper partial `k`-edge-coloring `ψ` that colors `g` and
preserves the colored edge set of `φ`. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    ∀ k : ℕ, (∀ v : V, deg ends v + 1 ≤ k) →
    ∀ (g : E) (φ : E → Option (Fin k)),
      IsProperPartial ends φ → φ g = none →
      ¬ IsElementary ends φ g →
      ∃ ψ : E → Option (Fin k),
        IsProperPartial ends ψ ∧ ψ g ≠ none ∧ (∀ e, φ e ≠ none → ψ e ≠ none)

/-- H2 (Goldberg–Seymour closure-breaking for density-bounded multigraphs; Chen–Jing–Zang
J. Comb. Optim. 2025 / Chen–Hao–Yu–Zang 2024): for any loopless multigraph with `Δ(G) ≤ r`
(`r ≥ 2`) and odd-set density `2 |E(G[X])| ≤ r (|X| - 1)` for every odd `X ⊆ V`, if the
Tashkinov closure `cl_φ(G[g])` of an uncolored edge `g` under a proper partial `(r + 1)`-coloring
`φ` is `φ`-elementary, then recoloring (via structure-preserving Kempe exchanges) yields a proper
partial `(r + 1)`-coloring `ψ` with the same colored edge set for which `cl_ψ(G[g])` is not
`ψ`-elementary. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (ends : E → Sym2 V),
    (∀ e, ¬ (ends e).IsDiag) →
    ∀ r : ℕ, 2 ≤ r →
    (∀ v : V, deg ends v ≤ r) →
    (∀ X : Finset V, Odd X.card → 2 * (inducedEdges ends X).card ≤ r * (X.card - 1)) →
    ∀ (g : E) (φ : E → Option (Fin (r + 1))),
      IsProperPartial ends φ → φ g = none →
      IsElementary ends φ g →
      ∃ ψ : E → Option (Fin (r + 1)),
        IsProperPartial ends ψ ∧ ψ g = none ∧ (∀ e, φ e ≠ none → ψ e ≠ none) ∧
        ¬ IsElementary ends ψ g

end OMA.R_opg_seymours_r_graph_conjecture_R3_H2_R1

namespace OMA.R_opg_seymours_r_graph_conjecture_R3_H2_R1

private lemma incidence_card_eq {V : Type} [Fintype V] [DecidableEq V]
    (X : Finset V) (z : Sym2 V) (hz : ¬ z.IsDiag) :
    (X.filter fun v => v ∈ z).card =
      (if ∀ v, v ∈ z → v ∈ X then 2 else 0) +
      (if (∃ v, v ∈ z ∧ v ∈ X) ∧ (∃ v, v ∈ z ∧ v ∉ X) then 1 else 0) := by
  induction z using Sym2.ind with
  | h a b =>
    have hab : a ≠ b := by simpa using hz
    by_cases ha : a ∈ X <;> by_cases hb : b ∈ X
    · have h1 : (∀ v, v ∈ s(a, b) → v ∈ X) := by
        intro v hv; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> assumption
      have h2 : ¬ ((∃ v, v ∈ s(a, b) ∧ v ∈ X) ∧ (∃ v, v ∈ s(a, b) ∧ v ∉ X)) := by
        rintro ⟨_, v, hv, hvX⟩; exact hvX (h1 v hv)
      have hfilt : (X.filter fun v => v ∈ s(a, b)) = {a, b} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact And.right
        · rintro (rfl | rfl) <;> exact ⟨by assumption, by simp⟩
      rw [hfilt, Finset.card_pair hab, if_pos h1, if_neg h2]
    · have h1 : ¬ (∀ v, v ∈ s(a, b) → v ∈ X) := fun h => hb (h b (by simp))
      have h2 : (∃ v, v ∈ s(a, b) ∧ v ∈ X) ∧ (∃ v, v ∈ s(a, b) ∧ v ∉ X) :=
        ⟨⟨a, by simp, ha⟩, ⟨b, by simp, hb⟩⟩
      have hfilt : (X.filter fun v => v ∈ s(a, b)) = {a} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hvX, rfl | rfl⟩
          · rfl
          · exact absurd hvX hb
        · rintro rfl; exact ⟨ha, Or.inl rfl⟩
      rw [hfilt, Finset.card_singleton, if_neg h1, if_pos h2]
    · have h1 : ¬ (∀ v, v ∈ s(a, b) → v ∈ X) := fun h => ha (h a (by simp))
      have h2 : (∃ v, v ∈ s(a, b) ∧ v ∈ X) ∧ (∃ v, v ∈ s(a, b) ∧ v ∉ X) :=
        ⟨⟨b, by simp, hb⟩, ⟨a, by simp, ha⟩⟩
      have hfilt : (X.filter fun v => v ∈ s(a, b)) = {b} := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨hvX, rfl | rfl⟩
          · exact absurd hvX ha
          · rfl
        · rintro rfl; exact ⟨hb, Or.inr rfl⟩
      rw [hfilt, Finset.card_singleton, if_neg h1, if_pos h2]
    · have h1 : ¬ (∀ v, v ∈ s(a, b) → v ∈ X) := fun h => ha (h a (by simp))
      have h2 : ¬ ((∃ v, v ∈ s(a, b) ∧ v ∈ X) ∧ (∃ v, v ∈ s(a, b) ∧ v ∉ X)) := by
        rintro ⟨⟨v, hv, hvX⟩, _⟩; rcases Sym2.mem_iff.mp hv with rfl | rfl <;> contradiction
      have hfilt : (X.filter fun v => v ∈ s(a, b)) = ∅ := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.notMem_empty, iff_false]
        rintro ⟨hvX, rfl | rfl⟩ <;> contradiction
      rw [hfilt, Finset.card_empty, if_neg h1, if_neg h2]

private lemma double_count_subset {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (X : Finset V) :
    ∑ v ∈ X, deg ends v = 2 * (inducedEdges ends X).card + (cutEdges ends X).card := by
  classical
  have hL : ∑ v ∈ X, deg ends v = ∑ e : E, (X.filter fun v => v ∈ ends e).card := by
    calc
      ∑ v ∈ X, deg ends v
        = ∑ v ∈ X, ∑ e : E, if v ∈ ends e then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [deg, Finset.card_filter]
      _ = ∑ e : E, ∑ v ∈ X, if v ∈ ends e then 1 else 0 := Finset.sum_comm
      _ = ∑ e : E, (X.filter fun v => v ∈ ends e).card := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]
  rw [hL]
  calc
    ∑ e : E, (X.filter fun v => v ∈ ends e).card
      = ∑ e : E, ((if ∀ v, v ∈ ends e → v ∈ X then 2 else 0) +
          (if (∃ v, v ∈ ends e ∧ v ∈ X) ∧ (∃ v, v ∈ ends e ∧ v ∉ X) then 1 else 0)) :=
        Finset.sum_congr rfl fun e _ => incidence_card_eq X (ends e) (hloop e)
    _ = (∑ e : E, if ∀ v, v ∈ ends e → v ∈ X then 2 else 0) +
        (∑ e : E, if (∃ v, v ∈ ends e ∧ v ∈ X) ∧ (∃ v, v ∈ ends e ∧ v ∉ X) then 1 else 0) :=
        Finset.sum_add_distrib
    _ = 2 * (inducedEdges ends X).card + (cutEdges ends X).card := by
        congr 1
        · rw [inducedEdges, Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h : ∀ v, v ∈ ends e → v ∈ X <;> simp [h]
        · rw [cutEdges, Finset.card_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases h : (∃ v, v ∈ ends e ∧ v ∈ X) ∧ (∃ v, v ∈ ends e ∧ v ∉ X) <;> simp [h]

private lemma density_of_odd_cut {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (r : ℕ)
    (hreg : ∀ v : V, deg ends v = r)
    (hodd : ∀ X : Finset V, Odd X.card → r ≤ (cutEdges ends X).card)
    (X : Finset V) (hX : Odd X.card) :
    2 * (inducedEdges ends X).card ≤ r * (X.card - 1) := by
  have hdc := double_count_subset ends hloop X
  have hsum : ∑ v ∈ X, deg ends v = r * X.card := by
    simp [hreg, Finset.sum_const, smul_eq_mul, mul_comm]
  have hcut := hodd X hX
  have hpos : 1 ≤ X.card := by
    rcases hX with ⟨k, hk⟩; omega
  have hsub : r * (X.card - 1) = r * X.card - r := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  omega

private lemma extend_partial {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (ends : E → Sym2 V) (hloop : ∀ e, ¬ (ends e).IsDiag) (r : ℕ) (hr : 2 ≤ r)
    (hreg : ∀ v : V, deg ends v ≤ r)
    (hdens : ∀ X : Finset V, Odd X.card → 2 * (inducedEdges ends X).card ≤ r * (X.card - 1))
    (h1 : H1) (h2 : H2)
    (φ : E → Option (Fin (r + 1))) (hφ : IsProperPartial ends φ)
    (g : E) (hg : φ g = none) :
    ∃ χ : E → Option (Fin (r + 1)),
      IsProperPartial ends χ ∧
      (Finset.univ.filter fun e => χ e = none).card <
        (Finset.univ.filter fun e => φ e = none).card := by
  have hdeg : ∀ v : V, deg ends v + 1 ≤ r + 1 := fun v => Nat.add_le_add_right (hreg v) 1
  have hstep : ∃ χ : E → Option (Fin (r + 1)),
      IsProperPartial ends χ ∧ χ g ≠ none ∧ (∀ e, φ e ≠ none → χ e ≠ none) := by
    by_cases helm : IsElementary ends φ g
    · obtain ⟨ψ, hψ, hψg, hψpres, hψne⟩ := h2 V E ends hloop r hr hreg hdens g φ hφ hg helm
      obtain ⟨χ, hχ, hχg, hχpres⟩ := h1 V E ends hloop (r + 1) hdeg g ψ hψ hψg hψne
      exact ⟨χ, hχ, hχg, fun e he => hχpres e (hψpres e he)⟩
    · exact h1 V E ends hloop (r + 1) hdeg g φ hφ hg helm
  obtain ⟨χ, hχ, hχg, hχpres⟩ := hstep
  refine ⟨χ, hχ, Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)⟩
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    by_contra hne
    exact hχpres e hne he
  · intro heq
    have hmem : g ∈ Finset.univ.filter fun e => φ e = none := by simp [hg]
    rw [← heq] at hmem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    exact hχg hmem

theorem main : H1 → H2 → OMA.R_opg_seymours_r_graph_conjecture_R3.H2 := by
  intro h1 h2 V E _ _ _ ends hloop _hbip r hr hreg hodd
  have hdeg : ∀ v : V, deg ends v ≤ r := fun v => (hreg v).le
  have hdens : ∀ X : Finset V, Odd X.card → 2 * (inducedEdges ends X).card ≤ r * (X.card - 1) :=
    density_of_odd_cut ends hloop r hreg (fun X hX => by
      have h1 := hodd X hX
      have heq : cutEdges ends X =
          Finset.univ.filter fun e => (∃ v, v ∈ ends e ∧ v ∈ X) ∧ ∃ v, v ∈ ends e ∧ v ∉ X := by
        ext e; simp [cutEdges]
      rw [heq]; exact h1)
  have hall : ∀ m : ℕ, ∀ φ : E → Option (Fin (r + 1)),
      IsProperPartial ends φ →
      (Finset.univ.filter fun e => φ e = none).card = m →
      ∃ ψ : E → Option (Fin (r + 1)), IsProperPartial ends ψ ∧ ∀ e : E, ψ e ≠ none := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro φ hφ hm
      by_cases h0 : m = 0
      · refine ⟨φ, hφ, fun e he => ?_⟩
        have hpos : 0 < (Finset.univ.filter fun e => φ e = none).card :=
          Finset.card_pos.mpr ⟨e, by simp [he]⟩
        omega
      · have hne : (Finset.univ.filter fun e => φ e = none).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨g, hgmem⟩ := hne
        have hg : φ g = none := (Finset.mem_filter.mp hgmem).2
        obtain ⟨χ, hχ, hlt⟩ := extend_partial ends hloop r hr hdeg hdens h1 h2 φ hφ g hg
        exact ih _ (hm ▸ hlt) χ hχ rfl
  let φ₀ : E → Option (Fin (r + 1)) := fun _ => none
  have hφ₀ : IsProperPartial ends φ₀ := by intro e₁ e₂ c _ _ h; simp [φ₀] at h
  obtain ⟨ψ, hψ, htotal⟩ := hall _ φ₀ hφ₀ rfl
  refine ⟨fun e => (ψ e).get (Option.isSome_iff_ne_none.mpr (htotal e)), ?_⟩
  intro e₁ e₂ hne hinc heq
  dsimp only at heq
  have h1s : ψ e₁ = some ((ψ e₁).get (Option.isSome_iff_ne_none.mpr (htotal e₁))) :=
    (Option.some_get _).symm
  have h2s : ψ e₂ = some ((ψ e₂).get (Option.isSome_iff_ne_none.mpr (htotal e₂))) :=
    (Option.some_get _).symm
  rw [← heq] at h2s
  exact hψ e₁ e₂ _ hne hinc h1s h2s

end OMA.R_opg_seymours_r_graph_conjecture_R3_H2_R1
