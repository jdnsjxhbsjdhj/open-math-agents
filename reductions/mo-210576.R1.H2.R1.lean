import OMAReductions.R_mo_210576_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
An antisymmetric edge labelling over the integers modulo three gives each vertex
incoming sum two. A labelling of minimum support has acyclic support, since a
shift around a cycle of used edges can cancel an edge without adding any.

The remaining question is whether every forest-supported labelling above the
budget of two edges per three vertices has a labelling with fewer used edges.
-/

namespace OMA.R_mo_210576_R1_H2_R1

open OMA.S_mo_210576
open scoped BigOperators

/-- The signed edge count of a walk. On a trail each traversed edge has nonzero value. -/
theorem walkFlux {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableEq V] {a b : V} (p : G.Walk a b) :
    ∃ f : V → V → ZMod 3,
      (∀ u v, f v u = -f u v) ∧
      (∀ v, ∑ u, f u v = (if v = b then 1 else 0) - (if v = a then 1 else 0)) ∧
      (∀ u v, f u v ≠ 0 → s(u, v) ∈ p.edges) ∧
      (p.IsTrail → ∀ u v, s(u, v) ∈ p.edges → f u v ≠ 0) := by
  induction p with
  | nil => exact ⟨fun _ _ => 0, by simp⟩
  | @cons a b c hab p ih =>
    obtain ⟨f, fSkew, fSum, fSupport, fTrail⟩ := ih
    let step (u v : V) : ZMod 3 :=
      (if u = a ∧ v = b then 1 else 0) - (if u = b ∧ v = a then 1 else 0)
    have stepSkew (u v : V) : step v u = -step u v := by
      simp only [step, and_comm (a := v = a), and_comm (a := v = b), neg_sub]
    have stepSum (v : V) :
        ∑ u, step u v = (if v = b then 1 else 0) - (if v = a then 1 else 0) := by
      unfold step
      rw [Finset.sum_sub_distrib]
      congr 1
      · by_cases h : v = b <;> simp [h]
      · by_cases h : v = a <;> simp [h]
    have stepSupport (u v : V) : step u v ≠ 0 ↔ s(u, v) = s(a, b) := by
      rw [Sym2.eq_iff]
      by_cases h₁ : u = a ∧ v = b
      · rcases h₁ with ⟨rfl, rfl⟩
        simp [step, hab.ne]
      · by_cases h₂ : u = b ∧ v = a
        · rcases h₂ with ⟨rfl, rfl⟩
          simp [step, hab.ne.symm]
        · simp [step, h₁, h₂]
    refine ⟨fun u v => step u v + f u v, ?_, ?_, ?_, ?_⟩
    · intro u v
      change step v u + f v u = _
      rw [stepSkew, fSkew, neg_add]
    · intro v
      rw [Finset.sum_add_distrib, stepSum, fSum]
      abel
    · intro u v h
      by_cases hStep : step u v = 0
      · exact List.mem_cons_of_mem _ (fSupport u v (by simpa [hStep] using h))
      · exact List.mem_cons.mpr (Or.inl ((stepSupport u v).mp hStep))
    · intro hTrail u v hu
      obtain ⟨hTail, hEdge⟩ := (SimpleGraph.Walk.isTrail_cons hab p).mp hTrail
      rcases List.mem_cons.mp hu with he | he
      · change s(u, v) = s(a, b) at he
        have hf : f u v = 0 := by
          by_contra h
          apply hEdge
          rw [← he]
          exact fSupport u v h
        simpa [hf] using (stepSupport u v).mpr he
      · have hs : step u v = 0 := by
          by_contra h
          apply hEdge
          rw [← (stepSupport u v).mp h]
          exact he
        simpa [hs] using fTrail hTail u v he

private theorem twiceSize {V : Type} [Fintype V] (f : V → V → ZMod 3)
    (skew : ∀ u v, f v u = -f u v) :
    (∑ v, ∑ u, if f v u ≠ 0 then (1 : ℕ) else 0) =
      2 * ∑ v, (Finset.univ.filter fun u => f v u = 1).card := by
  have pointwise (v u : V) :
      (if f v u ≠ 0 then (1 : ℕ) else 0) =
        (if f v u = 1 then 1 else 0) + (if f u v = 1 then 1 else 0) := by
    rw [skew v u]
    generalize f v u = z
    fin_cases z <;> decide +kernel
  have swap : (∑ v, ∑ u, if f u v = 1 then (1 : ℕ) else 0) =
      ∑ v, ∑ u, if f v u = 1 then (1 : ℕ) else 0 := Finset.sum_comm
  calc
    _ = (∑ v, ∑ u, if f v u = 1 then (1 : ℕ) else 0) +
        (∑ v, ∑ u, if f u v = 1 then (1 : ℕ) else 0) := by
      simp only [pointwise, Finset.sum_add_distrib]
    _ = _ := by
      rw [swap]
      simp only [Finset.sum_boole, Nat.cast_id, two_mul]

private theorem acyclicOfMinimal {V : Type} [Fintype V]
    (f : V → V → ZMod 3)
    (fSkew : ∀ u v, f v u = -f u v)
    (minimal : ∀ g : V → V → ZMod 3,
      (∀ u v, g u v ≠ 0 → f u v ≠ 0) →
      (∀ u v, g v u = -g u v) →
      (∀ v, ∑ u, g u v = ∑ u, f u v) →
      (∑ v, (Finset.univ.filter fun u => f v u = 1).card) ≤
        ∑ v, (Finset.univ.filter fun u => g v u = 1).card) :
    (SimpleGraph.fromRel (fun u v => f u v ≠ 0)).IsAcyclic := by
  classical
  let S := SimpleGraph.fromRel (fun u v => f u v ≠ 0)
  have hS (u v : V) (h : S.Adj u v) : f u v ≠ 0 := by
    rcases ((SimpleGraph.fromRel_adj _ _ _).mp h).2 with hu | hv
    · exact hu
    · rw [fSkew, neg_ne_zero] at hv
      exact hv
  intro a p cycle
  obtain ⟨k, kSkew, kSum, kSupport, kTrail⟩ := walkFlux p
  have kAdj (u v : V) (h : k u v ≠ 0) : S.Adj u v :=
    (SimpleGraph.mem_edgeSet S).mp (p.edges_subset_edgeSet (kSupport u v h))
  let d := p.firstDart cycle.not_nil
  have edgeMem : s(d.fst, d.snd) ∈ p.edges :=
    List.mem_map.mpr ⟨d, p.firstDart_mem_darts _, rfl⟩
  have kNonzero : k d.fst d.snd ≠ 0 := kTrail cycle.isTrail _ _ edgeMem
  let scale := f d.fst d.snd / k d.fst d.snd
  let g (u v : V) := f u v - scale * k u v
  have subset (u v : V) (h : g u v ≠ 0) : f u v ≠ 0 := by
    by_contra! hz
    have hk : k u v = 0 := by
      by_contra hkn
      exact hS u v (kAdj u v hkn) hz
    exact h (by simp [g, hz, hk])
  have gSkew (u v : V) : g v u = -g u v := by
    dsimp only [g]
    rw [fSkew, kSkew, mul_neg, neg_sub]
    abel
  have gSum (v : V) : ∑ u, g u v = ∑ u, f u v := by
    dsimp only [g]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, kSum, sub_self, mul_zero, sub_zero]
  have gZero : g d.fst d.snd = 0 := by
    dsimp only [g, scale]
    rw [div_mul_cancel₀ _ kNonzero, sub_self]
  have lePair (u v : V) : (if g u v ≠ 0 then (1 : ℕ) else 0) ≤
      (if f u v ≠ 0 then 1 else 0) := by
    by_cases h : g u v ≠ 0
    · simp [h, subset u v h]
    · simp [h]
  have hStrictPair : (if g d.fst d.snd ≠ 0 then (1 : ℕ) else 0) <
      (if f d.fst d.snd ≠ 0 then 1 else 0) := by
    simp [gZero, hS _ _ d.adj]
  have strict :
      (∑ v, ∑ u, if g v u ≠ 0 then (1 : ℕ) else 0) <
      ∑ v, ∑ u, if f v u ≠ 0 then (1 : ℕ) else 0 :=
    Finset.sum_lt_sum (fun v _ => Finset.sum_le_sum fun u _ => lePair v u)
      ⟨d.fst, Finset.mem_univ _, Finset.sum_lt_sum (fun u _ => lePair d.fst u)
        ⟨d.snd, Finset.mem_univ _, hStrictPair⟩⟩
  rw [twiceSize _ gSkew, twiceSize _ fSkew] at strict
  have hMin := minimal g subset gSkew gSum
  omega

/-- A balance exists with constant incoming sum two modulo three. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.Connected →
    3 ∣ Fintype.card V → ∃ f : V → V → ZMod 3,
      ((∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v)) ∧
      ∀ v, ∑ u, f u v = 2

/-- An over-budget balance with acyclic support can be improved. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ThreeConnected G → 3 ∣ Fintype.card V →
    (¬ ∃ p : ℕ → V, (∀ v : V, ∃! i : ℕ, i < Fintype.card V ∧ p i = v) ∧
      ∀ i : ℕ, i + 1 < Fintype.card V → G.Adj (p i) (p (i + 1))) →
    let balanced (f : V → V → ZMod 3) :=
      ((∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v)) ∧
      ∀ v, ∑ u, f u v = 2
    let size (f : V → V → ZMod 3) := ∑ v, (Finset.univ.filter fun u => f v u = 1).card
    ∀ f, balanced f →
      (SimpleGraph.fromRel (fun u v => f u v ≠ 0)).IsAcyclic →
      2 * Fintype.card V < 3 * size f →
      ∃ g, balanced g ∧ size g < size f

/-- A balance within budget decodes to a factor in a cubic graph. -/
def H3 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree 3 → ∀ f : V → V → ZMod 3,
      (((∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v)) ∧
        ∀ v, ∑ u, f u v = 2) →
      3 * (∑ v, (Finset.univ.filter fun u => f v u = 1).card) ≤ 2 * Fintype.card V →
      HasP3Factor G

theorem main : H1 → H2 → H3 → OMA.R_mo_210576_R1.H2 := by
  classical
  intro initial improve decode V _ _ G _ cubic connected div noPath
  have hEmpty := connected.2 ∅ (by simp)
  have hConn : G.Connected := by
    apply hEmpty.map (SimpleGraph.Embedding.induce _).toHom
    intro v
    exact ⟨⟨v, by simp⟩, rfl⟩
  obtain ⟨f, hf⟩ := initial V G hConn div
  let balanced (f : V → V → ZMod 3) :=
    ((∀ u v, f u v ≠ 0 → G.Adj u v) ∧ (∀ u v, f v u = -f u v)) ∧
    ∀ v, ∑ u, f u v = 2
  let size (f : V → V → ZMod 3) := ∑ v, (Finset.univ.filter fun u => f v u = 1).card
  let P (k : ℕ) := ∃ g, balanced g ∧ size g = k
  have hex : ∃ k, P k := ⟨size f, f, hf, rfl⟩
  obtain ⟨g, hg, hsize⟩ := Nat.find_spec hex
  have minimal : ∀ g', balanced g' → size g ≤ size g' := by
    intro g' hg'
    rw [hsize]
    exact Nat.find_min' hex ⟨g', hg', rfl⟩
  have forest : (SimpleGraph.fromRel (fun u v => g u v ≠ 0)).IsAcyclic := by
    apply acyclicOfMinimal g hg.1.2
    intro f' hSupport hSkew hSum
    exact minimal f' ⟨⟨fun u v h => hg.1.1 u v (hSupport u v h),
      hSkew⟩, fun v => (hSum v).trans (hg.2 v)⟩
  apply decode V G cubic g hg
  by_contra! hOver
  obtain ⟨g', hg', hlt⟩ :=
    improve V G cubic connected div noPath g hg forest hOver
  exact (Nat.not_lt_of_ge (minimal g' hg')) hlt

end OMA.R_mo_210576_R1_H2_R1
