import OMAReductions.R_Erdos60_erdos_60_R1_H2_R1

/-!
An extremal C₄-free spanning subgraph leaves exactly one extra edge.
Each length-three path between its endpoints gives a distinct ordered cycle.
Otherwise every C₄-free spanning subgraph loses at least two edges.
-/

namespace OMA.R_Erdos60_erdos_60_R1_H2_R1_H2_R1

open Finset SimpleGraph

/-- Extract the extra edge and certify extremality by the forbidden graph bound. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G J : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel J.Adj],
    J ≤ G → (cycleGraph 4).Free J →
    extremalNumber n (cycleGraph 4) ≤ J.edgeFinset.card →
    G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
    J.edgeFinset.card = extremalNumber n (cycleGraph 4) ∧
      ∃ a b : Fin n, G.Adj a b ∧ ¬ J.Adj a b

/-- Uniform lower bound for length-three paths across nonedges of extremizers. -/
def H2 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (J : SimpleGraph (Fin n)) [DecidableRel J.Adj],
      (cycleGraph 4).Free J → J.edgeFinset.card = extremalNumber n (cycleGraph 4) →
      ∀ a b : Fin n, a ≠ b → ¬ J.Adj a b →
        n ≤ K * (univ.filter fun p : Fin n × Fin n =>
          J.Adj a p.1 ∧ J.Adj p.1 p.2 ∧ J.Adj p.2 b).card ^ 2

/-- The case where every single edge deletion still leaves a four-cycle. -/
def H3 : Prop :=
  ∃ K N : ℕ, 1 ≤ K ∧ ∀ n : ℕ, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      let U := ((univ : Finset (Fin n)).offDiag.filter fun p =>
        (G.neighborFinset p.1 ∩ G.neighborFinset p.2).Nonempty).card
      let P := ∑ y, (G.degree y * G.degree y - G.degree y)
      let T := (Finset.univ.filter fun t : Fin n × Fin n × Fin n × Fin n =>
        t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2 ∧
        G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧
        G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1).card
      G.edgeFinset.card = extremalNumber n (cycleGraph 4) + 1 →
      P ≤ U + n.sqrt / 2 →
      (∀ J : SimpleGraph (Fin n), ∀ [DecidableRel J.Adj], J ≤ G →
        (cycleGraph 4).Free J → J.edgeFinset.card < extremalNumber n (cycleGraph 4)) → n ≤ K * T ^ 2

theorem main : H1 → H2 → H3 → OMA.R_Erdos60_erdos_60_R1_H2_R1.H2 := by
  classical
  intro extract paths robust
  obtain ⟨A, M, hA, hp⟩ := paths
  obtain ⟨B, L, _, hr⟩ := robust
  refine ⟨max A B, max M L, hA.trans (le_max_left _ _), ?_⟩
  intro n hn G inst U P T he hs
  by_cases h : ∀ J : SimpleGraph (Fin n), ∀ [DecidableRel J.Adj], J ≤ G →
      (cycleGraph 4).Free J → J.edgeFinset.card < extremalNumber n (cycleGraph 4)
  · exact (hr n (le_trans (le_max_right _ _) hn) G he hs h).trans
      (Nat.mul_le_mul_right _ (le_max_right _ _))
  push Not at h
  obtain ⟨J, dec, hJG, hf, hj⟩ := h
  have hf : (cycleGraph 4).Free J := fun ⟨c⟩ => hf.false c
  obtain ⟨hc, a, b, hab, hnab⟩ := extract n G J hJG hf hj he
  have bound := hp n (le_trans (le_max_left _ _) hn) J hf hc a b hab.ne hnab
  refine bound.trans (Nat.mul_le_mul (le_max_left _ _) (Nat.pow_le_pow_left ?_ 2))
  apply Finset.card_le_card_of_injOn (fun p => (a, p.1, p.2, b))
  · intro p hmem
    obtain ⟨_, hx, hy, hz⟩ := mem_filter.mp hmem
    have ha : a ≠ p.2 := fun e => hnab (e.symm ▸ hz)
    have hb : p.1 ≠ b := fun e => hnab (e ▸ hx)
    exact mem_filter.mpr ⟨mem_univ _, hx.ne, ha, hab.ne, hy.ne, hb, hz.ne,
      hJG hx, hJG hy, hJG hz, hab.symm⟩
  · intro p _ q _ eq
    exact Prod.ext (congrArg (fun t => t.2.1) eq) (congrArg (fun t => t.2.2.1) eq)

end OMA.R_Erdos60_erdos_60_R1_H2_R1_H2_R1
