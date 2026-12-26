import OMAReductions.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1

-- Reduction Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H1.R2 of step Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H1
-- Credit: @marksbuild

namespace OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R2

open Finset SimpleGraph
open scoped Classical

/- Complete the core to a maximal triangle-free graph on its own 23 vertices.
The two outside vertices play no role in maximality. No edge budget is imposed
on the completion. Split at minimum degree 8, the first integer above 23/3.
An expensive completion can still be used if it maps to the five-cycle:
apply the averaging bound to the original graph, not its completion. -/

def H1 : Prop := ∀ U : Finset (Fin 25), U.card = 23 →
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  (∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → K.Adj x y) →
    ∀ x ∈ U, ∀ y ∈ U, K.Adj x y → G.Adj x y) →
  (∃ x ∈ U, (∑ y ∈ U, if G.Adj x y then 1 else 0 : ℕ) ≤ 7) →
  (∃ c : Fin 25 → Bool, (∑ x ∈ U, ∑ y ∈ U, if G.Adj x y ∧ c x = c y then 1 else 0 : ℕ) ≤ 38) ∨
  (∃ g : Fin 25 → Fin 5, ∀ x y, x ∈ U → y ∈ U → G.Adj x y →
    g x + 1 = g y ∨ g y + 1 = g x)

def H2 : Prop := ∀ U : Finset (Fin 25), U.card = 23 →
  ∀ G : SimpleGraph (Fin 25), G.CliqueFree 3 →
  (∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
    (∀ x ∈ U, ∀ y ∈ U, G.Adj x y → K.Adj x y) →
    ∀ x ∈ U, ∀ y ∈ U, K.Adj x y → G.Adj x y) →
  (∀ x ∈ U, 8 ≤ (∑ y ∈ U, if G.Adj x y then 1 else 0 : ℕ)) →
  (∃ c : Fin 25 → Bool, (∑ x ∈ U, ∑ y ∈ U, if G.Adj x y ∧ c x = c y then 1 else 0 : ℕ) ≤ 38) ∨
  (∃ g : Fin 25 → Fin 5, ∀ x y, x ∈ U → y ∈ U → G.Adj x y →
    g x + 1 = g y ∨ g y + 1 = g x)


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebe85fe0a757731705957084d5dfae1be0f1c563/reductions/Erdos23.erdos_23.variants.n5.R3.H2.R1.H2.R1.H1.R1.lean#L42 (via LTS Wiki)
lemma c5_edge_mono_count (a b : Fin 5)
    (hab : a + 1 = b ∨ b + 1 = a) :
    (∑ i : Fin 5,
      if decide (a = i ∨ a = i + 2) = decide (b = i ∨ b = i + 2)
      then (1 : ℕ) else 0) = 1 := by
  decide +revert

theorem c5_hom_cut_bounds (G : SimpleGraph (Fin 25))
    (U : Finset (Fin 25)) (g : Fin 25 → Fin 5)
    (hhom : ∀ u v, u ∈ U → v ∈ U → G.Adj u v →
      g u + 1 = g v ∨ g v + 1 = g u) :
    ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 174 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 38) ∧
    ((∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 : ℕ) ≤ 198 →
      ∃ c : Fin 25 → Bool,
        (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v ∧ c u = c v then 1 else 0 : ℕ) ≤ 40) := by
  classical
  let paint (i : Fin 5) (u : Fin 25) : Bool := decide (g u = i ∨ g u = i + 2)
  let cost (i : Fin 5) : ℕ :=
    ∑ u ∈ U, ∑ v ∈ U,
      if G.Adj u v ∧ paint i u = paint i v then 1 else 0
  have hsum : (∑ i : Fin 5, cost i) =
      ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 := by
    calc
      _ = ∑ i : Fin 5, ∑ u ∈ U, ∑ v ∈ U,
          if G.Adj u v ∧ paint i u = paint i v then 1 else 0 := by
        simp only [cost]
      _ = ∑ u ∈ U, ∑ i : Fin 5, ∑ v ∈ U,
          if G.Adj u v ∧ paint i u = paint i v then 1 else 0 := by
        exact Finset.sum_comm (s := (univ : Finset (Fin 5))) (t := U)
          (f := fun i u => ∑ v ∈ U,
            if G.Adj u v ∧ paint i u = paint i v then 1 else 0)
      _ = ∑ u ∈ U, ∑ v ∈ U, ∑ i : Fin 5,
          if G.Adj u v ∧ paint i u = paint i v then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        exact Finset.sum_comm (s := (univ : Finset (Fin 5))) (t := U)
          (f := fun i v => if G.Adj u v ∧ paint i u = paint i v then 1 else 0)
      _ = ∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro u hu
        apply Finset.sum_congr rfl
        intro v hv
        by_cases hadj : G.Adj u v
        · have hcount := c5_edge_mono_count (g u) (g v) (hhom u v hu hv hadj)
          simp only [hadj, true_and, paint]
          simpa using hcount
        · simp [hadj]
  constructor
  · intro hvol
    by_contra hnone
    have hgt (i : Fin 5) : 38 < cost i := by
      by_contra h
      exact hnone ⟨paint i, by simpa [cost, paint] using h⟩
    have hlow : 5 * 39 ≤ ∑ i : Fin 5, cost i := by
      calc
        5 * 39 = ∑ i : Fin 5, 39 := by norm_num
        _ ≤ ∑ i : Fin 5, cost i :=
          Finset.sum_le_sum (fun i _ => Nat.succ_le_of_lt (hgt i))
    rw [hsum] at hlow
    omega
  · intro hvol
    by_contra hnone
    have hgt (i : Fin 5) : 40 < cost i := by
      by_contra h
      exact hnone ⟨paint i, by simpa [cost, paint] using h⟩
    have hlow : 5 * 41 ≤ ∑ i : Fin 5, cost i := by
      calc
        5 * 41 = ∑ i : Fin 5, 41 := by norm_num
        _ ≤ ∑ i : Fin 5, cost i :=
          Finset.sum_le_sum (fun i _ => Nat.succ_le_of_lt (hgt i))
    rw [hsum] at hlow
    omega

theorem main : H1 → H2 → OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1.H1 := by
  intro low high G hG U hU
  let edges := fun K : SimpleGraph (Fin 25) =>
    {p : Fin 25 × Fin 25 | p.1 ∈ U ∧ p.2 ∈ U ∧ K.Adj p.1 p.2}
  let S := {K : SimpleGraph (Fin 25) | K.CliqueFree 3 ∧ edges G ⊆ edges K}
  have start : G ∈ S := ⟨hG, Set.Subset.rfl⟩
  obtain ⟨M, hM, hmax⟩ := Set.Finite.exists_maximalFor' edges S
    (Set.toFinite _) ⟨G, start⟩
  have sub : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → M.Adj x y := by
    intro x hx y hy a
    exact (hM.2 (show (x,y) ∈ edges G from ⟨hx,hy,a⟩)).2.2
  have sat : ∀ K : SimpleGraph (Fin 25), K.CliqueFree 3 →
      (∀ x ∈ U, ∀ y ∈ U, M.Adj x y → K.Adj x y) →
      ∀ x ∈ U, ∀ y ∈ U, K.Adj x y → M.Adj x y := by
    intro K hK ext x hx y hy a
    have le : edges M ⊆ edges K := by
      rintro ⟨u,v⟩ ⟨hu,hv,adj⟩
      exact ⟨hu,hv,ext u hu v hv adj⟩
    have rev : edges K ⊆ edges M := hmax (show K ∈ S from ⟨hK,hM.2.trans le⟩) le
    exact (rev (show (x,y) ∈ edges K from ⟨hx,hy,a⟩)).2.2
  have casesM :
      (∃ c : Fin 25 → Bool, (∑ x ∈ U, ∑ y ∈ U, if M.Adj x y ∧ c x = c y then 1 else 0 : ℕ) ≤ 38) ∨
      (∃ g : Fin 25 → Fin 5, ∀ x y, x ∈ U → y ∈ U → M.Adj x y →
        g x + 1 = g y ∨ g y + 1 = g x) := by
    by_cases small : ∃ x ∈ U, (∑ y ∈ U, if M.Adj x y then 1 else 0 : ℕ) ≤ 7
    · exact low U hU M hM.1 sat small
    · apply high U hU M hM.1 sat
      intro x hx
      exact Nat.lt_of_not_ge (fun h => small ⟨x,hx,h⟩)
  rcases casesM with ⟨c,hc⟩ | ⟨g,hg⟩
  · have cut : (∑ x ∈ U, ∑ y ∈ U, if G.Adj x y ∧ c x = c y then 1 else 0 : ℕ) ≤ 38 := by
      refine le_trans (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_) hc
      by_cases h : G.Adj x y ∧ c x = c y
      · rw [if_pos h, if_pos (And.intro (sub x hx y hy h.1) h.2)]
      · rw [if_neg h]
        exact Nat.zero_le _
    exact ⟨fun _ => ⟨c,cut⟩, fun _ => ⟨c,cut.trans (by decide)⟩⟩
  · exact c5_hom_cut_bounds G U g (fun x y hx hy a => hg x y hx hy (sub x hx y hy a))

end OMA.R_Erdos23_erdos_23_variants_n5_R3_H2_R1_H2_R1_H1_R2
