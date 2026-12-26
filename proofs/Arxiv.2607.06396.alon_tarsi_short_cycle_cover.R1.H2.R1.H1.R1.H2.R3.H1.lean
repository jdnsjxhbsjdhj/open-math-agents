-- Credit: @bigdegenenergy
import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3

-- Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2.R3.H1
-- Credit: @longvvy

/-!
# Nowhere-zero 4-flows for bridgeless subcubic graphs with at most 8 degree-3 vertices

Every bridgeless finite simple subcubic graph with at most 8 vertices of degree 3 admits a
nowhere-zero `ZMod 2 × ZMod 2`-flow, equivalently a covering of its edge set by two even edge sets.

We work with finite multigraphs (`MGraph V E`, given by endpoint maps `src, dst : E → V`) under the
cut characterization of bridgelessness (no cut of size 1). By strong induction on `|E| + |V|`:
1. Delete loops (each lies at a degree-2 vertex and receives any nonzero flow).
2. Delete isolated vertices (degree 0); degree-1 vertices are impossible by bridgelessness.
3. Smooth degree-2 vertices (repurposing one incident edge to connect the two neighbors).
4. Eliminate triple edges and reduce double edges.
5. Contract triangles in the resulting simple 3-regular graph.
6. What remains is a triangle-free simple 3-regular graph on at most 8 vertices, which is empty,
   `K_{3,3}` (6 vertices), the 3-cube `Q_3` (8 vertices), or the Möbius ladder `M_8` (8 vertices),
   each of which has an explicit nowhere-zero `ZMod 2 × ZMod 2`-flow.
-/

open Finset SimpleGraph

namespace OMA.Proof_AlonTarsi_Subcubic8

abbrev V4 := ZMod 2 × ZMod 2

private lemma v4_add_self (x : V4) : x + x = 0 := by
  fin_cases x <;> decide

private lemma v4_ne_zero_fst_or_snd (x : V4) (hx : x ≠ 0) : x.1 = 1 ∨ x.2 = 1 := by
  decide +revert

private lemma v4_exists_triple (x : V4) (hx : x ≠ 0) :
    ∃ y z : V4, y ≠ 0 ∧ z ≠ 0 ∧ x + y + z = 0 := by
  fin_cases x
  · exact absurd rfl hx
  · exact ⟨(1, 0), (1, 1), by decide, by decide, by decide⟩
  · exact ⟨(0, 1), (1, 1), by decide, by decide, by decide⟩
  · exact ⟨(1, 0), (0, 1), by decide, by decide, by decide⟩

private lemma zmod2_eq_ite (x : ZMod 2) : x = if x = 1 then (1 : ZMod 2) else 0 := by
  decide +revert

private lemma sum_zmod2_eq_zero_iff_even {α : Type*} [DecidableEq α] (s : Finset α)
    (g : α → ZMod 2) :
    (∑ a ∈ s, g a = 0) ↔ Even (s.filter (fun a => g a = 1)).card := by
  have hsum : ∑ a ∈ s, g a = ((s.filter (fun a => g a = 1)).card : ZMod 2) := by
    calc ∑ a ∈ s, g a
        = ∑ a ∈ s, (if g a = 1 then (1 : ZMod 2) else 0) :=
            sum_congr rfl (fun a _ => zmod2_eq_ite (g a))
      _ = ((s.filter (fun a => g a = 1)).card : ZMod 2) := by rw [Finset.sum_boole]
  rw [hsum, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma sum_fintype_split {α M : Type*} [Fintype α] [AddCommMonoid M]
    (P : α → Prop) [DecidablePred P] (g : α → M) :
    (∑ a : {a : α // P a}, g a.1) + (∑ a ∈ univ.filter (fun a => ¬ P a), g a) = ∑ a : α, g a := by
  classical
  have h1 : (∑ a : {a : α // P a}, g a.1) = ∑ a ∈ univ.filter P, g a :=
    (Finset.sum_subtype (univ.filter P) (fun x => by simp) g).symm
  rw [h1, Finset.sum_filter_add_sum_filter_not]

private lemma card_subtype_lt_of_not {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] (a₀ : α) (ha₀ : ¬ P a₀) :
    Fintype.card {a : α // P a} < Fintype.card α := by
  rw [Fintype.card_subtype]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun h => by
      have : a₀ ∈ univ.filter P := by rw [h]; exact mem_univ a₀
      exact ha₀ (mem_filter.mp this).2⟩)

private lemma mem_image_val_iff {α : Type*} [DecidableEq α] {P : α → Prop}
    (A' : Finset {a : α // P a}) (x : {a : α // P a}) :
    x.1 ∈ A'.image Subtype.val ↔ x ∈ A' :=
  ⟨fun h => by obtain ⟨y, hy, hyx⟩ := mem_image.mp h; exact (Subtype.ext hyx) ▸ hy,
   fun h => mem_image.mpr ⟨x, h, rfl⟩⟩

private lemma filter_not_ne2 {α : Type*} [Fintype α] [DecidableEq α] (a b : α) :
    univ.filter (fun x : α => ¬ (x ≠ a ∧ x ≠ b)) = {a, b} := by
  ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> simp [h1, h2]

private lemma filter_not_ne3 {α : Type*} [Fintype α] [DecidableEq α] (a b c : α) :
    univ.filter (fun x : α => ¬ (x ≠ a ∧ x ≠ b ∧ x ≠ c)) = {a, b, c} := by
  ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : x = c <;> simp [h1, h2, h3]

private lemma filter_not_ne4 {α : Type*} [Fintype α] [DecidableEq α] (a b c d : α) :
    univ.filter (fun x : α => ¬ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d)) = {a, b, c, d} := by
  ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : x = c <;> by_cases h4 : x = d <;>
    simp [h1, h2, h3, h4]

/-- A finite multigraph with vertex type `V` and edge type `E`. -/
structure MGraph (V E : Type) where
  src : E → V
  dst : E → V

section MGraphDefs

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def MGraph.incDeg (G : MGraph V E) (e : E) (v : V) : ℕ :=
  (if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)

def MGraph.deg (G : MGraph V E) (v : V) : ℕ :=
  ∑ e : E, G.incDeg e v

def MGraph.incFlow (G : MGraph V E) (f : E → V4) (e : E) (v : V) : V4 :=
  (if G.src e = v then f e else 0) + (if G.dst e = v then f e else 0)

def MGraph.netFlow (G : MGraph V E) (f : E → V4) (v : V) : V4 :=
  ∑ e : E, G.incFlow f e v

def MGraph.crosses (G : MGraph V E) (A : Finset V) (e : E) : Prop :=
  (G.src e ∈ A) ≠ (G.dst e ∈ A)

instance (G : MGraph V E) (A : Finset V) (e : E) : Decidable (G.crosses A e) := by
  unfold MGraph.crosses; infer_instance

def MGraph.cutCard (G : MGraph V E) (A : Finset V) : ℕ :=
  ∑ e : E, if G.crosses A e then 1 else 0

def MGraph.IsBridgeless (G : MGraph V E) : Prop :=
  ∀ A : Finset V, G.cutCard A ≠ 1

def MGraph.HasNZ4Flow (G : MGraph V E) : Prop :=
  ∃ f : E → V4, (∀ e, f e ≠ 0) ∧ (∀ v, G.netFlow f v = 0)

def MGraph.other (G : MGraph V E) (e : E) (v : V) : V :=
  if G.src e = v then G.dst e else G.src e

end MGraphDefs

private lemma incDeg_eq_zero_of_ne {V E : Type} [DecidableEq V] (G : MGraph V E) (e : E) (v : V)
    (hs : G.src e ≠ v) (hd : G.dst e ≠ v) : G.incDeg e v = 0 := by
  simp [MGraph.incDeg, hs, hd]

private lemma incFlow_eq_zero_of_ne {V E : Type} [DecidableEq V] (G : MGraph V E) (f : E → V4)
    (e : E) (v : V) (hs : G.src e ≠ v) (hd : G.dst e ≠ v) : G.incFlow f e v = 0 := by
  simp [MGraph.incFlow, hs, hd]

private lemma incDeg_le_one_of_loopless {V E : Type} [DecidableEq V] (G : MGraph V E)
    (hl : ∀ e, G.src e ≠ G.dst e) (e : E) (v : V) : G.incDeg e v ≤ 1 := by
  have h := hl e
  unfold MGraph.incDeg
  split_ifs <;> simp_all

private lemma incDeg_eq_one_iff_of_loopless {V E : Type} [DecidableEq V] (G : MGraph V E)
    (hl : ∀ e, G.src e ≠ G.dst e) (e : E) (v : V) :
    G.incDeg e v = 1 ↔ G.src e = v ∨ G.dst e = v := by
  have h := hl e
  unfold MGraph.incDeg
  split_ifs <;> simp_all

private lemma incFlow_of_incDeg_eq_one {V E : Type} [DecidableEq V] (G : MGraph V E)
    (hl : ∀ e, G.src e ≠ G.dst e) (f : E → V4) (e : E) (v : V) (h1 : G.incDeg e v = 1) :
    G.incFlow f e v = f e := by
  have h := hl e
  unfold MGraph.incDeg at h1
  unfold MGraph.incFlow
  split_ifs at h1 ⊢ <;> simp_all

private lemma incFlow_of_incDeg_eq_zero {V E : Type} [DecidableEq V] (G : MGraph V E)
    (f : E → V4) (e : E) (v : V) (h0 : G.incDeg e v = 0) : G.incFlow f e v = 0 := by
  unfold MGraph.incDeg at h0
  unfold MGraph.incFlow
  split_ifs at h0 ⊢ <;> simp_all

private lemma other_ne_of_loopless {V E : Type} [DecidableEq V] (G : MGraph V E)
    (hl : ∀ e, G.src e ≠ G.dst e) (e : E) (v : V) (hv : G.src e = v ∨ G.dst e = v) :
    G.other e v ≠ v := by
  have h := hl e
  unfold MGraph.other
  rcases hv with hs | hd
  · simp only [hs, ↓reduceIte]
    exact fun h' => h (hs.trans h'.symm)
  · split_ifs with hs
    · exact absurd (hs.trans hd.symm) h
    · exact hs

private lemma sym2_other_eq {V E : Type} [DecidableEq V] (G : MGraph V E) (e : E) (v : V)
    (hv : G.src e = v ∨ G.dst e = v) :
    s(v, G.other e v) = s(G.src e, G.dst e) := by
  unfold MGraph.other
  rcases hv with hs | hd
  · simp [hs]
  · split_ifs with hs
    · simp [hs]
    · rw [← hd, Sym2.eq_swap]

private lemma incDeg_other_eq {V E : Type} [DecidableEq V] (G : MGraph V E)
    (hl : ∀ e, G.src e ≠ G.dst e) (e : E) (v w : V)
    (hv : G.src e = v ∨ G.dst e = v) (hw : w ≠ v) :
    G.incDeg e w = if G.other e v = w then 1 else 0 := by
  have h := hl e
  unfold MGraph.incDeg MGraph.other
  rcases hv with hs | hd
  · subst hs; simp [hw.symm]
  · subst hd
    have hs : G.src e ≠ G.dst e := h
    simp [hs, hw.symm]

private lemma incFlow_other_eq {V E : Type} [DecidableEq V] (G : MGraph V E)
    (hl : ∀ e, G.src e ≠ G.dst e) (f : E → V4) (e : E) (v w : V)
    (hv : G.src e = v ∨ G.dst e = v) (hw : w ≠ v) :
    G.incFlow f e w = if G.other e v = w then f e else 0 := by
  have h := hl e
  unfold MGraph.incFlow MGraph.other
  rcases hv with hs | hd
  · subst hs; simp [hw.symm]
  · subst hd
    have hs : G.src e ≠ G.dst e := h
    simp [hs, hw.symm]

private lemma crosses_other_iff {V E : Type} [DecidableEq V] (G : MGraph V E) (e : E) (v : V)
    (A : Finset V) (hv : G.src e = v ∨ G.dst e = v) :
    G.crosses A e ↔ ((v ∈ A) ≠ (G.other e v ∈ A)) := by
  unfold MGraph.crosses MGraph.other
  rcases hv with hs | hd
  · simp [hs]
  · split_ifs with hs
    · simp [hs]
    · simp [hd, iff_comm]

private lemma card_filter_inc_eq_deg {V E : Type} [DecidableEq V] [Fintype E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e) (v : V) :
    (univ.filter (fun e => G.src e = v ∨ G.dst e = v)).card = G.deg v := by
  unfold MGraph.deg
  rw [Finset.card_filter]
  apply sum_congr rfl
  intro e _
  have h := hl e
  unfold MGraph.incDeg
  split_ifs <;> simp_all

private lemma sum_deg_eq_two_mul_card {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    (G : MGraph V E) :
    ∑ v : V, G.deg v = 2 * Fintype.card E := by
  unfold MGraph.deg MGraph.incDeg
  rw [sum_comm]
  have h1 : ∀ e : E, ∑ v : V, ((if G.src e = v then 1 else 0) + (if G.dst e = v then 1 else 0)) = 2 := by
    intro e
    rw [sum_add_distrib]
    simp
  simp [h1, mul_comm]

private lemma deg_ne_one_of_bridgeless {V E : Type} [DecidableEq V] [Fintype E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e) (hbr : G.IsBridgeless) (v : V) :
    G.deg v ≠ 1 := by
  intro h1
  have hcut : G.cutCard {v} = G.deg v := by
    apply sum_congr rfl; intro e _
    have h := hl e
    unfold MGraph.crosses MGraph.incDeg
    simp only [mem_singleton]
    by_cases hs : G.src e = v
    · have hd : G.dst e ≠ v := fun hd => h (hs.trans hd.symm)
      simp [hs, hd]
    · by_cases hd : G.dst e = v
      · simp [hs, hd]
      · simp [hs, hd]
  exact hbr {v} (hcut.trans h1)

/- Base cases: concrete 3-edge-colorings of `K_{3,3}`, `Q_3`, and `M_8` -/

private def col3 : Fin 3 → V4 := ![(1, 0), (0, 1), (1, 1)]

private def adjK33 (i j : Fin 6) : Bool :=
  (i.val < 3 && 3 ≤ j.val) || (3 ≤ i.val && j.val < 3)

private def colK33 (i j : Fin 6) : V4 :=
  col3 ⟨(i.val + j.val) % 3, Nat.mod_lt _ (by omega)⟩

private lemma colK33_symm (i j : Fin 6) : colK33 i j = colK33 j i := by
  decide +revert

private lemma colK33_ne_zero (i j : Fin 6) (_ : adjK33 i j = true) : colK33 i j ≠ 0 := by
  decide +revert

private lemma colK33_sum (i : Fin 6) :
    (∑ j : Fin 6, if adjK33 i j = true then colK33 i j else 0) = 0 := by
  decide +revert

private def adjQ3 (i j : Fin 8) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 4 && (b == 5 || b == 6 || b == 7)) ||
  (a == 1 && (b == 6 || b == 7)) ||
  (a == 2 && (b == 5 || b == 7)) ||
  (a == 3 && (b == 5 || b == 6))

private def colQ3 (i j : Fin 8) : V4 :=
  let a := min i.val j.val
  let b := max i.val j.val
  if (a == 0 && b == 1) || (a == 4 && b == 5) || (a == 2 && b == 7) || (a == 3 && b == 6) then (1, 0)
  else if (a == 0 && b == 2) || (a == 4 && b == 6) || (a == 1 && b == 7) || (a == 3 && b == 5) then (0, 1)
  else (1, 1)

private lemma colQ3_symm (i j : Fin 8) : colQ3 i j = colQ3 j i := by
  decide +revert

private lemma colQ3_ne_zero (i j : Fin 8) (_ : adjQ3 i j = true) : colQ3 i j ≠ 0 := by
  decide +revert

private lemma colQ3_sum (i : Fin 8) :
    (∑ j : Fin 8, if adjQ3 i j = true then colQ3 i j else 0) = 0 := by
  decide +revert

private def adjM8 (i j : Fin 8) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  (a == 0 && (b == 1 || b == 2 || b == 3)) ||
  (a == 4 && b == 5) || (a == 5 && b == 6) || (a == 6 && b == 7) ||
  (a == 1 && (b == 5 || b == 7)) ||
  (a == 2 && (b == 4 || b == 6)) ||
  (a == 3 && (b == 4 || b == 7))

private def colM8 (i j : Fin 8) : V4 :=
  let a := min i.val j.val
  let b := max i.val j.val
  if (a == 0 && b == 1) || (a == 2 && b == 6) || (a == 3 && b == 7) || (a == 4 && b == 5) then (1, 0)
  else if (a == 0 && b == 2) || (a == 1 && b == 7) || (a == 3 && b == 4) || (a == 5 && b == 6) then (0, 1)
  else (1, 1)

private lemma colM8_symm (i j : Fin 8) : colM8 i j = colM8 j i := by
  decide +revert

private lemma colM8_ne_zero (i j : Fin 8) (_ : adjM8 i j = true) : colM8 i j ≠ 0 := by
  decide +revert

private lemma colM8_sum (i : Fin 8) :
    (∑ j : Fin 8, if adjM8 i j = true then colM8 i j else 0) = 0 := by
  decide +revert

/-- Transport a symmetric nowhere-zero coloring on `Fin n` to a simple `MGraph`. -/
private lemma hasNZ4Flow_of_equiv {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hsimp : ∀ e₁ e₂, s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂) → e₁ = e₂)
    {n : ℕ} (adjK : Fin n → Fin n → Bool) (colK : Fin n → Fin n → V4)
    (hsym : ∀ i j, colK i j = colK j i)
    (hne : ∀ i j, adjK i j = true → colK i j ≠ 0)
    (hsum : ∀ i, (∑ j : Fin n, if adjK i j = true then colK i j else 0) = 0)
    (eqv : V ≃ Fin n)
    (hadj : ∀ x y : V, (∃ e : E, s(G.src e, G.dst e) = s(x, y)) ↔ adjK (eqv x) (eqv y) = true) :
    G.HasNZ4Flow := by
  refine ⟨fun e => colK (eqv (G.src e)) (eqv (G.dst e)), ?_, ?_⟩
  · intro e
    exact hne _ _ ((hadj (G.src e) (G.dst e)).mp ⟨e, rfl⟩)
  · intro v
    unfold MGraph.netFlow
    have hfilt : ∑ e : E, G.incFlow (fun e => colK (eqv (G.src e)) (eqv (G.dst e))) e v =
        ∑ e ∈ univ.filter (fun e => G.src e = v ∨ G.dst e = v),
          colK (eqv v) (eqv (G.other e v)) := by
      rw [← Finset.sum_filter_of_ne (p := fun e => G.src e = v ∨ G.dst e = v)]
      · apply sum_congr rfl
        intro e he
        have hv : G.src e = v ∨ G.dst e = v := (mem_filter.mp he).2
        have h1 : G.incDeg e v = 1 := (incDeg_eq_one_iff_of_loopless G hl e v).mpr hv
        rw [incFlow_of_incDeg_eq_one G hl _ e v h1]
        unfold MGraph.other
        rcases hv with hs | hd
        · simp [hs]
        · split_ifs with hs
          · simp [hs]
          · rw [← hd, hsym]
      · intro e _ hne0
        by_contra h
        push Not at h
        exact hne0 (incFlow_eq_zero_of_ne G _ e v h.1 h.2)
    rw [hfilt]
    have hbij : ∑ e ∈ univ.filter (fun e => G.src e = v ∨ G.dst e = v),
        colK (eqv v) (eqv (G.other e v)) =
        ∑ j ∈ univ.filter (fun j : Fin n => adjK (eqv v) j = true), colK (eqv v) j := by
      apply Finset.sum_bij (fun e _ => eqv (G.other e v))
      · intro e he
        have hv := (mem_filter.mp he).2
        rw [mem_filter]
        refine ⟨mem_univ _, (hadj v (G.other e v)).mp ⟨e, (sym2_other_eq G e v hv).symm⟩⟩
      · intro e₁ he₁ e₂ he₂ heq
        have hv₁ := (mem_filter.mp he₁).2
        have hv₂ := (mem_filter.mp he₂).2
        have hoth : G.other e₁ v = G.other e₂ v := eqv.injective heq
        apply hsimp
        rw [← sym2_other_eq G e₁ v hv₁, ← sym2_other_eq G e₂ v hv₂, hoth]
      · intro j hj
        have haj : adjK (eqv v) j = true := (mem_filter.mp hj).2
        have haj' : adjK (eqv v) (eqv (eqv.symm j)) = true := by simpa using haj
        obtain ⟨e, he⟩ := (hadj v (eqv.symm j)).mpr haj'
        have hv : G.src e = v ∨ G.dst e = v := by
          have : v ∈ s(G.src e, G.dst e) := by rw [he]; simp
          simpa [eq_comm] using this
        have hoth : G.other e v = eqv.symm j := by
          have hs := sym2_other_eq G e v hv
          rw [he, Sym2.eq_iff] at hs
          rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact h2
          · exact absurd h2 (other_ne_of_loopless G hl e v hv)
        refine ⟨e, mem_filter.mpr ⟨mem_univ _, hv⟩, by simp [hoth]⟩
      · intro _ _; rfl
    rw [hbij, Finset.sum_filter]
    exact hsum (eqv v)

/- Classification of triangle-free 3-regular simple graphs on ≤ 8 vertices -/

private noncomputable def equivOfFin {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Fin n → V) (hinj : Function.Injective f) (hcard : Fintype.card V = n) : V ≃ Fin n :=
  (Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)).symm

private lemma equivOfFin_apply {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (f : Fin n → V) (hinj : Function.Injective f) (hcard : Fintype.card V = n) (i : Fin n) :
    equivOfFin f hinj hcard (f i) = i := by
  simp [equivOfFin]

/-- Fast helper for `adj_iff` on symmetric concrete graphs: only verify upper triangle `i < j`. -/
private lemma adj_iff_of_upper {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}
    (H : SimpleGraph V) (adjK : Fin n → Fin n → Bool)
    (hKsym : ∀ i j, adjK i j = adjK j i)
    (hKirr : ∀ i, adjK i i = false)
    (f : Fin n → V) (hinj : Function.Injective f) (hcard : Fintype.card V = n)
    (hup : ∀ i j : Fin n, i < j → (H.Adj (f i) (f j) ↔ adjK i j = true)) :
    ∀ x y : V, H.Adj x y ↔ adjK (equivOfFin f hinj hcard x) (equivOfFin f hinj hcard y) = true := by
  intro x y
  let e : Fin n ≃ V := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp [hcard]⟩)
  have hfx : f (e.symm x) = x := e.apply_symm_apply x
  have hfy : f (e.symm y) = y := e.apply_symm_apply y
  obtain ⟨i, hi⟩ : ∃ i, f i = x := ⟨e.symm x, hfx⟩
  obtain ⟨j, hj⟩ : ∃ j, f j = y := ⟨e.symm y, hfy⟩
  subst hi; subst hj
  rw [equivOfFin_apply, equivOfFin_apply]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact hup i j hlt
  · exact iff_of_false (H.loopless.irrefl _) (by rw [hKirr i]; decide)
  · rw [H.adj_comm, hKsym]
    exact hup j i hgt

/-- Fast helper for injectivity of `f : Fin n → V` from upper-triangle distinctness `i < j → f i ≠ f j`. -/
private lemma injective_of_lt {V : Type} {n : ℕ} (f : Fin n → V)
    (h : ∀ i j : Fin n, i < j → f i ≠ f j) : Function.Injective f := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (h i j hlt)
  · rfl
  · exact absurd hij.symm (h j i hgt)

private lemma adjK33_symm (i j : Fin 6) : adjK33 i j = adjK33 j i := by decide +revert
private lemma adjK33_irr (i : Fin 6) : adjK33 i i = false := by decide +revert
private lemma adjQ3_symm (i j : Fin 8) : adjQ3 i j = adjQ3 j i := by decide +revert
private lemma adjQ3_irr (i : Fin 8) : adjQ3 i i = false := by decide +revert
private lemma adjM8_symm (i j : Fin 8) : adjM8 i j = adjM8 j i := by decide +revert
private lemma adjM8_irr (i : Fin 8) : adjM8 i i = false := by decide +revert

/-- Helper for `K_{3,3}` base case (6 vertices). -/
private lemma hasNZ4Flow_K33 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hsimp : ∀ e₁ e₂, s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂) → e₁ = e₂)
    (H : SimpleGraph V) (hHadj : ∀ x y, H.Adj x y ↔ ∃ e : E, s(G.src e, G.dst e) = s(x, y))
    (hcard6 : Fintype.card V = 6)
    (u x y a b c : V)
    (hux : u ≠ x) (huy : u ≠ y) (hua_ne : u ≠ a) (hub_ne : u ≠ b) (huc_ne : u ≠ c)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hya : y ≠ a) (hyb : y ≠ b) (hyc : y ≠ c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hua : H.Adj u a) (hub : H.Adj u b) (huc : H.Adj u c)
    (hax : H.Adj a x) (hay : H.Adj a y) (hbx : H.Adj b x) (hby : H.Adj b y)
    (hcx : H.Adj c x) (hcy : H.Adj c y)
    (hnux : ¬ H.Adj u x) (hnuy : ¬ H.Adj u y) (hnxy : ¬ H.Adj x y)
    (hnab : ¬ H.Adj a b) (hnac : ¬ H.Adj a c) (hnbc : ¬ H.Adj b c) :
    G.HasNZ4Flow := by
  let f6 : Fin 6 → V := fun i => match i with
    | ⟨0, _⟩ => u | ⟨1, _⟩ => x | ⟨2, _⟩ => y
    | ⟨3, _⟩ => a | ⟨4, _⟩ => b | ⟨5, _⟩ => c
  have hinj : Function.Injective f6 := injective_of_lt f6 (fun i j hij => by
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp only [f6]
    all_goals first
      | exact hux | exact huy | exact hua_ne | exact hub_ne | exact huc_ne
      | exact hxy | exact hxa | exact hxb | exact hxc
      | exact hya | exact hyb | exact hyc | exact hab | exact hac | exact hbc)
  let eqv := equivOfFin f6 hinj hcard6
  apply hasNZ4Flow_of_equiv G hl hsimp adjK33 colK33 colK33_symm colK33_ne_zero colK33_sum eqv
  intro p q
  rw [← hHadj]
  refine adj_iff_of_upper H adjK33 adjK33_symm adjK33_irr f6 hinj hcard6 (fun i j hij => ?_) p q
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals dsimp only [f6]
  all_goals first
    | exact iff_of_true hua (by decide) | exact iff_of_true hub (by decide)
    | exact iff_of_true huc (by decide) | exact iff_of_true hax.symm (by decide)
    | exact iff_of_true hay.symm (by decide) | exact iff_of_true hbx.symm (by decide)
    | exact iff_of_true hby.symm (by decide) | exact iff_of_true hcx.symm (by decide)
    | exact iff_of_true hcy.symm (by decide)
    | exact iff_of_false hnux (by decide) | exact iff_of_false hnuy (by decide)
    | exact iff_of_false hnxy (by decide) | exact iff_of_false hnab (by decide)
    | exact iff_of_false hnac (by decide) | exact iff_of_false hnbc (by decide)

/-- Helper for `Q_3` base case (8 vertices). -/
private lemma hasNZ4Flow_Q3 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hsimp : ∀ e₁ e₂, s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂) → e₁ = e₂)
    (H : SimpleGraph V) (hHadj : ∀ x y, H.Adj x y ↔ ∃ e : E, s(G.src e, G.dst e) = s(x, y))
    (hcard8 : Fintype.card V = 8)
    (u a b c w₁ w₂ w₃ w₄ : V)
    (hU4 : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hW1 : w₁ ∉ ({u, a, b, c} : Finset V))
    (hW2 : w₂ ∉ ({u, a, b, c} : Finset V))
    (hW3 : w₃ ∉ ({u, a, b, c} : Finset V))
    (hW4 : w₄ ∉ ({u, a, b, c} : Finset V))
    (hWW : w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄)
    (hua : H.Adj u a) (hub : H.Adj u b) (huc : H.Adj u c)
    (hw₁w₂ : H.Adj w₁ w₂) (hw₁w₃ : H.Adj w₁ w₃) (hw₁w₄ : H.Adj w₁ w₄)
    (haw₃ : H.Adj a w₃) (haw₄ : H.Adj a w₄) (hbw₂ : H.Adj b w₂) (hbw₄ : H.Adj b w₄)
    (hcw₂ : H.Adj c w₂) (hcw₃ : H.Adj c w₃)
    (hnab : ¬ H.Adj a b) (hnac : ¬ H.Adj a c) (hnbc : ¬ H.Adj b c)
    (hnu1 : ¬ H.Adj u w₁) (hnu2 : ¬ H.Adj u w₂) (hnu3 : ¬ H.Adj u w₃) (hnu4 : ¬ H.Adj u w₄)
    (hna1 : ¬ H.Adj a w₁) (hnb1 : ¬ H.Adj b w₁) (hnc1 : ¬ H.Adj c w₁)
    (hna2 : ¬ H.Adj a w₂) (hnb3 : ¬ H.Adj b w₃) (hnc4 : ¬ H.Adj c w₄)
    (hn23 : ¬ H.Adj w₂ w₃) (hn24 : ¬ H.Adj w₂ w₄) (hn34 : ¬ H.Adj w₃ w₄) :
    G.HasNZ4Flow := by
  simp only [mem_insert, mem_singleton, not_or] at hW1 hW2 hW3 hW4
  let f8 : Fin 8 → V := fun i => match i with
    | ⟨0, _⟩ => u | ⟨1, _⟩ => a | ⟨2, _⟩ => b | ⟨3, _⟩ => c
    | ⟨4, _⟩ => w₁ | ⟨5, _⟩ => w₂ | ⟨6, _⟩ => w₃ | ⟨7, _⟩ => w₄
  have hinj : Function.Injective f8 := injective_of_lt f8 (fun i j hij => by
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp only [f8]
    all_goals first
      | exact hU4.1 | exact hU4.2.1 | exact hU4.2.2.1 | exact hU4.2.2.2.1
      | exact hU4.2.2.2.2.1 | exact hU4.2.2.2.2.2
      | exact Ne.symm hW1.1 | exact Ne.symm hW1.2.1 | exact Ne.symm hW1.2.2.1 | exact Ne.symm hW1.2.2.2
      | exact Ne.symm hW2.1 | exact Ne.symm hW2.2.1 | exact Ne.symm hW2.2.2.1 | exact Ne.symm hW2.2.2.2
      | exact Ne.symm hW3.1 | exact Ne.symm hW3.2.1 | exact Ne.symm hW3.2.2.1 | exact Ne.symm hW3.2.2.2
      | exact Ne.symm hW4.1 | exact Ne.symm hW4.2.1 | exact Ne.symm hW4.2.2.1 | exact Ne.symm hW4.2.2.2
      | exact hWW.1 | exact hWW.2.1 | exact hWW.2.2.1 | exact hWW.2.2.2.1
      | exact hWW.2.2.2.2.1 | exact hWW.2.2.2.2.2)
  let eqv := equivOfFin f8 hinj hcard8
  apply hasNZ4Flow_of_equiv G hl hsimp adjQ3 colQ3 colQ3_symm colQ3_ne_zero colQ3_sum eqv
  intro p q
  rw [← hHadj]
  refine adj_iff_of_upper H adjQ3 adjQ3_symm adjQ3_irr f8 hinj hcard8 (fun i j hij => ?_) p q
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals dsimp only [f8]
  all_goals first
    | exact iff_of_true hua (by decide) | exact iff_of_true hub (by decide)
    | exact iff_of_true huc (by decide) | exact iff_of_true hw₁w₂ (by decide)
    | exact iff_of_true hw₁w₃ (by decide) | exact iff_of_true hw₁w₄ (by decide)
    | exact iff_of_true haw₃ (by decide) | exact iff_of_true haw₄ (by decide)
    | exact iff_of_true hbw₂ (by decide) | exact iff_of_true hbw₄ (by decide)
    | exact iff_of_true hcw₂ (by decide) | exact iff_of_true hcw₃ (by decide)
    | exact iff_of_false hnab (by decide) | exact iff_of_false hnac (by decide)
    | exact iff_of_false hnbc (by decide)
    | exact iff_of_false hnu1 (by decide) | exact iff_of_false hnu2 (by decide)
    | exact iff_of_false hnu3 (by decide) | exact iff_of_false hnu4 (by decide)
    | exact iff_of_false hna1 (by decide) | exact iff_of_false hnb1 (by decide)
    | exact iff_of_false hnc1 (by decide) | exact iff_of_false hna2 (by decide)
    | exact iff_of_false hnb3 (by decide) | exact iff_of_false hnc4 (by decide)
    | exact iff_of_false hn23 (by decide) | exact iff_of_false hn24 (by decide)
    | exact iff_of_false hn34 (by decide)

/-- Helper for `M_8` base case (8 vertices). -/
private lemma hasNZ4Flow_M8 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hsimp : ∀ e₁ e₂, s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂) → e₁ = e₂)
    (H : SimpleGraph V) (hHadj : ∀ x y, H.Adj x y ↔ ∃ e : E, s(G.src e, G.dst e) = s(x, y))
    (hcard8 : Fintype.card V = 8)
    (u a b c w₁ w₂ w₃ w₄ : V)
    (hU4 : u ≠ a ∧ u ≠ b ∧ u ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hW1 : w₁ ∉ ({u, a, b, c} : Finset V))
    (hW2 : w₂ ∉ ({u, a, b, c} : Finset V))
    (hW3 : w₃ ∉ ({u, a, b, c} : Finset V))
    (hW4 : w₄ ∉ ({u, a, b, c} : Finset V))
    (hWW : w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄)
    (hua : H.Adj u a) (hub : H.Adj u b) (huc : H.Adj u c)
    (hw₁w₂ : H.Adj w₁ w₂) (hw₂w₃ : H.Adj w₂ w₃) (hw₃w₄ : H.Adj w₃ w₄)
    (haw₂ : H.Adj a w₂) (haw₄ : H.Adj a w₄) (hbw₁ : H.Adj b w₁) (hbw₃ : H.Adj b w₃)
    (hcw₁ : H.Adj c w₁) (hcw₄ : H.Adj c w₄)
    (hnab : ¬ H.Adj a b) (hnac : ¬ H.Adj a c) (hnbc : ¬ H.Adj b c)
    (hnu1 : ¬ H.Adj u w₁) (hnu2 : ¬ H.Adj u w₂) (hnu3 : ¬ H.Adj u w₃) (hnu4 : ¬ H.Adj u w₄)
    (hna1 : ¬ H.Adj a w₁) (hna3 : ¬ H.Adj a w₃) (hnb2 : ¬ H.Adj b w₂) (hnb4 : ¬ H.Adj b w₄)
    (hnc2 : ¬ H.Adj c w₂) (hnc3 : ¬ H.Adj c w₃)
    (hn13 : ¬ H.Adj w₁ w₃) (hn14 : ¬ H.Adj w₁ w₄) (hn24 : ¬ H.Adj w₂ w₄) :
    G.HasNZ4Flow := by
  simp only [mem_insert, mem_singleton, not_or] at hW1 hW2 hW3 hW4
  let f8 : Fin 8 → V := fun i => match i with
    | ⟨0, _⟩ => u | ⟨1, _⟩ => a | ⟨2, _⟩ => b | ⟨3, _⟩ => c
    | ⟨4, _⟩ => w₁ | ⟨5, _⟩ => w₂ | ⟨6, _⟩ => w₃ | ⟨7, _⟩ => w₄
  have hinj : Function.Injective f8 := injective_of_lt f8 (fun i j hij => by
    fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
    all_goals dsimp only [f8]
    all_goals first
      | exact hU4.1 | exact hU4.2.1 | exact hU4.2.2.1 | exact hU4.2.2.2.1
      | exact hU4.2.2.2.2.1 | exact hU4.2.2.2.2.2
      | exact Ne.symm hW1.1 | exact Ne.symm hW1.2.1 | exact Ne.symm hW1.2.2.1 | exact Ne.symm hW1.2.2.2
      | exact Ne.symm hW2.1 | exact Ne.symm hW2.2.1 | exact Ne.symm hW2.2.2.1 | exact Ne.symm hW2.2.2.2
      | exact Ne.symm hW3.1 | exact Ne.symm hW3.2.1 | exact Ne.symm hW3.2.2.1 | exact Ne.symm hW3.2.2.2
      | exact Ne.symm hW4.1 | exact Ne.symm hW4.2.1 | exact Ne.symm hW4.2.2.1 | exact Ne.symm hW4.2.2.2
      | exact hWW.1 | exact hWW.2.1 | exact hWW.2.2.1 | exact hWW.2.2.2.1
      | exact hWW.2.2.2.2.1 | exact hWW.2.2.2.2.2)
  let eqv := equivOfFin f8 hinj hcard8
  apply hasNZ4Flow_of_equiv G hl hsimp adjM8 colM8 colM8_symm colM8_ne_zero colM8_sum eqv
  intro p q
  rw [← hHadj]
  refine adj_iff_of_upper H adjM8 adjM8_symm adjM8_irr f8 hinj hcard8 (fun i j hij => ?_) p q
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  all_goals dsimp only [f8]
  all_goals first
    | exact iff_of_true hua (by decide) | exact iff_of_true hub (by decide)
    | exact iff_of_true huc (by decide) | exact iff_of_true hw₁w₂ (by decide)
    | exact iff_of_true hw₂w₃ (by decide) | exact iff_of_true hw₃w₄ (by decide)
    | exact iff_of_true haw₂ (by decide) | exact iff_of_true haw₄ (by decide)
    | exact iff_of_true hbw₁ (by decide) | exact iff_of_true hbw₃ (by decide)
    | exact iff_of_true hcw₁ (by decide) | exact iff_of_true hcw₄ (by decide)
    | exact iff_of_false hnab (by decide) | exact iff_of_false hnac (by decide)
    | exact iff_of_false hnbc (by decide)
    | exact iff_of_false hnu1 (by decide) | exact iff_of_false hnu2 (by decide)
    | exact iff_of_false hnu3 (by decide) | exact iff_of_false hnu4 (by decide)
    | exact iff_of_false hna1 (by decide) | exact iff_of_false hna3 (by decide)
    | exact iff_of_false hnb2 (by decide) | exact iff_of_false hnb4 (by decide)
    | exact iff_of_false hnc2 (by decide) | exact iff_of_false hnc3 (by decide)
    | exact iff_of_false hn13 (by decide) | exact iff_of_false hn14 (by decide)
    | exact iff_of_false hn24 (by decide)

private lemma simple_tri_free_le_eight {V E : Type} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : MGraph V E)
    (hl : ∀ e, G.src e ≠ G.dst e)
    (hsimp : ∀ e₁ e₂, s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂) → e₁ = e₂)
    (hreg : ∀ v, G.deg v = 3)
    (hcard8 : Fintype.card V ≤ 8)
    (htri : ∀ u v w : V,
      (∃ e, s(G.src e, G.dst e) = s(u, v)) →
      (∃ e, s(G.src e, G.dst e) = s(v, w)) →
      ¬ ∃ e, s(G.src e, G.dst e) = s(u, w)) :
    G.HasNZ4Flow := by
  classical
  let H : SimpleGraph V :=
    { Adj := fun x y => ∃ e : E, s(G.src e, G.dst e) = s(x, y)
      symm := ⟨fun x y h => by rcases h with ⟨e, he⟩; exact ⟨e, he.trans Sym2.eq_swap⟩⟩
      loopless := ⟨fun x h => by
        rcases h with ⟨e, he⟩
        have hne := hl e
        have : s(G.src e, G.dst e).IsDiag := by rw [he]; simp
        exact hne (Sym2.mk_isDiag_iff.mp this)⟩ }
  have hHadj : ∀ x y, H.Adj x y ↔ ∃ e : E, s(G.src e, G.dst e) = s(x, y) := fun _ _ => Iff.rfl
  have hHtri : ∀ x y z, H.Adj x y → H.Adj y z → ¬ H.Adj x z := htri
  have hHdeg : ∀ v, (H.neighborFinset v).card = 3 := by
    intro v
    have hbij : (H.neighborFinset v).card = (univ.filter (fun e : E => G.src e = v ∨ G.dst e = v)).card := by
      apply Finset.card_bij (fun w _ => Classical.choose ((mem_neighborFinset H v w).mp ‹_›))
      · intro w hw
        have hadj := (mem_neighborFinset H v w).mp hw
        set e := Classical.choose hadj
        have he : s(G.src e, G.dst e) = s(v, w) := Classical.choose_spec hadj
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        have : v ∈ s(G.src e, G.dst e) := by rw [he]; simp
        simpa [eq_comm] using this
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := Classical.choose_spec ((mem_neighborFinset H v w₁).mp hw₁)
        have h2 := Classical.choose_spec ((mem_neighborFinset H v w₂).mp hw₂)
        rw [heq] at h1
        have h12 : s(v, w₁) = s(v, w₂) := h1.symm.trans h2
        rw [Sym2.eq_iff] at h12
        rcases h12 with ⟨_, h⟩ | ⟨_, h⟩
        · exact h
        · exact absurd h.symm ((mem_neighborFinset H v w₁).mp hw₁).ne
      · intro e he
        have hv := (mem_filter.mp he).2
        have hadj : H.Adj v (G.other e v) := ⟨e, (sym2_other_eq G e v hv).symm⟩
        refine ⟨G.other e v, (mem_neighborFinset H v _).mpr hadj, ?_⟩
        have hspec := Classical.choose_spec ((mem_neighborFinset H v (G.other e v)).mp
          ((mem_neighborFinset H v _).mpr hadj))
        exact hsimp _ _ (hspec.trans (sym2_other_eq G e v hv))
    rw [hbij, card_filter_inc_eq_deg G hl v, hreg v]
  by_cases hV : IsEmpty V
  · exact ⟨fun e => (hV.false (G.src e)).elim,
      fun e => (hV.false (G.src e)).elim,
      fun v => (hV.false v).elim⟩
  rw [not_isEmpty_iff] at hV
  obtain ⟨u⟩ := hV
  have hVeven : Even (Fintype.card V) := by
    have hsum := sum_deg_eq_two_mul_card G
    simp only [hreg, sum_const, card_univ, smul_eq_mul] at hsum
    rw [Nat.even_iff]; omega
  obtain ⟨a, b, c, hab, hac, hbc, hNu⟩ := Finset.card_eq_three.mp (hHdeg u)
  have hua : H.Adj u a := (mem_neighborFinset H u a).mp (by rw [hNu]; simp)
  have hub : H.Adj u b := (mem_neighborFinset H u b).mp (by rw [hNu]; simp)
  have huc : H.Adj u c := (mem_neighborFinset H u c).mp (by rw [hNu]; simp)
  have hu_ne_a : u ≠ a := hua.ne
  have hu_ne_b : u ≠ b := hub.ne
  have hu_ne_c : u ≠ c := huc.ne
  have hnab : ¬ H.Adj a b := fun h => hHtri a u b hua.symm hub h
  have hnac : ¬ H.Adj a c := fun h => hHtri a u c hua.symm huc h
  have hnbc : ¬ H.Adj b c := fun h => hHtri b u c hub.symm huc h
  set B : Finset V := {a, b, c} with hBdef
  set U4 : Finset V := {u, a, b, c} with hU4def
  have hBcard : B.card = 3 := by
    rw [hBdef, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  have hU4card : U4.card = 4 := by
    rw [hU4def, card_insert_of_notMem (by simp [hu_ne_a, hu_ne_b, hu_ne_c]),
      card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
  set W : Finset V := univ \ U4 with hWdef
  have hWcard_add : W.card + 4 = Fintype.card V := by
    have hsub : U4 ⊆ univ := subset_univ _
    have := card_sdiff_add_card_eq_card hsub
    rw [card_univ, hU4card] at this
    exact this
  have hBW_deg : ∀ x ∈ B, (H.neighborFinset x ∩ W).card = 2 := by
    intro x hx
    have hxB : x = a ∨ x = b ∨ x = c := by simpa [hBdef] using hx
    have hux : H.Adj x u := by
      rcases hxB with rfl | rfl | rfl
      · exact hua.symm
      · exact hub.symm
      · exact huc.symm
    have hdisj : H.neighborFinset x ∩ U4 = {u} := by
      ext y
      simp only [mem_inter, mem_neighborFinset, hU4def, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hxy, rfl | rfl | rfl | rfl⟩
        · rfl
        · rcases hxB with rfl | rfl | rfl
          · exact absurd hxy (H.loopless.irrefl _)
          · exact absurd hxy.symm hnab
          · exact absurd hxy.symm hnac
        · rcases hxB with rfl | rfl | rfl
          · exact absurd hxy hnab
          · exact absurd hxy (H.loopless.irrefl _)
          · exact absurd hxy.symm hnbc
        · rcases hxB with rfl | rfl | rfl
          · exact absurd hxy hnac
          · exact absurd hxy hnbc
          · exact absurd hxy (H.loopless.irrefl _)
      · rintro rfl; exact ⟨hux, Or.inl rfl⟩
    have hpart : (H.neighborFinset x ∩ W).card + (H.neighborFinset x ∩ U4).card =
        (H.neighborFinset x).card := by
      rw [← card_union_of_disjoint]
      · congr 1; ext y; simp only [hWdef, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
        by_cases hy : y ∈ U4 <;> simp [hy]
      · rw [Finset.disjoint_left]; intro y hy1 hy2
        simp only [hWdef, mem_inter, mem_sdiff] at hy1 hy2; exact hy1.2.2 hy2.2
    rw [hdisj, card_singleton, hHdeg x] at hpart
    omega
  have haW : 2 ≤ W.card := by
    calc 2 = (H.neighborFinset a ∩ W).card := (hBW_deg a (by simp [hBdef])).symm
      _ ≤ W.card := card_le_card inter_subset_right
  have hW24 : W.card = 2 ∨ W.card = 4 := by
    obtain ⟨k, hk⟩ := hVeven
    omega
  have hW_not_u : ∀ w ∈ W, ¬ H.Adj w u := by
    intro w hw hwu
    have hwNu : w ∈ H.neighborFinset u := (mem_neighborFinset H u w).mpr hwu.symm
    rw [hNu] at hwNu
    have hwU : w ∈ U4 := by rw [hU4def]; exact mem_insert_of_mem hwNu
    exact (mem_sdiff.mp hw).2 hwU
  have hW_deg_split : ∀ w ∈ W,
      (H.neighborFinset w ∩ W).card + (H.neighborFinset w ∩ B).card = 3 := by
    intro w hw
    have hpart : (H.neighborFinset w ∩ W) ∪ (H.neighborFinset w ∩ B) = H.neighborFinset w := by
      ext y
      simp only [mem_union, mem_inter, mem_neighborFinset, hWdef, hU4def, hBdef, mem_sdiff,
        mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hwy
        by_cases hyu : y = u
        · subst hyu; exact absurd hwy (hW_not_u w hw)
        · by_cases hyB : y = a ∨ y = b ∨ y = c
          · exact Or.inr ⟨hwy, hyB⟩
          · exact Or.inl ⟨hwy, fun h => by rcases h with rfl | h'; exact hyu rfl; exact hyB h'⟩
    have hdisj : Disjoint (H.neighborFinset w ∩ W) (H.neighborFinset w ∩ B) := by
      rw [Finset.disjoint_left]; intro y hy1 hy2
      have hyU : y ∈ U4 := by rw [hU4def]; exact mem_insert_of_mem (mem_inter.mp hy2).2
      exact (mem_sdiff.mp (mem_inter.mp hy1).2).2 hyU
    rw [← card_union_of_disjoint hdisj, hpart, hHdeg w]
  rcases hW24 with hW2 | hW4
  · -- Case 1: |W| = 2, |V| = 6, graph is K_{3,3}
    obtain ⟨x, y, hxy, hWxy⟩ := Finset.card_eq_two.mp hW2
    have hcard6 : Fintype.card V = 6 := by omega
    have hxW : x ∈ W := by rw [hWxy]; simp
    have hyW : y ∈ W := by rw [hWxy]; simp
    have hBW_all : ∀ z ∈ B, H.Adj z x ∧ H.Adj z y := by
      intro z hz
      have hsub : H.neighborFinset z ∩ W ⊆ W := inter_subset_right
      have heq : H.neighborFinset z ∩ W = W :=
        eq_of_subset_of_card_le hsub (by rw [hW2, hBW_deg z hz])
      have hx' : x ∈ H.neighborFinset z ∩ W := by rw [heq]; exact hxW
      have hy' : y ∈ H.neighborFinset z ∩ W := by rw [heq]; exact hyW
      exact ⟨(mem_neighborFinset H z x).mp (mem_inter.mp hx').1,
             (mem_neighborFinset H z y).mp (mem_inter.mp hy').1⟩
    have hax := (hBW_all a (by simp [hBdef])).1
    have hay := (hBW_all a (by simp [hBdef])).2
    have hbx := (hBW_all b (by simp [hBdef])).1
    have hby := (hBW_all b (by simp [hBdef])).2
    have hcx := (hBW_all c (by simp [hBdef])).1
    have hcy := (hBW_all c (by simp [hBdef])).2
    have hnxy : ¬ H.Adj x y := fun h => hHtri x a y hax.symm hay h
    have hxU : x ∉ U4 := (mem_sdiff.mp hxW).2
    have hyU : y ∉ U4 := (mem_sdiff.mp hyW).2
    simp only [hU4def, mem_insert, mem_singleton, not_or] at hxU hyU
    exact hasNZ4Flow_K33 G hl hsimp H hHadj hcard6 u x y a b c
      (Ne.symm hxU.1) (Ne.symm hyU.1) hu_ne_a hu_ne_b hu_ne_c
      hxy hxU.2.1 hxU.2.2.1 hxU.2.2.2 hyU.2.1 hyU.2.2.1 hyU.2.2.2
      hab hac hbc hua hub huc hax hay hbx hby hcx hcy
      (fun h => hW_not_u x hxW h.symm) (fun h => hW_not_u y hyW h.symm) hnxy hnab hnac hnbc
  · -- Case 2: |W| = 4, |V| = 8, graph is Q_3 or M_8
    have hcard8' : Fintype.card V = 8 := by omega
    have hsumB : ∑ w ∈ W, (H.neighborFinset w ∩ B).card = 6 := by
      have hdc : ∑ w ∈ W, (H.neighborFinset w ∩ B).card =
          ∑ x ∈ B, (H.neighborFinset x ∩ W).card := by
        have h1 : ∀ w ∈ W, (H.neighborFinset w ∩ B).card =
            ∑ x ∈ B, if H.Adj w x then 1 else 0 := by
          intro w _
          rw [← Finset.card_filter]
          congr 1; ext x; simp [mem_inter, mem_filter, mem_neighborFinset, and_comm]
        have h2 : ∀ x ∈ B, (H.neighborFinset x ∩ W).card =
            ∑ w ∈ W, if H.Adj x w then 1 else 0 := by
          intro x _
          rw [← Finset.card_filter]
          congr 1; ext w; simp [mem_inter, mem_filter, mem_neighborFinset, and_comm]
        rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]
        apply sum_congr rfl; intro x _; apply sum_congr rfl; intro w _
        simp [H.adj_comm]
      rw [hdc, sum_congr rfl (fun x hx => hBW_deg x hx), sum_const, hBcard]
      rfl
    have hsumW : ∑ w ∈ W, (H.neighborFinset w ∩ W).card = 6 := by
      have htot : ∑ w ∈ W, ((H.neighborFinset w ∩ W).card + (H.neighborFinset w ∩ B).card) = 12 := by
        rw [sum_congr rfl (fun w hw => hW_deg_split w hw), sum_const, hW4]
        rfl
      rw [sum_add_distrib, hsumB] at htot
      omega
    by_cases hstar : ∃ w₁ ∈ W, (H.neighborFinset w₁ ∩ W).card = 3
    · -- Subcase 2A: W induces K_{1,3}, so G ≅ Q_3
      obtain ⟨w₁, hw₁W, hw₁deg⟩ := hstar
      have herase3 : (W.erase w₁).card = 3 := by rw [card_erase_of_mem hw₁W, hW4]
      obtain ⟨p, q, r, hpq, hpr, hqr, hWpqr⟩ := Finset.card_eq_three.mp herase3
      have hw₁sub : H.neighborFinset w₁ ∩ W ⊆ W.erase w₁ := by
        intro z hz
        rw [mem_erase]
        refine ⟨fun h => H.loopless.irrefl w₁ (h ▸ (mem_neighborFinset H w₁ z).mp (mem_inter.mp hz).1),
          (mem_inter.mp hz).2⟩
      have hw₁eq : H.neighborFinset w₁ ∩ W = W.erase w₁ :=
        eq_of_subset_of_card_le hw₁sub (by rw [herase3, hw₁deg])
      have hw₁p : H.Adj w₁ p := (mem_neighborFinset H w₁ p).mp
        (mem_inter.mp (by rw [hw₁eq, hWpqr]; simp)).1
      have hw₁q : H.Adj w₁ q := (mem_neighborFinset H w₁ q).mp
        (mem_inter.mp (by rw [hw₁eq, hWpqr]; simp)).1
      have hw₁r : H.Adj w₁ r := (mem_neighborFinset H w₁ r).mp
        (mem_inter.mp (by rw [hw₁eq, hWpqr]; simp)).1
      have hnpq : ¬ H.Adj p q := fun h => hHtri p w₁ q hw₁p.symm hw₁q h
      have hnpr : ¬ H.Adj p r := fun h => hHtri p w₁ r hw₁p.symm hw₁r h
      have hnqr : ¬ H.Adj q r := fun h => hHtri q w₁ r hw₁q.symm hw₁r h
      have hw₁B0 : (H.neighborFinset w₁ ∩ B).card = 0 := by have := hW_deg_split w₁ hw₁W; omega
      have hw₁nB : ∀ x ∈ B, ¬ H.Adj w₁ x := by
        intro x hx hadj
        have : x ∈ H.neighborFinset w₁ ∩ B := mem_inter.mpr ⟨(mem_neighborFinset H w₁ x).mpr hadj, hx⟩
        rw [card_eq_zero.mp hw₁B0] at this; exact notMem_empty _ this
      have hW_eq_ins : W = insert w₁ {p, q, r} := by rw [← hWpqr, insert_erase hw₁W]
      have hmiss_ex : ∀ x ∈ B, ∃! z ∈ ({p, q, r} : Finset V), ¬ H.Adj x z := by
        intro x hx
        have hsub : H.neighborFinset x ∩ W ⊆ {p, q, r} := by
          intro z hz
          have hzW := (mem_inter.mp hz).2
          rw [hW_eq_ins, mem_insert] at hzW
          rcases hzW with hz_eq | hmem
          · rw [hz_eq] at hz
            exact absurd ((mem_neighborFinset H x w₁).mp (mem_inter.mp hz).1).symm (hw₁nB x hx)
          · exact hmem
        have hdiff : ({p, q, r} \ (H.neighborFinset x ∩ W)).card = 1 := by
          rw [card_sdiff_of_subset hsub, hBW_deg x hx]
          have : ({p, q, r} : Finset V).card = 3 := by rw [← hWpqr, herase3]
          omega
        obtain ⟨z, hz⟩ := card_eq_one.mp hdiff
        refine ⟨z, ?_, ?_⟩
        · have hzm : z ∈ ({p, q, r} : Finset V) \ (H.neighborFinset x ∩ W) := by rw [hz]; simp
          have hz1 := (mem_sdiff.mp hzm).1
          have hz2 := (mem_sdiff.mp hzm).2
          refine ⟨hz1, fun hadj => hz2 (mem_inter.mpr ⟨(mem_neighborFinset H x z).mpr hadj, ?_⟩)⟩
          rw [hW_eq_ins]; exact mem_insert_of_mem hz1
        · intro z' ⟨hz'1, hz'2⟩
          have hzm : z' ∈ ({p, q, r} : Finset V) \ (H.neighborFinset x ∩ W) :=
            mem_sdiff.mpr ⟨hz'1, fun hm => hz'2 ((mem_neighborFinset H x z').mp (mem_inter.mp hm).1)⟩
          rw [hz, mem_singleton] at hzm
          exact hzm
      have hmiss_inj : ∀ x₁ ∈ B, ∀ x₂ ∈ B, ∀ z ∈ ({p, q, r} : Finset V),
          ¬ H.Adj x₁ z → ¬ H.Adj x₂ z → x₁ = x₂ := by
        intro x₁ hx₁ x₂ hx₂ z hz h1 h2
        by_contra hne
        have hzW : z ∈ W := by rw [hW_eq_ins]; exact mem_insert_of_mem hz
        have hzdegW : (H.neighborFinset z ∩ W).card = 1 := by
          have heq : H.neighborFinset z ∩ W = {w₁} := by
            ext y
            simp only [mem_inter, mem_neighborFinset, hW_eq_ins, mem_insert, mem_singleton]
            constructor
            · rintro ⟨hzy, hmem⟩
              rcases hmem with hy_w1 | hmem1
              · exact hy_w1
              · rcases hmem1 with hy_p | hmem2
                · rw [hy_p] at hzy
                  rcases (by simpa using hz : z = p ∨ z = q ∨ z = r) with hz' | hz' | hz'
                  · rw [hz'] at hzy; exact absurd hzy (H.loopless.irrefl _)
                  · rw [hz'] at hzy; exact absurd hzy.symm hnpq
                  · rw [hz'] at hzy; exact absurd hzy.symm hnpr
                · rcases hmem2 with hy_q | hy_r
                  · rw [hy_q] at hzy
                    rcases (by simpa using hz : z = p ∨ z = q ∨ z = r) with hz' | hz' | hz'
                    · rw [hz'] at hzy; exact absurd hzy hnpq
                    · rw [hz'] at hzy; exact absurd hzy (H.loopless.irrefl _)
                    · rw [hz'] at hzy; exact absurd hzy.symm hnqr
                  · rw [hy_r] at hzy
                    rcases (by simpa using hz : z = p ∨ z = q ∨ z = r) with hz' | hz' | hz'
                    · rw [hz'] at hzy; exact absurd hzy hnpr
                    · rw [hz'] at hzy; exact absurd hzy hnqr
                    · rw [hz'] at hzy; exact absurd hzy (H.loopless.irrefl _)
            · rintro rfl
              refine ⟨?_, Or.inl rfl⟩
              rcases (by simpa using hz : z = p ∨ z = q ∨ z = r) with hz' | hz' | hz' <;> rw [hz']
              · exact hw₁p.symm
              · exact hw₁q.symm
              · exact hw₁r.symm
          rw [heq, card_singleton]
        have hzdegB : (H.neighborFinset z ∩ B).card = 2 := by have := hW_deg_split z hzW; omega
        have hsub : H.neighborFinset z ∩ B ⊆ B \ {x₁, x₂} := by
          intro y hy
          refine mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun hmem => ?_⟩
          rcases mem_insert.mp hmem with rfl | hmem'
          · exact h1 ((mem_neighborFinset H z y).mp (mem_inter.mp hy).1).symm
          · rw [mem_singleton] at hmem'; subst hmem'
            exact h2 ((mem_neighborFinset H z y).mp (mem_inter.mp hy).1).symm
        have hsub2 : ({x₁, x₂} : Finset V) ⊆ B := by
          intro y hy; rcases (by simpa using hy : y = x₁ ∨ y = x₂) with rfl | rfl <;> assumption
        have hle := card_le_card hsub
        rw [hzdegB, card_sdiff_of_subset hsub2, hBcard, card_pair hne] at hle
        omega
      obtain ⟨w₂, ⟨hw₂m, hnaw₂⟩, hw₂u⟩ := hmiss_ex a (by simp [hBdef])
      obtain ⟨w₃, ⟨hw₃m, hnbw₃⟩, hw₃u⟩ := hmiss_ex b (by simp [hBdef])
      obtain ⟨w₄, ⟨hw₄m, hncw₄⟩, hw₄u⟩ := hmiss_ex c (by simp [hBdef])
      have hw₂₃ : w₂ ≠ w₃ := fun h => hab (hmiss_inj a (by simp [hBdef]) b (by simp [hBdef]) w₂ hw₂m hnaw₂ (h ▸ hnbw₃))
      have hw₂₄ : w₂ ≠ w₄ := fun h => hac (hmiss_inj a (by simp [hBdef]) c (by simp [hBdef]) w₂ hw₂m hnaw₂ (h ▸ hncw₄))
      have hw₃₄ : w₃ ≠ w₄ := fun h => hbc (hmiss_inj b (by simp [hBdef]) c (by simp [hBdef]) w₃ hw₃m hnbw₃ (h ▸ hncw₄))
      have haw₃ : H.Adj a w₃ := by by_contra h; exact hw₂₃.symm (hw₂u w₃ ⟨hw₃m, h⟩)
      have haw₄ : H.Adj a w₄ := by by_contra h; exact hw₂₄.symm (hw₂u w₄ ⟨hw₄m, h⟩)
      have hbw₂ : H.Adj b w₂ := by by_contra h; exact hw₂₃ (hw₃u w₂ ⟨hw₂m, h⟩)
      have hbw₄ : H.Adj b w₄ := by by_contra h; exact hw₃₄.symm (hw₃u w₄ ⟨hw₄m, h⟩)
      have hcw₂ : H.Adj c w₂ := by by_contra h; exact hw₂₄ (hw₄u w₂ ⟨hw₂m, h⟩)
      have hcw₃ : H.Adj c w₃ := by by_contra h; exact hw₃₄ (hw₄u w₃ ⟨hw₃m, h⟩)
      have hw₁w₂ : H.Adj w₁ w₂ := by rcases (by simpa using hw₂m : w₂ = p ∨ w₂ = q ∨ w₂ = r) with rfl | rfl | rfl <;> assumption
      have hw₁w₃ : H.Adj w₁ w₃ := by rcases (by simpa using hw₃m : w₃ = p ∨ w₃ = q ∨ w₃ = r) with rfl | rfl | rfl <;> assumption
      have hw₁w₄ : H.Adj w₁ w₄ := by rcases (by simpa using hw₄m : w₄ = p ∨ w₄ = q ∨ w₄ = r) with rfl | rfl | rfl <;> assumption
      have hw₂W : w₂ ∈ W := by rw [hW_eq_ins]; exact mem_insert_of_mem hw₂m
      have hw₃W : w₃ ∈ W := by rw [hW_eq_ins]; exact mem_insert_of_mem hw₃m
      have hw₄W : w₄ ∈ W := by rw [hW_eq_ins]; exact mem_insert_of_mem hw₄m
      exact hasNZ4Flow_Q3 G hl hsimp H hHadj hcard8' u a b c w₁ w₂ w₃ w₄
        ⟨hu_ne_a, hu_ne_b, hu_ne_c, hab, hac, hbc⟩
        (mem_sdiff.mp hw₁W).2 (mem_sdiff.mp hw₂W).2 (mem_sdiff.mp hw₃W).2 (mem_sdiff.mp hw₄W).2
        ⟨hw₁w₂.ne, hw₁w₃.ne, hw₁w₄.ne, hw₂₃, hw₂₄, hw₃₄⟩
        hua hub huc hw₁w₂ hw₁w₃ hw₁w₄ haw₃ haw₄ hbw₂ hbw₄ hcw₂ hcw₃
        hnab hnac hnbc
        (fun h => hW_not_u w₁ hw₁W h.symm) (fun h => hW_not_u w₂ hw₂W h.symm)
        (fun h => hW_not_u w₃ hw₃W h.symm) (fun h => hW_not_u w₄ hw₄W h.symm)
        (fun h => hw₁nB a (by simp [hBdef]) h.symm)
        (fun h => hw₁nB b (by simp [hBdef]) h.symm)
        (fun h => hw₁nB c (by simp [hBdef]) h.symm)
        hnaw₂ hnbw₃ hncw₄
        (fun h => hHtri w₂ w₁ w₃ hw₁w₂.symm hw₁w₃ h)
        (fun h => hHtri w₂ w₁ w₄ hw₁w₂.symm hw₁w₄ h)
        (fun h => hHtri w₃ w₁ w₄ hw₁w₃.symm hw₁w₄ h)
    · -- Subcase 2B: ∀ w ∈ W, d_W(w) ≤ 2, so W induces P_4 and G ≅ M_8
      have hle2 : ∀ w ∈ W, (H.neighborFinset w ∩ W).card ≤ 2 := by
        intro w hw
        have h3 : (H.neighborFinset w ∩ W).card ≤ 3 := by have := hW_deg_split w hw; omega
        have hne3 : (H.neighborFinset w ∩ W).card ≠ 3 := fun h => hstar ⟨w, hw, h⟩
        omega
      have hge1 : ∀ w ∈ W, 1 ≤ (H.neighborFinset w ∩ W).card := by
        intro w hw
        by_contra h0
        have hzw : (H.neighborFinset w ∩ W).card = 0 := by omega
        have her : (W.erase w).card = 3 := by rw [card_erase_of_mem hw, hW4]
        obtain ⟨x₁, x₂, x₃, h12, h13, h23, hWer⟩ := Finset.card_eq_three.mp her
        have hsum3 : (H.neighborFinset x₁ ∩ W).card + (H.neighborFinset x₂ ∩ W).card +
            (H.neighborFinset x₃ ∩ W).card = 6 := by
          have hsumW' := hsumW
          rw [← Finset.add_sum_erase W (fun y => (H.neighborFinset y ∩ W).card) hw,
            hzw, hWer, sum_insert (by simp [h12, h13]), sum_pair h23] at hsumW'
          omega
        have hx₁W : x₁ ∈ W := (mem_erase.mp (by rw [hWer]; simp)).2
        have hx₂W : x₂ ∈ W := (mem_erase.mp (by rw [hWer]; simp)).2
        have hx₃W : x₃ ∈ W := (mem_erase.mp (by rw [hWer]; simp)).2
        have hd1 := hle2 x₁ hx₁W
        have hd2 := hle2 x₂ hx₂W
        have hd3 := hle2 x₃ hx₃W
        have hx1_eq2 : (H.neighborFinset x₁ ∩ W).card = 2 := by omega
        have hx2_eq2 : (H.neighborFinset x₂ ∩ W).card = 2 := by omega
        have hnw : ∀ z ∈ W, ¬ H.Adj w z := fun z hz hadj => by
          have : z ∈ H.neighborFinset w ∩ W := mem_inter.mpr ⟨(mem_neighborFinset H w z).mpr hadj, hz⟩
          rw [card_eq_zero.mp hzw] at this; exact notMem_empty _ this
        have hsub1 : H.neighborFinset x₁ ∩ W ⊆ {x₂, x₃} := by
          intro z hz
          have hzW := (mem_inter.mp hz).2
          have hzx₁ : z ≠ x₁ := fun h => H.loopless.irrefl x₁ (h ▸ (mem_neighborFinset H x₁ z).mp (mem_inter.mp hz).1)
          have hzw' : z ≠ w := fun h => hnw x₁ hx₁W (h ▸ (mem_neighborFinset H x₁ z).mp (mem_inter.mp hz).1).symm
          have hmem : z ∈ W.erase w := mem_erase.mpr ⟨hzw', hzW⟩
          rw [hWer] at hmem
          rcases mem_insert.mp hmem with rfl | hmem'
          · exact absurd rfl hzx₁
          · exact hmem'
        have heq1 : H.neighborFinset x₁ ∩ W = {x₂, x₃} :=
          eq_of_subset_of_card_le hsub1 (by rw [hx1_eq2, card_pair h23])
        have hsub2 : H.neighborFinset x₂ ∩ W ⊆ {x₁, x₃} := by
          intro z hz
          have hzW := (mem_inter.mp hz).2
          have hzx₂ : z ≠ x₂ := fun h => H.loopless.irrefl x₂ (h ▸ (mem_neighborFinset H x₂ z).mp (mem_inter.mp hz).1)
          have hzw' : z ≠ w := fun h => hnw x₂ hx₂W (h ▸ (mem_neighborFinset H x₂ z).mp (mem_inter.mp hz).1).symm
          have hmem : z ∈ W.erase w := mem_erase.mpr ⟨hzw', hzW⟩
          rw [hWer] at hmem
          rcases mem_insert.mp hmem with rfl | hmem'
          · simp
          · rcases mem_insert.mp hmem' with rfl | hmem''
            · exact absurd rfl hzx₂
            · exact mem_insert_of_mem hmem''
        have heq2 : H.neighborFinset x₂ ∩ W = {x₁, x₃} :=
          eq_of_subset_of_card_le hsub2 (by rw [hx2_eq2, card_pair h13])
        have h12a : H.Adj x₁ x₂ := (mem_neighborFinset H x₁ x₂).mp (mem_inter.mp (by rw [heq1]; simp)).1
        have h13a : H.Adj x₁ x₃ := (mem_neighborFinset H x₁ x₃).mp (mem_inter.mp (by rw [heq1]; simp)).1
        have h23a : H.Adj x₂ x₃ := (mem_neighborFinset H x₂ x₃).mp (mem_inter.mp (by rw [heq2]; simp)).1
        exact hHtri x₁ x₂ x₃ h12a h23a h13a
      set W2 := W.filter (fun w => (H.neighborFinset w ∩ W).card = 2) with hW2def
      set W1 := W.filter (fun w => (H.neighborFinset w ∩ W).card = 1) with hW1def
      have hWpart : W2.card + W1.card = 4 := by
        rw [← card_union_of_disjoint]
        · have : W2 ∪ W1 = W := by
            ext z; simp only [hW2def, hW1def, mem_union, mem_filter]
            constructor
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
            · intro hz
              have h1 := hge1 z hz; have h2 := hle2 z hz
              rcases (by omega : (H.neighborFinset z ∩ W).card = 2 ∨ (H.neighborFinset z ∩ W).card = 1) with h | h
              · exact Or.inl ⟨hz, h⟩
              · exact Or.inr ⟨hz, h⟩
          rw [this, hW4]
        · rw [Finset.disjoint_left]; intro z hz1 hz2
          simp only [hW2def, hW1def, mem_filter] at hz1 hz2; omega
      have hWsum_eq : 2 * W2.card + W1.card = 6 := by
        have hsum' : ∑ w ∈ W, (H.neighborFinset w ∩ W).card =
            (∑ w ∈ W2, (H.neighborFinset w ∩ W).card) + (∑ w ∈ W1, (H.neighborFinset w ∩ W).card) := by
          rw [← sum_union]
          · congr 1; ext z; simp only [hW2def, hW1def, mem_union, mem_filter]
            constructor
            · intro hz
              have h1 := hge1 z hz; have h2 := hle2 z hz
              rcases (by omega : (H.neighborFinset z ∩ W).card = 2 ∨ (H.neighborFinset z ∩ W).card = 1) with h | h
              · exact Or.inl ⟨hz, h⟩
              · exact Or.inr ⟨hz, h⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · rw [Finset.disjoint_left]; intro z hz1 hz2
            simp only [hW2def, hW1def, mem_filter] at hz1 hz2; omega
        rw [hsumW] at hsum'
        have s2 : ∑ w ∈ W2, (H.neighborFinset w ∩ W).card = 2 * W2.card := by
          rw [sum_congr rfl (fun w hw => (mem_filter.mp hw).2), sum_const, smul_eq_mul, mul_comm]
        have s1 : ∑ w ∈ W1, (H.neighborFinset w ∩ W).card = W1.card := by
          rw [sum_congr rfl (fun w hw => (mem_filter.mp hw).2), sum_const, smul_eq_mul, mul_one]
        omega
      have hW2card : W2.card = 2 := by omega
      have hW1card : W1.card = 2 := by omega
      obtain ⟨w₂, w₃, hw₂₃, hW2eq⟩ := Finset.card_eq_two.mp hW2card
      obtain ⟨p₁, p₄, hp₁₄, hW1eq⟩ := Finset.card_eq_two.mp hW1card
      have hw₂W2 : w₂ ∈ W2 := by rw [hW2eq]; simp
      have hw₃W2 : w₃ ∈ W2 := by rw [hW2eq]; simp
      have hp₁W1 : p₁ ∈ W1 := by rw [hW1eq]; simp
      have hp₄W1 : p₄ ∈ W1 := by rw [hW1eq]; simp
      have hw₂W : w₂ ∈ W := (mem_filter.mp hw₂W2).1
      have hw₃W : w₃ ∈ W := (mem_filter.mp hw₃W2).1
      have hp₁W : p₁ ∈ W := (mem_filter.mp hp₁W1).1
      have hp₄W : p₄ ∈ W := (mem_filter.mp hp₄W1).1
      have hw₂dW : (H.neighborFinset w₂ ∩ W).card = 2 := (mem_filter.mp hw₂W2).2
      have hw₃dW : (H.neighborFinset w₃ ∩ W).card = 2 := (mem_filter.mp hw₃W2).2
      have hp₁dW : (H.neighborFinset p₁ ∩ W).card = 1 := (mem_filter.mp hp₁W1).2
      have hp₄dW : (H.neighborFinset p₄ ∩ W).card = 1 := (mem_filter.mp hp₄W1).2
      have hW_eq_4 : W = {w₂, w₃, p₁, p₄} := by
        ext z
        have : z ∈ W ↔ z ∈ W2 ∨ z ∈ W1 := by
          simp only [hW2def, hW1def, mem_filter]
          constructor
          · intro hz
            have h1 := hge1 z hz; have h2 := hle2 z hz
            rcases (by omega : (H.neighborFinset z ∩ W).card = 2 ∨ (H.neighborFinset z ∩ W).card = 1) with h | h
            · exact Or.inl ⟨hz, h⟩
            · exact Or.inr ⟨hz, h⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        rw [this, hW2eq, hW1eq]; simp [or_assoc]
      have hdisj12 : ∀ x ∈ ({w₂, w₃} : Finset V), ∀ y ∈ ({p₁, p₄} : Finset V), x ≠ y := by
        intro x hx y hy hxy
        subst hxy
        have h2m : x ∈ W2 := by rw [hW2eq]; exact hx
        have h1m : x ∈ W1 := by rw [hW1eq]; exact hy
        have h2 : (H.neighborFinset x ∩ W).card = 2 := (mem_filter.mp h2m).2
        have h1 : (H.neighborFinset x ∩ W).card = 1 := (mem_filter.mp h1m).2
        omega
      have hw₂w₃ : H.Adj w₂ w₃ := by
        by_contra hn
        have hsub2 : H.neighborFinset w₂ ∩ W ⊆ {p₁, p₄} := by
          intro z hz
          have hzW := (mem_inter.mp hz).2
          have hadj := (mem_neighborFinset H w₂ z).mp (mem_inter.mp hz).1
          rw [hW_eq_4] at hzW
          rcases (by simpa using hzW : z = w₂ ∨ z = w₃ ∨ z = p₁ ∨ z = p₄) with rfl | rfl | rfl | rfl
          · exact absurd hadj (H.loopless.irrefl _)
          · exact absurd hadj hn
          · simp
          · simp
        have hsub3 : H.neighborFinset w₃ ∩ W ⊆ {p₁, p₄} := by
          intro z hz
          have hzW := (mem_inter.mp hz).2
          have hadj := (mem_neighborFinset H w₃ z).mp (mem_inter.mp hz).1
          rw [hW_eq_4] at hzW
          rcases (by simpa using hzW : z = w₂ ∨ z = w₃ ∨ z = p₁ ∨ z = p₄) with rfl | rfl | rfl | rfl
          · exact absurd hadj.symm hn
          · exact absurd hadj (H.loopless.irrefl _)
          · simp
          · simp
        have heq2 := eq_of_subset_of_card_le hsub2 (by rw [hw₂dW, card_pair hp₁₄])
        have heq3 := eq_of_subset_of_card_le hsub3 (by rw [hw₃dW, card_pair hp₁₄])
        have hp1w2 : H.Adj p₁ w₂ := ((mem_neighborFinset H w₂ p₁).mp (mem_inter.mp (by rw [heq2]; simp)).1).symm
        have hp1w3 : H.Adj p₁ w₃ := ((mem_neighborFinset H w₃ p₁).mp (mem_inter.mp (by rw [heq3]; simp)).1).symm
        have hsubp1 : ({w₂, w₃} : Finset V) ⊆ H.neighborFinset p₁ ∩ W := by
          intro z hz
          rcases (by simpa using hz : z = w₂ ∨ z = w₃) with hz' | hz' <;> rw [hz']
          · exact mem_inter.mpr ⟨(mem_neighborFinset H p₁ w₂).mpr hp1w2, hw₂W⟩
          · exact mem_inter.mpr ⟨(mem_neighborFinset H p₁ w₃).mpr hp1w3, hw₃W⟩
        have := card_le_card hsubp1
        rw [card_pair hw₂₃, hp₁dW] at this; omega
      have hex_w1 : ∃ z ∈ ({p₁, p₄} : Finset V), H.Adj w₂ z := by
        have hne : ((H.neighborFinset w₂ ∩ W).erase w₃).card = 1 := by
          rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset H w₂ w₃).mpr hw₂w₃, hw₃W⟩), hw₂dW]
        obtain ⟨z, hz⟩ := card_eq_one.mp hne
        have hzm : z ∈ (H.neighborFinset w₂ ∩ W).erase w₃ := by rw [hz]; simp
        have hzw3 : z ≠ w₃ := (mem_erase.mp hzm).1
        have hz2 := (mem_erase.mp hzm).2
        have hadj := (mem_neighborFinset H w₂ z).mp (mem_inter.mp hz2).1
        have hzW := (mem_inter.mp hz2).2
        rw [hW_eq_4] at hzW
        rcases (by simpa using hzW : z = w₂ ∨ z = w₃ ∨ z = p₁ ∨ z = p₄) with hz' | hz' | hz' | hz'
        · rw [hz'] at hadj; exact absurd hadj (H.loopless.irrefl _)
        · exact absurd hz' hzw3
        · rw [hz'] at hadj; exact ⟨p₁, by simp, hadj⟩
        · rw [hz'] at hadj; exact ⟨p₄, by simp, hadj⟩
      obtain ⟨w₁, hw₁p, hw₂w₁⟩ := hex_w1
      obtain ⟨w₄, hw₄p, hw₁₄, hpair14⟩ : ∃ w₄ ∈ ({p₁, p₄} : Finset V), w₁ ≠ w₄ ∧
          ({w₁, w₄} : Finset V) = {p₁, p₄} := by
        rcases (by simpa using hw₁p : w₁ = p₁ ∨ w₁ = p₄) with h | h
        · exact ⟨p₄, by simp, h ▸ hp₁₄, by rw [h]⟩
        · exact ⟨p₁, by simp, h ▸ hp₁₄.symm, by rw [h, Finset.pair_comm]⟩
      have hw₁W : w₁ ∈ W := by rcases (by simpa using hw₁p : w₁ = p₁ ∨ w₁ = p₄) with h | h <;> rw [h] <;> assumption
      have hw₄W : w₄ ∈ W := by rcases (by simpa using hw₄p : w₄ = p₁ ∨ w₄ = p₄) with h | h <;> rw [h] <;> assumption
      have hw₁dW : (H.neighborFinset w₁ ∩ W).card = 1 := by
        rcases (by simpa using hw₁p : w₁ = p₁ ∨ w₁ = p₄) with h | h <;> rw [h] <;> assumption
      have hw₄dW : (H.neighborFinset w₄ ∩ W).card = 1 := by
        rcases (by simpa using hw₄p : w₄ = p₁ ∨ w₄ = p₄) with h | h <;> rw [h] <;> assumption
      have hw₁w₂ : H.Adj w₁ w₂ := hw₂w₁.symm
      have hnw₁w₃ : ¬ H.Adj w₁ w₃ := fun h => hHtri w₁ w₂ w₃ hw₁w₂ hw₂w₃ h
      have hw₃w₄ : H.Adj w₃ w₄ := by
        have hne : ((H.neighborFinset w₃ ∩ W).erase w₂).card = 1 := by
          rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_neighborFinset H w₃ w₂).mpr hw₂w₃.symm, hw₂W⟩), hw₃dW]
        obtain ⟨z, hz⟩ := card_eq_one.mp hne
        have hzm : z ∈ (H.neighborFinset w₃ ∩ W).erase w₂ := by rw [hz]; simp
        have hzw2 : z ≠ w₂ := (mem_erase.mp hzm).1
        have hz3 := (mem_erase.mp hzm).2
        have hadj := (mem_neighborFinset H w₃ z).mp (mem_inter.mp hz3).1
        have hzW := (mem_inter.mp hz3).2
        rw [hW_eq_4] at hzW
        have hz_in : z = w₂ ∨ z = w₃ ∨ z ∈ ({w₁, w₄} : Finset V) := by
          rw [hpair14]
          rcases mem_insert.mp hzW with rfl | h1
          · exact Or.inl rfl
          · rcases mem_insert.mp h1 with rfl | h2
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr h2)
        rcases hz_in with rfl | rfl | hz14
        · exact absurd rfl hzw2
        · exact absurd hadj (H.loopless.irrefl _)
        · rcases (by simpa using hz14 : z = w₁ ∨ z = w₄) with rfl | rfl
          · exact absurd hadj.symm hnw₁w₃
          · exact hadj
      have hnw₂w₄ : ¬ H.Adj w₂ w₄ := fun h => hHtri w₂ w₃ w₄ hw₂w₃ hw₃w₄ h
      have hnw₁w₄ : ¬ H.Adj w₁ w₄ := by
        intro h
        have hsub : ({w₂, w₄} : Finset V) ⊆ H.neighborFinset w₁ ∩ W := by
          intro z hz
          rcases (by simpa using hz : z = w₂ ∨ z = w₄) with hz' | hz' <;> rw [hz']
          · exact mem_inter.mpr ⟨(mem_neighborFinset H w₁ w₂).mpr hw₁w₂, hw₂W⟩
          · exact mem_inter.mpr ⟨(mem_neighborFinset H w₁ w₄).mpr h, hw₄W⟩
        have h24 : w₂ ≠ w₄ := hdisj12 w₂ (by simp) w₄ hw₄p
        have := card_le_card hsub
        rw [card_pair h24, hw₁dW] at this; omega
      have hw₂dB : (H.neighborFinset w₂ ∩ B).card = 1 := by have := hW_deg_split w₂ hw₂W; omega
      have hw₃dB : (H.neighborFinset w₃ ∩ B).card = 1 := by have := hW_deg_split w₃ hw₃W; omega
      have hw₁dB : (H.neighborFinset w₁ ∩ B).card = 2 := by have := hW_deg_split w₁ hw₁W; omega
      have hw₄dB : (H.neighborFinset w₄ ∩ B).card = 2 := by have := hW_deg_split w₄ hw₄W; omega
      obtain ⟨a', ha'eq⟩ := card_eq_one.mp hw₂dB
      obtain ⟨b', hb'eq⟩ := card_eq_one.mp hw₃dB
      have ha'm : a' ∈ H.neighborFinset w₂ ∩ B := by rw [ha'eq]; simp
      have hb'm : b' ∈ H.neighborFinset w₃ ∩ B := by rw [hb'eq]; simp
      have ha'B : a' ∈ B := (mem_inter.mp ha'm).2
      have hb'B : b' ∈ B := (mem_inter.mp hb'm).2
      have hw₂a' : H.Adj w₂ a' := (mem_neighborFinset H w₂ a').mp (mem_inter.mp ha'm).1
      have hw₃b' : H.Adj w₃ b' := (mem_neighborFinset H w₃ b').mp (mem_inter.mp hb'm).1
      have ha'b' : a' ≠ b' := fun h => hHtri w₂ w₃ a' hw₂w₃ (h ▸ hw₃b') hw₂a'
      have hBdiff : (B \ {a', b'}).card = 1 := by
        have hsub : ({a', b'} : Finset V) ⊆ B := by
          intro z hz; rcases (by simpa using hz : z = a' ∨ z = b') with rfl | rfl <;> assumption
        rw [card_sdiff_of_subset hsub, hBcard, card_pair ha'b']
      obtain ⟨c', hc'eq⟩ := card_eq_one.mp hBdiff
      have hc'm : c' ∈ B \ {a', b'} := by rw [hc'eq]; simp
      have hc'B : c' ∈ B := (mem_sdiff.mp hc'm).1
      have ha'c' : a' ≠ c' := fun h => (mem_sdiff.mp hc'm).2 (by simp [h])
      have hb'c' : b' ≠ c' := fun h => (mem_sdiff.mp hc'm).2 (by simp [h])
      have hB_eq : B = {a', b', c'} := by
        apply eq_of_subset_of_card_le
        · intro z hz
          by_cases h1 : z = a' ∨ z = b'
          · rcases h1 with rfl | rfl <;> simp
          · have : z ∈ B \ {a', b'} := mem_sdiff.mpr ⟨hz, by simp [not_or.mp h1]⟩
            rw [hc'eq, mem_singleton] at this; simp [this]
        · rw [card_insert_of_notMem (by simp [ha'b', ha'c']), card_pair hb'c', hBcard]
      have hnw₁a' : ¬ H.Adj w₁ a' := fun h => hHtri w₁ w₂ a' hw₁w₂ hw₂a' h
      have hw₁B_eq : H.neighborFinset w₁ ∩ B = {b', c'} := by
        apply eq_of_subset_of_card_le
        · intro z hz
          have hzB := (mem_inter.mp hz).2
          rw [hB_eq] at hzB
          rcases (by simpa using hzB : z = a' ∨ z = b' ∨ z = c') with hz' | hz' | hz'
          · rw [hz'] at hz; exact absurd ((mem_neighborFinset H w₁ a').mp (mem_inter.mp hz).1) hnw₁a'
          · rw [hz']; simp
          · rw [hz']; simp
        · rw [hw₁dB, card_pair hb'c']
      have hnw₄b' : ¬ H.Adj w₄ b' := fun h => hHtri w₄ w₃ b' hw₃w₄.symm hw₃b' h
      have hw₄B_eq : H.neighborFinset w₄ ∩ B = {a', c'} := by
        apply eq_of_subset_of_card_le
        · intro z hz
          have hzB := (mem_inter.mp hz).2
          rw [hB_eq] at hzB
          rcases (by simpa using hzB : z = a' ∨ z = b' ∨ z = c') with hz' | hz' | hz'
          · rw [hz']; simp
          · rw [hz'] at hz; exact absurd ((mem_neighborFinset H w₄ b').mp (mem_inter.mp hz).1) hnw₄b'
          · rw [hz']; simp
        · rw [hw₄dB, card_pair ha'c']
      have hw₁b' : H.Adj w₁ b' := (mem_neighborFinset H w₁ b').mp (mem_inter.mp (by rw [hw₁B_eq]; simp)).1
      have hw₁c' : H.Adj w₁ c' := (mem_neighborFinset H w₁ c').mp (mem_inter.mp (by rw [hw₁B_eq]; simp)).1
      have hw₄a' : H.Adj w₄ a' := (mem_neighborFinset H w₄ a').mp (mem_inter.mp (by rw [hw₄B_eq]; simp)).1
      have hw₄c' : H.Adj w₄ c' := (mem_neighborFinset H w₄ c').mp (mem_inter.mp (by rw [hw₄B_eq]; simp)).1
      have hnw₂b' : ¬ H.Adj w₂ b' := fun h => by
        have : b' ∈ H.neighborFinset w₂ ∩ B := mem_inter.mpr ⟨(mem_neighborFinset H w₂ b').mpr h, hb'B⟩
        rw [ha'eq, mem_singleton] at this; exact ha'b' this.symm
      have hnw₂c' : ¬ H.Adj w₂ c' := fun h => by
        have : c' ∈ H.neighborFinset w₂ ∩ B := mem_inter.mpr ⟨(mem_neighborFinset H w₂ c').mpr h, hc'B⟩
        rw [ha'eq, mem_singleton] at this; exact ha'c' this.symm
      have hnw₃a' : ¬ H.Adj w₃ a' := fun h => by
        have : a' ∈ H.neighborFinset w₃ ∩ B := mem_inter.mpr ⟨(mem_neighborFinset H w₃ a').mpr h, ha'B⟩
        rw [hb'eq, mem_singleton] at this; exact ha'b' this
      have hnw₃c' : ¬ H.Adj w₃ c' := fun h => by
        have : c' ∈ H.neighborFinset w₃ ∩ B := mem_inter.mpr ⟨(mem_neighborFinset H w₃ c').mpr h, hc'B⟩
        rw [hb'eq, mem_singleton] at this; exact hb'c' this.symm
      have hua' : H.Adj u a' := (mem_neighborFinset H u a').mp (by rw [hNu]; exact ha'B)
      have hub' : H.Adj u b' := (mem_neighborFinset H u b').mp (by rw [hNu]; exact hb'B)
      have huc' : H.Adj u c' := (mem_neighborFinset H u c').mp (by rw [hNu]; exact hc'B)
      have hU4_eq : U4 = {u, a', b', c'} := by
        rw [hU4def]; change insert u B = insert u {a', b', c'}; rw [hB_eq]
      exact hasNZ4Flow_M8 G hl hsimp H hHadj hcard8' u a' b' c' w₁ w₂ w₃ w₄
        ⟨hua'.ne, hub'.ne, huc'.ne, ha'b', ha'c', hb'c'⟩
        (hU4_eq ▸ (mem_sdiff.mp hw₁W).2) (hU4_eq ▸ (mem_sdiff.mp hw₂W).2)
        (hU4_eq ▸ (mem_sdiff.mp hw₃W).2) (hU4_eq ▸ (mem_sdiff.mp hw₄W).2)
        ⟨hw₁w₂.ne, (hdisj12 w₃ (by simp) w₁ hw₁p).symm, hw₁₄, hw₂₃, hdisj12 w₂ (by simp) w₄ hw₄p, hw₃w₄.ne⟩
        hua' hub' huc' hw₁w₂ hw₂w₃ hw₃w₄ hw₂a'.symm hw₄a'.symm hw₁b'.symm hw₃b'.symm hw₁c'.symm hw₄c'.symm
        (fun h => hHtri a' u b' hua'.symm hub' h)
        (fun h => hHtri a' u c' hua'.symm huc' h)
        (fun h => hHtri b' u c' hub'.symm huc' h)
        (fun h => hW_not_u w₁ hw₁W h.symm) (fun h => hW_not_u w₂ hw₂W h.symm)
        (fun h => hW_not_u w₃ hw₃W h.symm) (fun h => hW_not_u w₄ hw₄W h.symm)
        (fun h => hnw₁a' h.symm) (fun h => hnw₃a' h.symm)
        (fun h => hnw₂b' h.symm) (fun h => hnw₄b' h.symm)
        (fun h => hnw₂c' h.symm) (fun h => hnw₃c' h.symm)
        hnw₁w₃ hnw₁w₄ hnw₂w₄

/- Modular inductive reduction steps -/

/-- Step 1: Delete a loop `e₀`. -/
private lemma reduce_loop {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hbr : G.IsBridgeless) (hsub : ∀ v, G.deg v ≤ 3)
    (hdeg3 : (univ.filter (fun v => G.deg v = 3)).card ≤ 8)
    (e₀ : E) (he₀ : G.src e₀ = G.dst e₀)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : MGraph V' E'), Fintype.card E' + Fintype.card V' < Fintype.card E + Fintype.card V →
      G'.IsBridgeless → (∀ v, G'.deg v ≤ 3) → (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 →
      G'.HasNZ4Flow) :
    G.HasNZ4Flow := by
  classical
  let E' := {e : E // e ≠ e₀}
  let G' : MGraph V E' := ⟨fun e => G.src e.1, fun e => G.dst e.1⟩
  have hcardE' : Fintype.card E' < Fintype.card E :=
    card_subtype_lt_of_not (fun e : E => e ≠ e₀) e₀ (by simp)
  have hdegG' : ∀ v, G'.deg v + G.incDeg e₀ v = G.deg v := by
    intro v
    have hs := sum_fintype_split (fun e : E => e ≠ e₀) (fun e => G.incDeg e v)
    have hf : univ.filter (fun e : E => ¬ e ≠ e₀) = {e₀} := by ext e; simp
    rw [hf, sum_singleton] at hs
    exact hs
  have hsub' : ∀ v, G'.deg v ≤ 3 := fun v => by have := hdegG' v; have := hsub v; omega
  have hdeg3' : (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 := by
    refine le_trans (card_le_card ?_) hdeg3
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    have := hdegG' v; have := hsub v; omega
  have hbr' : G'.IsBridgeless := by
    intro A
    have hs := sum_fintype_split (fun e : E => e ≠ e₀) (fun e => if G.crosses A e then 1 else 0)
    have hf : univ.filter (fun e : E => ¬ e ≠ e₀) = {e₀} := by ext e; simp
    rw [hf, sum_singleton] at hs
    have hnc : ¬ G.crosses A e₀ := by simp [MGraph.crosses, he₀]
    simp only [hnc, ↓reduceIte, add_zero] at hs
    change G'.cutCard A = G.cutCard A at hs
    rw [hs]; exact hbr A
  obtain ⟨f', hf'nz, hf'flow⟩ := ih V E' G' (by omega) hbr' hsub' hdeg3'
  let f : E → V4 := fun e => if h : e = e₀ then (1, 0) else f' ⟨e, h⟩
  refine ⟨f, ?_, ?_⟩
  · intro e; simp only [f]; split_ifs with h
    · decide
    · exact hf'nz ⟨e, h⟩
  · intro v
    have hs := sum_fintype_split (fun e : E => e ≠ e₀) (fun e => G.incFlow f e v)
    have hf : univ.filter (fun e : E => ¬ e ≠ e₀) = {e₀} := by ext e; simp
    rw [hf, sum_singleton] at hs
    have h1 : (∑ e : E', G.incFlow f e.1 v) = G'.netFlow f' v := by
      apply sum_congr rfl
      intro e _; simp [f, e.2, MGraph.incFlow, G']
    have h2 : G.incFlow f e₀ v = 0 := by
      unfold MGraph.incFlow
      rw [he₀]
      split_ifs
      · exact v4_add_self _
      · simp
    unfold MGraph.netFlow
    rw [← hs, h1, hf'flow v, h2, add_zero]

/-- Step 2: Delete an isolated vertex `v₀` (degree 0). -/
private lemma reduce_deg0 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hbr : G.IsBridgeless) (hsub : ∀ v, G.deg v ≤ 3)
    (hdeg3 : (univ.filter (fun v => G.deg v = 3)).card ≤ 8)
    (v₀ : V) (hv₀ : G.deg v₀ = 0)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : MGraph V' E'), Fintype.card E' + Fintype.card V' < Fintype.card E + Fintype.card V →
      G'.IsBridgeless → (∀ v, G'.deg v ≤ 3) → (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 →
      G'.HasNZ4Flow) :
    G.HasNZ4Flow := by
  classical
  have hinc0 : ∀ e : E, G.src e ≠ v₀ ∧ G.dst e ≠ v₀ := by
    intro e
    have hle : G.incDeg e v₀ ≤ G.deg v₀ :=
      Finset.single_le_sum (f := fun e => G.incDeg e v₀) (fun _ _ => Nat.zero_le _) (mem_univ e)
    rw [hv₀] at hle
    unfold MGraph.incDeg at hle
    by_cases hs : G.src e = v₀
    · simp [hs] at hle
    · by_cases hd : G.dst e = v₀
      · simp [hd] at hle
      · exact ⟨hs, hd⟩
  let V' := {v : V // v ≠ v₀}
  let G' : MGraph V' E := ⟨fun e => ⟨G.src e, (hinc0 e).1⟩, fun e => ⟨G.dst e, (hinc0 e).2⟩⟩
  have hcardV' : Fintype.card V' < Fintype.card V :=
    card_subtype_lt_of_not (fun v : V => v ≠ v₀) v₀ (by simp)
  have hdegG' : ∀ v : V', G'.deg v = G.deg v.1 := by
    rintro ⟨v, hv⟩
    apply sum_congr rfl; intro e _
    simp [V', MGraph.incDeg, G']
  have hsub' : ∀ v : V', G'.deg v ≤ 3 := fun v => by rw [hdegG' v]; exact hsub v.1
  have hdeg3' : (univ.filter (fun v : V' => G'.deg v = 3)).card ≤ 8 := by
    refine le_trans ?_ hdeg3
    rw [← card_image_of_injective _ Subtype.val_injective]
    apply card_le_card
    intro x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    rwa [← hdegG' v]
  have hbr' : G'.IsBridgeless := by
    intro A'
    set A : Finset V := A'.image Subtype.val
    have hcut : G'.cutCard A' = G.cutCard A := by
      apply sum_congr rfl; intro e _
      have h1 : G'.src e ∈ A' ↔ G.src e ∈ A := (mem_image_val_iff A' (G'.src e)).symm
      have h2 : G'.dst e ∈ A' ↔ G.dst e ∈ A := (mem_image_val_iff A' (G'.dst e)).symm
      simp [MGraph.crosses, h1, h2]
    rw [hcut]; exact hbr A
  obtain ⟨f, hfnz, hfflow⟩ := ih V' E G' (by omega) hbr' hsub' hdeg3'
  refine ⟨f, hfnz, fun v => ?_⟩
  by_cases hv : v = v₀
  · subst hv
    unfold MGraph.netFlow
    apply sum_eq_zero; intro e _
    exact incFlow_eq_zero_of_ne G f e v (hinc0 e).1 (hinc0 e).2
  · have h := hfflow ⟨v, hv⟩
    rw [← h]
    apply sum_congr rfl; intro e _
    simp [V', MGraph.incFlow, G']

/-- Step 3: Smooth a degree-2 vertex `v₀` in a loopless graph. -/
private lemma reduce_deg2 {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hbr : G.IsBridgeless) (hsub : ∀ v, G.deg v ≤ 3)
    (hdeg3 : (univ.filter (fun v => G.deg v = 3)).card ≤ 8)
    (v₀ : V) (hv₀ : G.deg v₀ = 2)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : MGraph V' E'), Fintype.card E' + Fintype.card V' < Fintype.card E + Fintype.card V →
      G'.IsBridgeless → (∀ v, G'.deg v ≤ 3) → (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 →
      G'.HasNZ4Flow) :
    G.HasNZ4Flow := by
  classical
  have hinc2 : (univ.filter (fun e : E => G.src e = v₀ ∨ G.dst e = v₀)).card = 2 := by
    rw [card_filter_inc_eq_deg G hl v₀, hv₀]
  obtain ⟨e₁, e₂, he₁₂, hfeq⟩ := Finset.card_eq_two.mp hinc2
  have he₁_m : e₁ ∈ univ.filter (fun e : E => G.src e = v₀ ∨ G.dst e = v₀) := by rw [hfeq]; simp
  have he₂_m : e₂ ∈ univ.filter (fun e : E => G.src e = v₀ ∨ G.dst e = v₀) := by rw [hfeq]; simp
  have he₁_inc : G.src e₁ = v₀ ∨ G.dst e₁ = v₀ := (mem_filter.mp he₁_m).2
  have he₂_inc : G.src e₂ = v₀ ∨ G.dst e₂ = v₀ := (mem_filter.mp he₂_m).2
  have hother_not_inc : ∀ e : E, e ≠ e₁ → e ≠ e₂ → G.src e ≠ v₀ ∧ G.dst e ≠ v₀ := by
    intro e h1 h2
    by_contra h
    rw [not_and_or, not_not, not_not] at h
    have : e ∈ univ.filter (fun e : E => G.src e = v₀ ∨ G.dst e = v₀) := mem_filter.mpr ⟨mem_univ _, h⟩
    rw [hfeq] at this; simp [h1, h2] at this
  set x := G.other e₁ v₀
  set y := G.other e₂ v₀
  have hxne : x ≠ v₀ := other_ne_of_loopless G hl e₁ v₀ he₁_inc
  have hyne : y ≠ v₀ := other_ne_of_loopless G hl e₂ v₀ he₂_inc
  let V' := {v : V // v ≠ v₀}
  let E' := {e : E // e ≠ e₂}
  let G' : MGraph V' E' :=
    ⟨fun e => if h : e.1 = e₁ then ⟨x, hxne⟩ else ⟨G.src e.1, (hother_not_inc e.1 h e.2).1⟩,
     fun e => if h : e.1 = e₁ then ⟨y, hyne⟩ else ⟨G.dst e.1, (hother_not_inc e.1 h e.2).2⟩⟩
  have hcardV' : Fintype.card V' < Fintype.card V :=
    card_subtype_lt_of_not (fun v : V => v ≠ v₀) v₀ (by simp)
  have hcardE' : Fintype.card E' < Fintype.card E :=
    card_subtype_lt_of_not (fun e : E => e ≠ e₂) e₂ (by simp)
  have hdegG' : ∀ w : V', G'.deg w = G.deg w.1 := by
    rintro ⟨w, hw⟩
    have h1 := sum_fintype_split (fun e : E' => e.1 ≠ e₁) (fun e => G'.incDeg e ⟨w, hw⟩)
    have hf1 : univ.filter (fun e : E' => ¬ e.1 ≠ e₁) = {⟨e₁, he₁₂⟩} := by
      ext e; simp [E', Subtype.ext_iff]
    rw [hf1, sum_singleton] at h1
    have h2 := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂) (fun e => G.incDeg e w)
    rw [filter_not_ne2 e₁ e₂, sum_pair he₁₂] at h2
    have hcomm : (∑ e : {e : E' // e.1 ≠ e₁}, G'.incDeg e.1 ⟨w, hw⟩) =
        (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, G.incDeg e.1 w) := by
      apply Fintype.sum_equiv
        { toFun := fun e => ⟨e.1.1, e.2, e.1.2⟩
          invFun := fun e => ⟨⟨e.1, e.2.2⟩, e.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      intro e
      simp [V', MGraph.incDeg, G', e.2]
    have hrem : G'.incDeg ⟨e₁, he₁₂⟩ ⟨w, hw⟩ = G.incDeg e₁ w + G.incDeg e₂ w := by
      rw [incDeg_other_eq G hl e₁ v₀ w he₁_inc hw,
          incDeg_other_eq G hl e₂ v₀ w he₂_inc hw]
      simp [V', MGraph.incDeg, G', x, y]
    unfold MGraph.deg
    rw [← h1, ← h2, hcomm, hrem]
  have hsub' : ∀ w : V', G'.deg w ≤ 3 := fun w => by rw [hdegG' w]; exact hsub w.1
  have hdeg3' : (univ.filter (fun w : V' => G'.deg w = 3)).card ≤ 8 := by
    refine le_trans ?_ hdeg3
    rw [← card_image_of_injective _ Subtype.val_injective]
    apply card_le_card
    intro w hw
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hw
    simp only [mem_filter, mem_univ, true_and] at hz ⊢
    rwa [← hdegG' z]
  have hbr' : G'.IsBridgeless := by
    intro A'
    set A : Finset V := A'.image Subtype.val
    have hv₀A : v₀ ∉ A := by
      simp only [A, mem_image, not_exists, not_and]
      intro z _ hz; exact z.2 hz
    set B : Finset V := if x ∈ A ∧ y ∈ A then insert v₀ A else A
    have hcut : G'.cutCard A' = G.cutCard B := by
      have h1 := sum_fintype_split (fun e : E' => e.1 ≠ e₁)
        (fun e => if G'.crosses A' e then 1 else 0)
      have hf1 : univ.filter (fun e : E' => ¬ e.1 ≠ e₁) = {⟨e₁, he₁₂⟩} := by
        ext e; simp [E', Subtype.ext_iff]
      rw [hf1, sum_singleton] at h1
      have h2 := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂)
        (fun e => if G.crosses B e then 1 else 0)
      rw [filter_not_ne2 e₁ e₂, sum_pair he₁₂] at h2
      have hcomm : (∑ e : {e : E' // e.1 ≠ e₁}, if G'.crosses A' e.1 then 1 else 0) =
          (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, if G.crosses B e.1 then 1 else 0) := by
        apply Fintype.sum_equiv
          { toFun := fun e => ⟨e.1.1, e.2, e.1.2⟩
            invFun := fun e => ⟨⟨e.1, e.2.2⟩, e.2.1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        intro e
        have hns := (hother_not_inc e.1.1 e.2 e.1.2).1
        have hnd := (hother_not_inc e.1.1 e.2 e.1.2).2
        have hBsrc : G.src e.1.1 ∈ B ↔ G.src e.1.1 ∈ A := by
          simp only [B]; split_ifs <;> simp [hns]
        have hBdst : G.dst e.1.1 ∈ B ↔ G.dst e.1.1 ∈ A := by
          simp only [B]; split_ifs <;> simp [hnd]
        have hm1 : (⟨G.src e.1.1, hns⟩ : V') ∈ A' ↔ G.src e.1.1 ∈ A :=
          (mem_image_val_iff A' ⟨G.src e.1.1, hns⟩).symm
        have hm2 : (⟨G.dst e.1.1, hnd⟩ : V') ∈ A' ↔ G.dst e.1.1 ∈ A :=
          (mem_image_val_iff A' ⟨G.dst e.1.1, hnd⟩).symm
        simp [MGraph.crosses, G', e.2, hm1, hm2, hBsrc, hBdst]
      have hrem : (if G'.crosses A' ⟨e₁, he₁₂⟩ then 1 else 0) =
          (if G.crosses B e₁ then 1 else 0) + (if G.crosses B e₂ then 1 else 0) := by
        have hmx : (⟨x, hxne⟩ : V') ∈ A' ↔ x ∈ A := (mem_image_val_iff A' ⟨x, hxne⟩).symm
        have hmy : (⟨y, hyne⟩ : V') ∈ A' ↔ y ∈ A := (mem_image_val_iff A' ⟨y, hyne⟩).symm
        have hc' : G'.crosses A' ⟨e₁, he₁₂⟩ ↔ ((x ∈ A) ≠ (y ∈ A)) := by
          simp [MGraph.crosses, G', hmx, hmy]
        have hc1 : G.crosses B e₁ ↔ ((v₀ ∈ B) ≠ (x ∈ B)) := crosses_other_iff G e₁ v₀ B he₁_inc
        have hc2 : G.crosses B e₂ ↔ ((v₀ ∈ B) ≠ (y ∈ B)) := crosses_other_iff G e₂ v₀ B he₂_inc
        simp only [hc1, hc2, hc', B]
        by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> simp [hxA, hyA, hv₀A]
      unfold MGraph.cutCard
      rw [← h1, ← h2, hcomm, hrem]
    rw [hcut]; exact hbr B
  obtain ⟨f', hf'nz, hf'flow⟩ := ih V' E' G' (by omega) hbr' hsub' hdeg3'
  set α : V4 := f' ⟨e₁, he₁₂⟩
  let f : E → V4 := fun e => if h : e = e₂ then α else f' ⟨e, h⟩
  refine ⟨f, ?_, ?_⟩
  · intro e; simp only [f]; split_ifs with h
    · exact hf'nz ⟨e₁, he₁₂⟩
    · exact hf'nz ⟨e, h⟩
  · intro w
    by_cases hw : w = v₀
    · subst hw
      have h2 := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂) (fun e => G.incFlow f e w)
      rw [filter_not_ne2 e₁ e₂, sum_pair he₁₂] at h2
      have hzero : (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, G.incFlow f e.1 w) = 0 := by
        apply sum_eq_zero; intro e _
        exact incFlow_eq_zero_of_ne G f e.1 w
          (hother_not_inc e.1 e.2.1 e.2.2).1 (hother_not_inc e.1 e.2.1 e.2.2).2
      have hf1 : G.incFlow f e₁ w = α := by
        rw [incFlow_of_incDeg_eq_one G hl f e₁ w ((incDeg_eq_one_iff_of_loopless G hl e₁ w).mpr he₁_inc)]
        simp [f, he₁₂, α]
      have hf2' : G.incFlow f e₂ w = α := by
        rw [incFlow_of_incDeg_eq_one G hl f e₂ w ((incDeg_eq_one_iff_of_loopless G hl e₂ w).mpr he₂_inc)]
        simp [f]
      unfold MGraph.netFlow
      rw [← h2, hzero, zero_add, hf1, hf2', v4_add_self]
    · have h1 := sum_fintype_split (fun e : E' => e.1 ≠ e₁) (fun e => G'.incFlow f' e ⟨w, hw⟩)
      have hf1 : univ.filter (fun e : E' => ¬ e.1 ≠ e₁) = {⟨e₁, he₁₂⟩} := by
        ext e; simp [E', Subtype.ext_iff]
      rw [hf1, sum_singleton] at h1
      have h2 := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂) (fun e => G.incFlow f e w)
      rw [filter_not_ne2 e₁ e₂, sum_pair he₁₂] at h2
      have hcomm : (∑ e : {e : E' // e.1 ≠ e₁}, G'.incFlow f' e.1 ⟨w, hw⟩) =
          (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂}, G.incFlow f e.1 w) := by
        apply Fintype.sum_equiv
          { toFun := fun e => ⟨e.1.1, e.2, e.1.2⟩
            invFun := fun e => ⟨⟨e.1, e.2.2⟩, e.2.1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        intro e
        simp [V', MGraph.incFlow, G', f, e.2, e.1.2]
      have hrem : G'.incFlow f' ⟨e₁, he₁₂⟩ ⟨w, hw⟩ = G.incFlow f e₁ w + G.incFlow f e₂ w := by
        rw [incFlow_other_eq G hl f e₁ v₀ w he₁_inc hw,
            incFlow_other_eq G hl f e₂ v₀ w he₂_inc hw]
        have hfe1 : f e₁ = α := by simp [f, he₁₂, α]
        have hfe2 : f e₂ = α := by simp [f]
        simp [V', MGraph.incFlow, G', x, y, hfe1, hfe2, α]
      unfold MGraph.netFlow
      rw [← h2, ← hcomm, ← hrem, h1]
      exact hf'flow ⟨w, hw⟩

/-- Step 4a: Eliminate a triple edge `{e₁, e₂, e₃}` between `u` and `v`. -/
private lemma reduce_triple {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hbr : G.IsBridgeless) (hreg : ∀ v, G.deg v = 3) (hcardV8 : Fintype.card V ≤ 8)
    (u v : V) (huv : u ≠ v) (e₁ e₂ eu : E)
    (he₁₂ : e₁ ≠ e₂) (heu_ne1 : eu ≠ e₁) (heu_ne2 : eu ≠ e₂)
    (he₁u : G.src e₁ = u) (he₁v : G.dst e₁ = v)
    (he₂_ends : (G.src e₂ = u ∧ G.dst e₂ = v) ∨ (G.src e₂ = v ∧ G.dst e₂ = u))
    (heu_inc : G.src eu = u ∨ G.dst eu = u) (hev_inc : G.src eu = v ∨ G.dst eu = v)
    (hnot_u : ∀ e : E, e ≠ e₁ → e ≠ e₂ → e ≠ eu → G.src e ≠ u ∧ G.dst e ≠ u)
    (hnot_v : ∀ e : E, e ≠ e₁ → e ≠ e₂ → e ≠ eu → G.src e ≠ v ∧ G.dst e ≠ v)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : MGraph V' E'), Fintype.card E' + Fintype.card V' < Fintype.card E + Fintype.card V →
      G'.IsBridgeless → (∀ v, G'.deg v ≤ 3) → (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 →
      G'.HasNZ4Flow) :
    G.HasNZ4Flow := by
  classical
  let V' := {w : V // w ≠ u ∧ w ≠ v}
  let E' := {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu}
  let G' : MGraph V' E' :=
    ⟨fun e => ⟨G.src e.1, (hnot_u e.1 e.2.1 e.2.2.1 e.2.2.2).1,
                         (hnot_v e.1 e.2.1 e.2.2.1 e.2.2.2).1⟩,
     fun e => ⟨G.dst e.1, (hnot_u e.1 e.2.1 e.2.2.1 e.2.2.2).2,
                         (hnot_v e.1 e.2.1 e.2.2.1 e.2.2.2).2⟩⟩
  have hcardV' : Fintype.card V' < Fintype.card V :=
    card_subtype_lt_of_not (fun w : V => w ≠ u ∧ w ≠ v) u (by simp)
  have hcardE' : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_le _
  have h3not : ∀ e : E, e = e₁ ∨ e = e₂ ∨ e = eu → ∀ w : V', G.src e ≠ w.1 ∧ G.dst e ≠ w.1 := by
    intro e he w
    rcases he with rfl | rfl | rfl
    · exact ⟨fun h => w.2.1 (he₁u.symm.trans h).symm, fun h => w.2.2 (he₁v.symm.trans h).symm⟩
    · rcases he₂_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => w.2.1 (h1.symm.trans h).symm, fun h => w.2.2 (h2.symm.trans h).symm⟩
      · exact ⟨fun h => w.2.2 (h1.symm.trans h).symm, fun h => w.2.1 (h2.symm.trans h).symm⟩
    · rcases heu_inc with hs | hd <;> rcases hev_inc with hs' | hd'
      · exact absurd (hs.symm.trans hs') huv
      · exact ⟨fun h => w.2.1 (hs.symm.trans h).symm, fun h => w.2.2 (hd'.symm.trans h).symm⟩
      · exact ⟨fun h => w.2.2 (hs'.symm.trans h).symm, fun h => w.2.1 (hd.symm.trans h).symm⟩
      · exact absurd (hd.symm.trans hd') huv
  have hdegG' : ∀ w : V', G'.deg w = G.deg w.1 := by
    rintro ⟨w, hwu, hwv⟩
    have hs := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu) (fun e => G.incDeg e w)
    have hzero : (∑ e ∈ univ.filter (fun e : E => ¬ (e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu)), G.incDeg e w) = 0 := by
      rw [filter_not_ne3 e₁ e₂ eu]
      apply sum_eq_zero; intro e he
      have h3 : e = e₁ ∨ e = e₂ ∨ e = eu := by simpa using he
      exact incDeg_eq_zero_of_ne G e w (h3not e h3 ⟨w, hwu, hwv⟩).1 (h3not e h3 ⟨w, hwu, hwv⟩).2
    rw [hzero, add_zero] at hs
    unfold MGraph.deg
    rw [← hs]
    apply sum_congr rfl; intro e _
    simp [V', MGraph.incDeg, G']
  have hsub' : ∀ w : V', G'.deg w ≤ 3 := fun w => by rw [hdegG' w, hreg w.1]
  have hdeg3' : (univ.filter (fun w : V' => G'.deg w = 3)).card ≤ 8 := by
    calc (univ.filter (fun w : V' => G'.deg w = 3)).card
        ≤ Fintype.card V' := card_le_univ _
      _ ≤ 8 := by omega
  have hbr' : G'.IsBridgeless := by
    intro A'
    set A : Finset V := A'.image Subtype.val
    have huA : u ∉ A := by simp only [A, mem_image, not_exists, not_and]; intro z _ hz; exact z.2.1 hz
    have hvA : v ∉ A := by simp only [A, mem_image, not_exists, not_and]; intro z _ hz; exact z.2.2 hz
    have hcut : G'.cutCard A' = G.cutCard A := by
      have hs := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu)
        (fun e => if G.crosses A e then 1 else 0)
      have hzero : (∑ e ∈ univ.filter (fun e : E => ¬ (e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu)),
          if G.crosses A e then 1 else 0) = 0 := by
        rw [filter_not_ne3 e₁ e₂ eu]
        apply sum_eq_zero; intro e he
        have h3 : e = e₁ ∨ e = e₂ ∨ e = eu := by simpa using he
        have hnc : ¬ G.crosses A e := by
          unfold MGraph.crosses
          rcases h3 with rfl | rfl | rfl
          · simp [he₁u, he₁v, huA, hvA]
          · rcases he₂_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, huA, hvA]
          · rcases heu_inc with hs1 | hd1 <;> rcases hev_inc with hs2 | hd2
            · exact absurd (hs1.symm.trans hs2) huv
            · simp [hs1, hd2, huA, hvA]
            · simp [hs2, hd1, huA, hvA]
            · exact absurd (hd1.symm.trans hd2) huv
        simp [hnc]
      rw [hzero, add_zero] at hs
      unfold MGraph.cutCard
      rw [← hs]
      apply sum_congr rfl; intro e _
      have h1 : G'.src e ∈ A' ↔ G.src e.1 ∈ A := (mem_image_val_iff A' (G'.src e)).symm
      have h2 : G'.dst e ∈ A' ↔ G.dst e.1 ∈ A := (mem_image_val_iff A' (G'.dst e)).symm
      simp [MGraph.crosses, h1, h2]
    rw [hcut]; exact hbr A
  obtain ⟨f', hf'nz, hf'flow⟩ := ih V' E' G' (by omega) hbr' hsub' hdeg3'
  let f : E → V4 := fun e =>
    if h1 : e = e₁ then (1, 0)
    else if h2 : e = e₂ then (0, 1)
    else if h3 : e = eu then (1, 1)
    else f' ⟨e, h1, h2, h3⟩
  have he₂u : G.src e₂ = u ∨ G.dst e₂ = u := by rcases he₂_ends with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [h]
  have he₂v : G.src e₂ = v ∨ G.dst e₂ = v := by rcases he₂_ends with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h]
  refine ⟨f, ?_, ?_⟩
  · intro e; simp only [f]; split_ifs with h1 h2 h3
    · decide
    · decide
    · decide
    · exact hf'nz ⟨e, h1, h2, h3⟩
  · intro w
    have hs := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu) (fun e => G.incFlow f e w)
    rw [filter_not_ne3 e₁ e₂ eu, sum_insert (by simp [he₁₂, heu_ne1.symm]), sum_pair heu_ne2.symm] at hs
    unfold MGraph.netFlow
    rw [← hs]
    by_cases hwu : w = u
    · subst hwu
      have hz : (∑ e : E', G.incFlow f e.1 w) = 0 := by
        apply sum_eq_zero; intro e _
        exact incFlow_eq_zero_of_ne G f e.1 w
          (hnot_u e.1 e.2.1 e.2.2.1 e.2.2.2).1 (hnot_u e.1 e.2.1 e.2.2.1 e.2.2.2).2
      rw [hz, zero_add,
        incFlow_of_incDeg_eq_one G hl f e₁ w ((incDeg_eq_one_iff_of_loopless G hl e₁ w).mpr (Or.inl he₁u)),
        incFlow_of_incDeg_eq_one G hl f e₂ w ((incDeg_eq_one_iff_of_loopless G hl e₂ w).mpr he₂u),
        incFlow_of_incDeg_eq_one G hl f eu w ((incDeg_eq_one_iff_of_loopless G hl eu w).mpr heu_inc)]
      simp only [f, ↓reduceDIte, he₁₂.symm, heu_ne1, heu_ne2]
      decide
    · by_cases hwv : w = v
      · subst hwv
        have hz : (∑ e : E', G.incFlow f e.1 w) = 0 := by
          apply sum_eq_zero; intro e _
          exact incFlow_eq_zero_of_ne G f e.1 w
            (hnot_v e.1 e.2.1 e.2.2.1 e.2.2.2).1 (hnot_v e.1 e.2.1 e.2.2.1 e.2.2.2).2
        rw [hz, zero_add,
          incFlow_of_incDeg_eq_one G hl f e₁ w ((incDeg_eq_one_iff_of_loopless G hl e₁ w).mpr (Or.inr he₁v)),
          incFlow_of_incDeg_eq_one G hl f e₂ w ((incDeg_eq_one_iff_of_loopless G hl e₂ w).mpr he₂v),
          incFlow_of_incDeg_eq_one G hl f eu w ((incDeg_eq_one_iff_of_loopless G hl eu w).mpr hev_inc)]
        simp only [f, ↓reduceDIte, he₁₂.symm, heu_ne1, heu_ne2]
        decide
      · let hw' : V' := ⟨w, hwu, hwv⟩
        have h1 : G.incFlow f e₁ w = 0 := incFlow_eq_zero_of_ne G f e₁ w
          (h3not e₁ (Or.inl rfl) hw').1 (h3not e₁ (Or.inl rfl) hw').2
        have h2 : G.incFlow f e₂ w = 0 := incFlow_eq_zero_of_ne G f e₂ w
          (h3not e₂ (Or.inr (Or.inl rfl)) hw').1 (h3not e₂ (Or.inr (Or.inl rfl)) hw').2
        have h3 : G.incFlow f eu w = 0 := incFlow_eq_zero_of_ne G f eu w
          (h3not eu (Or.inr (Or.inr rfl)) hw').1 (h3not eu (Or.inr (Or.inr rfl)) hw').2
        rw [h1, h2, h3, add_zero, add_zero, add_zero]
        have heq : (∑ e : E', G.incFlow f e.1 w) = G'.netFlow f' ⟨w, hwu, hwv⟩ := by
          apply sum_congr rfl; intro e _
          simp [V', MGraph.incFlow, G', f, e.2.1, e.2.2.1, e.2.2.2]
        rw [heq]; exact hf'flow ⟨w, hwu, hwv⟩

/-- Step 4b: Reduce a double edge `{e₁, e₂}` between `u` and `v` with distinct outgoing edges `eu ≠ ev`. -/
private lemma reduce_double {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hbr : G.IsBridgeless) (hreg : ∀ v, G.deg v = 3) (hcardV8 : Fintype.card V ≤ 8)
    (u v : V) (e₁ e₂ eu ev : E)
    (he₁₂ : e₁ ≠ e₂) (htriple : eu ≠ ev)
    (heu_ne1 : eu ≠ e₁) (heu_ne2 : eu ≠ e₂) (hev_ne1 : ev ≠ e₁) (hev_ne2 : ev ≠ e₂)
    (he₁u : G.src e₁ = u) (he₁v : G.dst e₁ = v)
    (he₂_ends : (G.src e₂ = u ∧ G.dst e₂ = v) ∨ (G.src e₂ = v ∧ G.dst e₂ = u))
    (heu_inc : G.src eu = u ∨ G.dst eu = u) (hev_inc : G.src ev = v ∨ G.dst ev = v)
    (hnot_u : ∀ e : E, e ≠ e₁ → e ≠ e₂ → e ≠ eu → G.src e ≠ u ∧ G.dst e ≠ u)
    (hnot_v : ∀ e : E, e ≠ e₁ → e ≠ e₂ → e ≠ ev → G.src e ≠ v ∧ G.dst e ≠ v)
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : MGraph V' E'), Fintype.card E' + Fintype.card V' < Fintype.card E + Fintype.card V →
      G'.IsBridgeless → (∀ v, G'.deg v ≤ 3) → (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 →
      G'.HasNZ4Flow) :
    G.HasNZ4Flow := by
  classical
  set x := G.other eu u
  set y := G.other ev v
  have hx_ne_u : x ≠ u := other_ne_of_loopless G hl eu u heu_inc
  have hx_ne_v : x ≠ v := by
    intro hxv
    have heu_v : G.src eu = v ∨ G.dst eu = v := by
      have : v ∈ s(G.src eu, G.dst eu) := by
        rw [← sym2_other_eq G eu u heu_inc]; change v ∈ s(u, x); rw [hxv]; simp
      simpa [eq_comm] using this
    have hnv := hnot_v eu heu_ne1 heu_ne2 htriple
    rcases heu_v with h | h
    · exact hnv.1 h
    · exact hnv.2 h
  have hy_ne_v : y ≠ v := other_ne_of_loopless G hl ev v hev_inc
  have hy_ne_u : y ≠ u := by
    intro hyu
    have hev_u : G.src ev = u ∨ G.dst ev = u := by
      have : u ∈ s(G.src ev, G.dst ev) := by
        rw [← sym2_other_eq G ev v hev_inc]; change u ∈ s(v, y); rw [hyu]; simp
      simpa [eq_comm] using this
    have hnu := hnot_u ev hev_ne1 hev_ne2 htriple.symm
    rcases hev_u with h | h
    · exact hnu.1 h
    · exact hnu.2 h
  let V' := {w : V // w ≠ u ∧ w ≠ v}
  let E' := {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ ev}
  have heu_in : eu ≠ e₁ ∧ eu ≠ e₂ ∧ eu ≠ ev := ⟨heu_ne1, heu_ne2, htriple⟩
  let G' : MGraph V' E' :=
    ⟨fun e => if h : e.1 = eu then ⟨x, hx_ne_u, hx_ne_v⟩
              else ⟨G.src e.1, (hnot_u e.1 e.2.1 e.2.2.1 h).1, (hnot_v e.1 e.2.1 e.2.2.1 e.2.2.2).1⟩,
     fun e => if h : e.1 = eu then ⟨y, hy_ne_u, hy_ne_v⟩
              else ⟨G.dst e.1, (hnot_u e.1 e.2.1 e.2.2.1 h).2, (hnot_v e.1 e.2.1 e.2.2.1 e.2.2.2).2⟩⟩
  have hcardV' : Fintype.card V' < Fintype.card V :=
    card_subtype_lt_of_not (fun w : V => w ≠ u ∧ w ≠ v) u (by simp)
  have hcardE' : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_le _
  have he12_not : ∀ w : V', G.src e₁ ≠ w.1 ∧ G.dst e₁ ≠ w.1 ∧ G.src e₂ ≠ w.1 ∧ G.dst e₂ ≠ w.1 := by
    intro w
    refine ⟨fun h => w.2.1 (he₁u.symm.trans h).symm, fun h => w.2.2 (he₁v.symm.trans h).symm, ?_, ?_⟩
    · rcases he₂_ends with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact fun h => w.2.1 (h1.symm.trans h).symm
      · exact fun h => w.2.2 (h1.symm.trans h).symm
    · rcases he₂_ends with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact fun h => w.2.2 (h2.symm.trans h).symm
      · exact fun h => w.2.1 (h2.symm.trans h).symm
  have hdegG' : ∀ w : V', G'.deg w = G.deg w.1 := by
    rintro ⟨w, hwu, hwv⟩
    have h1 := sum_fintype_split (fun e : E' => e.1 ≠ eu) (fun e => G'.incDeg e ⟨w, hwu, hwv⟩)
    have hf1 : univ.filter (fun e : E' => ¬ e.1 ≠ eu) = {⟨eu, heu_in⟩} := by
      ext e; simp [E', Subtype.ext_iff]
    rw [hf1, sum_singleton] at h1
    have h2 := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev)
      (fun e => G.incDeg e w)
    rw [filter_not_ne4 e₁ e₂ eu ev, sum_insert (by simp [he₁₂, heu_ne1.symm, hev_ne1.symm]),
        sum_insert (by simp [heu_ne2.symm, hev_ne2.symm]), sum_pair htriple] at h2
    have hcomm : (∑ e : {e : E' // e.1 ≠ eu}, G'.incDeg e.1 ⟨w, hwu, hwv⟩) =
        (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev}, G.incDeg e.1 w) := by
      apply Fintype.sum_equiv
        { toFun := fun e => ⟨e.1.1, e.1.2.1, e.1.2.2.1, e.2, e.1.2.2.2⟩
          invFun := fun e => ⟨⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩, e.2.2.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      intro e
      simp [V', MGraph.incDeg, G', e.2]
    have hz1 := incDeg_eq_zero_of_ne G e₁ w (he12_not ⟨w, hwu, hwv⟩).1 (he12_not ⟨w, hwu, hwv⟩).2.1
    have hz2 := incDeg_eq_zero_of_ne G e₂ w (he12_not ⟨w, hwu, hwv⟩).2.2.1 (he12_not ⟨w, hwu, hwv⟩).2.2.2
    have hrem : G'.incDeg ⟨eu, heu_in⟩ ⟨w, hwu, hwv⟩ = G.incDeg eu w + G.incDeg ev w := by
      rw [incDeg_other_eq G hl eu u w heu_inc hwu,
          incDeg_other_eq G hl ev v w hev_inc hwv]
      simp [V', MGraph.incDeg, G', x, y]
    unfold MGraph.deg
    rw [← h1, ← h2, hcomm, hz1, hz2, zero_add, zero_add, hrem]
  have hsub' : ∀ w : V', G'.deg w ≤ 3 := fun w => by rw [hdegG' w, hreg w.1]
  have hdeg3' : (univ.filter (fun w : V' => G'.deg w = 3)).card ≤ 8 := by
    calc (univ.filter (fun w : V' => G'.deg w = 3)).card
        ≤ Fintype.card V' := card_le_univ _
      _ ≤ 8 := by omega
  have hbr' : G'.IsBridgeless := by
    intro A'
    set A : Finset V := A'.image Subtype.val
    have huA : u ∉ A := by simp only [A, mem_image, not_exists, not_and]; intro z _ hz; exact z.2.1 hz
    have hvA : v ∉ A := by simp only [A, mem_image, not_exists, not_and]; intro z _ hz; exact z.2.2 hz
    set B : Finset V := if x ∈ A ∧ y ∈ A then insert u (insert v A) else A
    have hcut : G'.cutCard A' = G.cutCard B := by
      have h1 := sum_fintype_split (fun e : E' => e.1 ≠ eu)
        (fun e => if G'.crosses A' e then 1 else 0)
      have hf1 : univ.filter (fun e : E' => ¬ e.1 ≠ eu) = {⟨eu, heu_in⟩} := by
        ext e; simp [E', Subtype.ext_iff]
      rw [hf1, sum_singleton] at h1
      have h2 := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev)
        (fun e => if G.crosses B e then 1 else 0)
      rw [filter_not_ne4 e₁ e₂ eu ev, sum_insert (by simp [he₁₂, heu_ne1.symm, hev_ne1.symm]),
          sum_insert (by simp [heu_ne2.symm, hev_ne2.symm]), sum_pair htriple] at h2
      have hcomm : (∑ e : {e : E' // e.1 ≠ eu}, if G'.crosses A' e.1 then 1 else 0) =
          (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev}, if G.crosses B e.1 then 1 else 0) := by
        apply Fintype.sum_equiv
          { toFun := fun e => ⟨e.1.1, e.1.2.1, e.1.2.2.1, e.2, e.1.2.2.2⟩
            invFun := fun e => ⟨⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩, e.2.2.2.1⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        intro e
        have hsu := (hnot_u e.1.1 e.1.2.1 e.1.2.2.1 e.2).1
        have hdu := (hnot_u e.1.1 e.1.2.1 e.1.2.2.1 e.2).2
        have hsv := (hnot_v e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).1
        have hdv := (hnot_v e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2).2
        have hBs : G.src e.1.1 ∈ B ↔ G.src e.1.1 ∈ A := by
          simp only [B]; split_ifs <;> simp [hsu, hsv]
        have hBd : G.dst e.1.1 ∈ B ↔ G.dst e.1.1 ∈ A := by
          simp only [B]; split_ifs <;> simp [hdu, hdv]
        have hm1 : (⟨G.src e.1.1, hsu, hsv⟩ : V') ∈ A' ↔ G.src e.1.1 ∈ A :=
          (mem_image_val_iff A' ⟨G.src e.1.1, hsu, hsv⟩).symm
        have hm2 : (⟨G.dst e.1.1, hdu, hdv⟩ : V') ∈ A' ↔ G.dst e.1.1 ∈ A :=
          (mem_image_val_iff A' ⟨G.dst e.1.1, hdu, hdv⟩).symm
        simp [MGraph.crosses, G', e.2, hm1, hm2, hBs, hBd]
      have hnc1 : ¬ G.crosses B e₁ := by
        simp only [MGraph.crosses, B, he₁u, he₁v]; split_ifs <;> simp [huA, hvA]
      have hnc2 : ¬ G.crosses B e₂ := by
        simp only [MGraph.crosses, B]
        rcases he₂_ends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> simp [h1, h2, huA, hvA]
      have hrem : (if G'.crosses A' ⟨eu, heu_in⟩ then 1 else 0) =
          (if G.crosses B eu then 1 else 0) + (if G.crosses B ev then 1 else 0) := by
        have hmx : (⟨x, hx_ne_u, hx_ne_v⟩ : V') ∈ A' ↔ x ∈ A :=
          (mem_image_val_iff A' ⟨x, hx_ne_u, hx_ne_v⟩).symm
        have hmy : (⟨y, hy_ne_u, hy_ne_v⟩ : V') ∈ A' ↔ y ∈ A :=
          (mem_image_val_iff A' ⟨y, hy_ne_u, hy_ne_v⟩).symm
        have hc' : G'.crosses A' ⟨eu, heu_in⟩ ↔ ((x ∈ A) ≠ (y ∈ A)) := by
          simp [MGraph.crosses, G', hmx, hmy]
        have hcu : G.crosses B eu ↔ ((u ∈ B) ≠ (x ∈ B)) := crosses_other_iff G eu u B heu_inc
        have hcv : G.crosses B ev ↔ ((v ∈ B) ≠ (y ∈ B)) := crosses_other_iff G ev v B hev_inc
        simp only [hcu, hcv, hc', B]
        by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> simp [hxA, hyA, huA, hvA]
      unfold MGraph.cutCard
      rw [← h1, ← h2, hcomm]
      simp [hnc1, hnc2, hrem]
    rw [hcut]; exact hbr B
  obtain ⟨f', hf'nz, hf'flow⟩ := ih V' E' G' (by omega) hbr' hsub' hdeg3'
  set α : V4 := f' ⟨eu, heu_in⟩
  obtain ⟨β, γ, hβ, hγ, hαβγ⟩ := v4_exists_triple α (hf'nz ⟨eu, heu_in⟩)
  let f : E → V4 := fun e =>
    if h1 : e = e₁ then β
    else if h2 : e = e₂ then γ
    else if h3 : e = ev then α
    else f' ⟨e, h1, h2, h3⟩
  have he₂u : G.src e₂ = u ∨ G.dst e₂ = u := by rcases he₂_ends with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [h]
  have he₂v : G.src e₂ = v ∨ G.dst e₂ = v := by rcases he₂_ends with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h]
  refine ⟨f, ?_, ?_⟩
  · intro e; simp only [f]; split_ifs with h1 h2 h3
    · exact hβ
    · exact hγ
    · exact hf'nz ⟨eu, heu_in⟩
    · exact hf'nz ⟨e, h1, h2, h3⟩
  · intro w
    have h2 := sum_fintype_split (fun e : E => e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev)
      (fun e => G.incFlow f e w)
    rw [filter_not_ne4 e₁ e₂ eu ev, sum_insert (by simp [he₁₂, heu_ne1.symm, hev_ne1.symm]),
        sum_insert (by simp [heu_ne2.symm, hev_ne2.symm]), sum_pair htriple] at h2
    unfold MGraph.netFlow
    rw [← h2]
    by_cases hwu : w = u
    · subst hwu
      have hz : (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev}, G.incFlow f e.1 w) = 0 := by
        apply sum_eq_zero; intro e _
        exact incFlow_eq_zero_of_ne G f e.1 w
          (hnot_u e.1 e.2.1 e.2.2.1 e.2.2.2.1).1 (hnot_u e.1 e.2.1 e.2.2.1 e.2.2.2.1).2
      have hzev : G.incFlow f ev w = 0 :=
        incFlow_eq_zero_of_ne G f ev w
          (hnot_u ev hev_ne1 hev_ne2 htriple.symm).1 (hnot_u ev hev_ne1 hev_ne2 htriple.symm).2
      rw [hz, zero_add, hzev, add_zero,
        incFlow_of_incDeg_eq_one G hl f e₁ w ((incDeg_eq_one_iff_of_loopless G hl e₁ w).mpr (Or.inl he₁u)),
        incFlow_of_incDeg_eq_one G hl f e₂ w ((incDeg_eq_one_iff_of_loopless G hl e₂ w).mpr he₂u),
        incFlow_of_incDeg_eq_one G hl f eu w ((incDeg_eq_one_iff_of_loopless G hl eu w).mpr heu_inc)]
      have hfe1 : f e₁ = β := by simp [f]
      have hfe2 : f e₂ = γ := by simp [f, he₁₂.symm]
      have hfeu : f eu = α := by simp [f, heu_ne1, heu_ne2, htriple, α]
      rw [hfe1, hfe2, hfeu, ← hαβγ]; abel
    · by_cases hwv : w = v
      · subst hwv
        have hz : (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev}, G.incFlow f e.1 w) = 0 := by
          apply sum_eq_zero; intro e _
          exact incFlow_eq_zero_of_ne G f e.1 w
            (hnot_v e.1 e.2.1 e.2.2.1 e.2.2.2.2).1 (hnot_v e.1 e.2.1 e.2.2.1 e.2.2.2.2).2
        have hzeu : G.incFlow f eu w = 0 :=
          incFlow_eq_zero_of_ne G f eu w
            (hnot_v eu heu_ne1 heu_ne2 htriple).1 (hnot_v eu heu_ne1 heu_ne2 htriple).2
        rw [hz, zero_add, hzeu, zero_add,
          incFlow_of_incDeg_eq_one G hl f e₁ w ((incDeg_eq_one_iff_of_loopless G hl e₁ w).mpr (Or.inr he₁v)),
          incFlow_of_incDeg_eq_one G hl f e₂ w ((incDeg_eq_one_iff_of_loopless G hl e₂ w).mpr he₂v),
          incFlow_of_incDeg_eq_one G hl f ev w ((incDeg_eq_one_iff_of_loopless G hl ev w).mpr hev_inc)]
        have hfe1 : f e₁ = β := by simp [f]
        have hfe2 : f e₂ = γ := by simp [f, he₁₂.symm]
        have hfev : f ev = α := by simp [f, hev_ne1, hev_ne2]
        rw [hfe1, hfe2, hfev, ← hαβγ]; abel
      · have h1 := sum_fintype_split (fun e : E' => e.1 ≠ eu) (fun e => G'.incFlow f' e ⟨w, hwu, hwv⟩)
        have hf1 : univ.filter (fun e : E' => ¬ e.1 ≠ eu) = {⟨eu, heu_in⟩} := by
          ext e; simp [E', Subtype.ext_iff]
        rw [hf1, sum_singleton] at h1
        have hcomm : (∑ e : {e : E' // e.1 ≠ eu}, G'.incFlow f' e.1 ⟨w, hwu, hwv⟩) =
            (∑ e : {e : E // e ≠ e₁ ∧ e ≠ e₂ ∧ e ≠ eu ∧ e ≠ ev}, G.incFlow f e.1 w) := by
          apply Fintype.sum_equiv
            { toFun := fun e => ⟨e.1.1, e.1.2.1, e.1.2.2.1, e.2, e.1.2.2.2⟩
              invFun := fun e => ⟨⟨e.1, e.2.1, e.2.2.1, e.2.2.2.2⟩, e.2.2.2.1⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          intro e
          simp [V', MGraph.incFlow, G', f, e.2, e.1.2.1, e.1.2.2.1, e.1.2.2.2]
        have hz1 := incFlow_eq_zero_of_ne G f e₁ w (he12_not ⟨w, hwu, hwv⟩).1 (he12_not ⟨w, hwu, hwv⟩).2.1
        have hz2 := incFlow_eq_zero_of_ne G f e₂ w (he12_not ⟨w, hwu, hwv⟩).2.2.1 (he12_not ⟨w, hwu, hwv⟩).2.2.2
        have hrem : G'.incFlow f' ⟨eu, heu_in⟩ ⟨w, hwu, hwv⟩ = G.incFlow f eu w + G.incFlow f ev w := by
          rw [incFlow_other_eq G hl f eu u w heu_inc hwu,
              incFlow_other_eq G hl f ev v w hev_inc hwv]
          have hfeu : f eu = α := by simp [f, heu_ne1, heu_ne2, htriple, α]
          have hfev : f ev = α := by simp [f, hev_ne1, hev_ne2]
          simp [V', MGraph.incFlow, G', x, y, hfeu, hfev, α]
        rw [hz1, hz2, zero_add, zero_add, ← hcomm, ← hrem, h1]
        exact hf'flow ⟨w, hwu, hwv⟩

/-- Step 4: Dispatch parallel edges to triple or double edge reduction. -/
private lemma reduce_parallel {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hbr : G.IsBridgeless) (hreg : ∀ v, G.deg v = 3) (hcardV8 : Fintype.card V ≤ 8)
    (e₁ e₂ : E) (he₁₂ : e₁ ≠ e₂) (hpar_eq : s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂))
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : MGraph V' E'), Fintype.card E' + Fintype.card V' < Fintype.card E + Fintype.card V →
      G'.IsBridgeless → (∀ v, G'.deg v ≤ 3) → (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 →
      G'.HasNZ4Flow) :
    G.HasNZ4Flow := by
  classical
  set u := G.src e₁
  set v := G.dst e₁
  have huv : u ≠ v := hl e₁
  have he₂_ends : (G.src e₂ = u ∧ G.dst e₂ = v) ∨ (G.src e₂ = v ∧ G.dst e₂ = u) :=
    Sym2.eq_iff.mp hpar_eq.symm
  have he₂u : G.src e₂ = u ∨ G.dst e₂ = u := by rcases he₂_ends with ⟨h, _⟩ | ⟨_, h⟩ <;> simp [h]
  have he₂v : G.src e₂ = v ∨ G.dst e₂ = v := by rcases he₂_ends with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h]
  have hu_card : ((univ.filter (fun e : E => G.src e = u ∨ G.dst e = u)) \ {e₁, e₂}).card = 1 := by
    have hsub2 : ({e₁, e₂} : Finset E) ⊆ univ.filter (fun e : E => G.src e = u ∨ G.dst e = u) := by
      intro e he; rcases (by simpa using he : e = e₁ ∨ e = e₂) with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, he₂u⟩
    rw [card_sdiff_of_subset hsub2, card_filter_inc_eq_deg G hl u, hreg u, card_pair he₁₂]
  have hv_card : ((univ.filter (fun e : E => G.src e = v ∨ G.dst e = v)) \ {e₁, e₂}).card = 1 := by
    have hsub2 : ({e₁, e₂} : Finset E) ⊆ univ.filter (fun e : E => G.src e = v ∨ G.dst e = v) := by
      intro e he; rcases (by simpa using he : e = e₁ ∨ e = e₂) with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, Or.inr rfl⟩
      · exact mem_filter.mpr ⟨mem_univ _, he₂v⟩
    rw [card_sdiff_of_subset hsub2, card_filter_inc_eq_deg G hl v, hreg v, card_pair he₁₂]
  obtain ⟨eu, heu_eq⟩ := card_eq_one.mp hu_card
  obtain ⟨ev, hev_eq⟩ := card_eq_one.mp hv_card
  have heu_mem : eu ∈ (univ.filter (fun e : E => G.src e = u ∨ G.dst e = u)) \ {e₁, e₂} := by rw [heu_eq]; simp
  have hev_mem : ev ∈ (univ.filter (fun e : E => G.src e = v ∨ G.dst e = v)) \ {e₁, e₂} := by rw [hev_eq]; simp
  have heu_inc : G.src eu = u ∨ G.dst eu = u := (mem_filter.mp (mem_sdiff.mp heu_mem).1).2
  have hev_inc : G.src ev = v ∨ G.dst ev = v := (mem_filter.mp (mem_sdiff.mp hev_mem).1).2
  have heu_ne1 : eu ≠ e₁ := fun h => (mem_sdiff.mp heu_mem).2 (by simp [h])
  have heu_ne2 : eu ≠ e₂ := fun h => (mem_sdiff.mp heu_mem).2 (by simp [h])
  have hev_ne1 : ev ≠ e₁ := fun h => (mem_sdiff.mp hev_mem).2 (by simp [h])
  have hev_ne2 : ev ≠ e₂ := fun h => (mem_sdiff.mp hev_mem).2 (by simp [h])
  have hnot_u : ∀ e : E, e ≠ e₁ → e ≠ e₂ → e ≠ eu → G.src e ≠ u ∧ G.dst e ≠ u := by
    intro e h1 h2 h3
    by_contra h; rw [not_and_or, not_not, not_not] at h
    have : e ∈ (univ.filter (fun e : E => G.src e = u ∨ G.dst e = u)) \ {e₁, e₂} :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, by simp [h1, h2]⟩
    rw [heu_eq, mem_singleton] at this; exact h3 this
  have hnot_v : ∀ e : E, e ≠ e₁ → e ≠ e₂ → e ≠ ev → G.src e ≠ v ∧ G.dst e ≠ v := by
    intro e h1 h2 h3
    by_contra h; rw [not_and_or, not_not, not_not] at h
    have : e ∈ (univ.filter (fun e : E => G.src e = v ∨ G.dst e = v)) \ {e₁, e₂} :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h⟩, by simp [h1, h2]⟩
    rw [hev_eq, mem_singleton] at this; exact h3 this
  by_cases htriple : eu = ev
  · subst htriple
    exact reduce_triple G hl hbr hreg hcardV8 u v huv e₁ e₂ eu he₁₂ heu_ne1 heu_ne2
      rfl rfl he₂_ends heu_inc hev_inc hnot_u hnot_v ih
  · exact reduce_double G hl hbr hreg hcardV8 u v e₁ e₂ eu ev he₁₂ htriple
      heu_ne1 heu_ne2 hev_ne1 hev_ne2 rfl rfl he₂_ends heu_inc hev_inc hnot_u hnot_v ih

/-- Step 5: Contract a triangle `{u, v, w}` in a simple 3-regular multigraph. -/
private lemma reduce_triangle {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : MGraph V E) (hl : ∀ e, G.src e ≠ G.dst e)
    (hbr : G.IsBridgeless) (hreg : ∀ v, G.deg v = 3) (hcardV8 : Fintype.card V ≤ 8)
    (u v w : V) (euv evw ewu : E)
    (heuv : s(G.src euv, G.dst euv) = s(u, v))
    (hevw : s(G.src evw, G.dst evw) = s(v, w))
    (hewu : s(G.src ewu, G.dst ewu) = s(u, w))
    (ih : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : MGraph V' E'), Fintype.card E' + Fintype.card V' < Fintype.card E + Fintype.card V →
      G'.IsBridgeless → (∀ v, G'.deg v ≤ 3) → (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 →
      G'.HasNZ4Flow) :
    G.HasNZ4Flow := by
  classical
  have huv : u ≠ v := fun h => hl euv (Sym2.mk_isDiag_iff.mp (by rw [heuv, h]; simp))
  have hvw : v ≠ w := fun h => hl evw (Sym2.mk_isDiag_iff.mp (by rw [hevw, h]; simp))
  have huw : u ≠ w := fun h => hl ewu (Sym2.mk_isDiag_iff.mp (by rw [hewu, h]; simp))
  have he12 : euv ≠ evw := fun h => by
    have : s(u, v) = s(v, w) := heuv.symm.trans (h ▸ hevw)
    rw [Sym2.eq_iff] at this; rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1
    · exact huw h1
  have he13 : euv ≠ ewu := fun h => by
    have : s(u, v) = s(u, w) := heuv.symm.trans (h ▸ hewu)
    rw [Sym2.eq_iff] at this; rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact hvw h2
    · exact huw h1
  have he23 : evw ≠ ewu := fun h => by
    have : s(v, w) = s(u, w) := hevw.symm.trans (h ▸ hewu)
    rw [Sym2.eq_iff] at this; rcases this with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huv h1.symm
    · exact hvw h1
  let V' := {z : V // z ≠ v ∧ z ≠ w}
  let E' := {e : E // e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu}
  let u' : V' := ⟨u, huv, huw⟩
  let π : V → V' := fun z =>
    if h : z = v ∨ z = w then u' else ⟨z, fun hv => h (Or.inl hv), fun hw => h (Or.inr hw)⟩
  let G' : MGraph V' E' := ⟨fun e => π (G.src e.1), fun e => π (G.dst e.1)⟩
  have hcardV' : Fintype.card V' < Fintype.card V :=
    card_subtype_lt_of_not (fun z : V => z ≠ v ∧ z ≠ w) v (by simp)
  have hcardE' : Fintype.card E' ≤ Fintype.card E := Fintype.card_subtype_le _
  have hπ_u' : ∀ z : V, π z = u' ↔ z = u ∨ z = v ∨ z = w := by
    intro z; simp only [π, u']
    split_ifs with h
    · rcases h with rfl | rfl <;> simp
    · simp only [V', Subtype.mk.injEq]; tauto
  have hπ_ne : ∀ (z : V) (y : V'), y ≠ u' → (π z = y ↔ z = y.1) := by
    intro z y hy
    rcases y with ⟨y, hyv, hyw⟩
    simp only [π]
    split_ifs with h
    · constructor
      · intro heq; exact absurd heq.symm hy
      · intro hzy; subst hzy; rcases h with h | h
        · exact absurd h hyv
        · exact absurd h hyw
    · simp only [V', Subtype.mk.injEq]
  have htri_inc : ∀ e : E, ∀ a b : V, s(G.src e, G.dst e) = s(a, b) → a ≠ b →
      (G.incDeg e a = 1 ∧ G.incDeg e b = 1 ∧ ∀ z, z ≠ a → z ≠ b → G.incDeg e z = 0) := by
    intro e a b hab hne
    rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨by simp [MGraph.incDeg, h1, h2, hne.symm], by simp [MGraph.incDeg, h1, h2, hne],
        fun z za zb => by simp [MGraph.incDeg, h1, h2, za.symm, zb.symm]⟩
    · refine ⟨by simp [MGraph.incDeg, h1, h2, hne.symm], by simp [MGraph.incDeg, h1, h2, hne],
        fun z za zb => by simp [MGraph.incDeg, h1, h2, za.symm, zb.symm]⟩
  have huv_i := htri_inc euv u v heuv huv
  have hvw_i := htri_inc evw v w hevw hvw
  have hwu_i := htri_inc ewu u w hewu huw
  have hite_nat : ∀ a : V, (if a = u ∨ a = v ∨ a = w then (1 : ℕ) else 0) =
      (if a = u then 1 else 0) + (if a = v then 1 else 0) + (if a = w then 1 else 0) := by
    intro a
    by_cases hu : a = u
    · subst hu; simp [huv, huw]
    · by_cases hv : a = v
      · subst hv; simp [hu, hvw]
      · by_cases hw : a = w
        · subst hw; simp [hu, hv]
        · simp [hu, hv, hw]
  have hite_v4 : ∀ (a : V) (val : V4), (if a = u ∨ a = v ∨ a = w then val else 0) =
      (if a = u then val else 0) + (if a = v then val else 0) + (if a = w then val else 0) := by
    intro a val
    by_cases hu : a = u
    · subst hu; simp [huv, huw]
    · by_cases hv : a = v
      · subst hv; simp [hu, hvw]
      · by_cases hw : a = w
        · subst hw; simp [hu, hv]
        · simp [hu, hv, hw]
  have hdeg_split_u' : ∀ e : E',
      G'.incDeg e u' = G.incDeg e.1 u + G.incDeg e.1 v + G.incDeg e.1 w := by
    intro e
    unfold MGraph.incDeg
    simp only [G', hπ_u', hite_nat]
    omega
  have hdegE'_u : (∑ e : E', G.incDeg e.1 u) = 1 := by
    have hs := sum_fintype_split (fun e : E => e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu) (fun e => G.incDeg e u)
    rw [filter_not_ne3 euv evw ewu, sum_insert (by simp [he12, he13]), sum_pair he23] at hs
    change (∑ e : E', G.incDeg e.1 u) + (G.incDeg euv u + (G.incDeg evw u + G.incDeg ewu u)) = G.deg u at hs
    have h1 := huv_i.1
    have h2 := hvw_i.2.2 u huv huw
    have h3 := hwu_i.1
    have hru := hreg u; omega
  have hdegE'_v : (∑ e : E', G.incDeg e.1 v) = 1 := by
    have hs := sum_fintype_split (fun e : E => e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu) (fun e => G.incDeg e v)
    rw [filter_not_ne3 euv evw ewu, sum_insert (by simp [he12, he13]), sum_pair he23] at hs
    change (∑ e : E', G.incDeg e.1 v) + (G.incDeg euv v + (G.incDeg evw v + G.incDeg ewu v)) = G.deg v at hs
    have h1 := huv_i.2.1
    have h2 := hvw_i.1
    have h3 := hwu_i.2.2 v huv.symm hvw
    have hrv := hreg v; omega
  have hdegE'_w : (∑ e : E', G.incDeg e.1 w) = 1 := by
    have hs := sum_fintype_split (fun e : E => e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu) (fun e => G.incDeg e w)
    rw [filter_not_ne3 euv evw ewu, sum_insert (by simp [he12, he13]), sum_pair he23] at hs
    change (∑ e : E', G.incDeg e.1 w) + (G.incDeg euv w + (G.incDeg evw w + G.incDeg ewu w)) = G.deg w at hs
    have h1 := huv_i.2.2 w huw.symm hvw.symm
    have h2 := hvw_i.2.1
    have h3 := hwu_i.2.1
    have hrw := hreg w; omega
  have hdegG' : ∀ y : V', G'.deg y = 3 := by
    intro y
    by_cases hy : y = u'
    · subst hy
      unfold MGraph.deg
      simp_rw [hdeg_split_u', sum_add_distrib]
      omega
    · have hs := sum_fintype_split (fun e : E => e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu) (fun e => G.incDeg e y.1)
      rw [filter_not_ne3 euv evw ewu, sum_insert (by simp [he12, he13]), sum_pair he23] at hs
      change (∑ e : E', G.incDeg e.1 y.1) +
        (G.incDeg euv y.1 + (G.incDeg evw y.1 + G.incDeg ewu y.1)) = G.deg y.1 at hs
      have hyu : y.1 ≠ u := fun h => hy (Subtype.ext h)
      have h1 := huv_i.2.2 y.1 hyu y.2.1
      have h2 := hvw_i.2.2 y.1 y.2.1 y.2.2
      have h3 := hwu_i.2.2 y.1 hyu y.2.2
      have heq : G'.deg y = ∑ e : E', G.incDeg e.1 y.1 := by
        apply sum_congr rfl; intro e _
        simp [MGraph.incDeg, G', hπ_ne _ y hy]
      have hry := hreg y.1; omega
  have hsub' : ∀ y : V', G'.deg y ≤ 3 := fun y => by rw [hdegG' y]
  have hdeg3' : (univ.filter (fun y : V' => G'.deg y = 3)).card ≤ 8 := by
    calc (univ.filter (fun y : V' => G'.deg y = 3)).card
        ≤ Fintype.card V' := card_le_univ _
      _ ≤ 8 := by omega
  have hbr' : G'.IsBridgeless := by
    intro A'
    set A : Finset V := univ.filter (fun z => π z ∈ A')
    have hcut : G'.cutCard A' = G.cutCard A := by
      have hs := sum_fintype_split (fun e : E => e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu)
        (fun e => if G.crosses A e then 1 else 0)
      rw [filter_not_ne3 euv evw ewu, sum_insert (by simp [he12, he13]), sum_pair he23] at hs
      have hπu : π u = u' := (hπ_u' u).mpr (Or.inl rfl)
      have hπv : π v = u' := (hπ_u' v).mpr (Or.inr (Or.inl rfl))
      have hπw : π w = u' := (hπ_u' w).mpr (Or.inr (Or.inr rfl))
      have hnc : ∀ e a b, s(G.src e, G.dst e) = s(a, b) → π a = u' → π b = u' → ¬ G.crosses A e := by
        intro e a b hab ha hb
        unfold MGraph.crosses
        rcases Sym2.eq_iff.mp hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [A, h1, h2, ha, hb]
      have h1 := hnc euv u v heuv hπu hπv
      have h2 := hnc evw v w hevw hπv hπw
      have h3 := hnc ewu u w hewu hπu hπw
      simp only [h1, h2, h3, ↓reduceIte, add_zero] at hs
      unfold MGraph.cutCard
      rw [← hs]
      apply sum_congr rfl; intro e _
      simp [MGraph.crosses, G', A]
    rw [hcut]; exact hbr A
  obtain ⟨f', hf'nz, hf'flow⟩ := ih V' E' G' (by omega) hbr' hsub' hdeg3'
  let f0 : E → V4 := fun e => if h : e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu then f' ⟨e, h⟩ else 0
  set au : V4 := ∑ e : E', G.incFlow f0 e.1 u
  set av : V4 := ∑ e : E', G.incFlow f0 e.1 v
  set aw : V4 := ∑ e : E', G.incFlow f0 e.1 w
  have hsum_nz : ∀ z : V, (∑ e : E', G.incDeg e.1 z) = 1 → (∑ e : E', G.incFlow f0 e.1 z) ≠ 0 := by
    intro z h1
    have hpos : ∃ e₀ : E', G.incDeg e₀.1 z = 1 := by
      by_contra hall; push Not at hall
      have hz0 : ∀ e : E', G.incDeg e.1 z = 0 := by
        intro e; have hle := incDeg_le_one_of_loopless G hl e.1 z; have hne := hall e; omega
      rw [sum_eq_zero (fun e _ => hz0 e)] at h1; omega
    obtain ⟨e₀, he₀⟩ := hpos
    have hother0 : ∀ e : E', e ≠ e₀ → G.incDeg e.1 z = 0 := by
      intro e hne
      have hle : G.incDeg e₀.1 z + G.incDeg e.1 z ≤ ∑ x : E', G.incDeg x.1 z := by
        calc G.incDeg e₀.1 z + G.incDeg e.1 z
            = ∑ x ∈ ({e₀, e} : Finset E'), G.incDeg x.1 z :=
                (Finset.sum_pair (f := fun x : E' => G.incDeg x.1 z) hne.symm).symm
          _ ≤ ∑ x : E', G.incDeg x.1 z := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      omega
    have heq : (∑ e : E', G.incFlow f0 e.1 z) = f' e₀ := by
      rw [Finset.sum_eq_single e₀]
      · rw [incFlow_of_incDeg_eq_one G hl f0 e₀.1 z he₀]
        simp [f0, e₀.2]
      · intro e _ hne
        exact incFlow_of_incDeg_eq_zero G f0 e.1 z (hother0 e hne)
      · intro h; exact absurd (mem_univ e₀) h
    rw [heq]; exact hf'nz e₀
  have hau_nz : au ≠ 0 := hsum_nz u hdegE'_u
  have hav_nz : av ≠ 0 := hsum_nz v hdegE'_v
  have haw_nz : aw ≠ 0 := hsum_nz w hdegE'_w
  have hsum_uvw : au + av + aw = 0 := by
    have hflow_split : ∀ e : E',
        G'.incFlow f' e u' = G.incFlow f0 e.1 u + G.incFlow f0 e.1 v + G.incFlow f0 e.1 w := by
      intro e
      have hf0e : f0 e.1 = f' e := by simp [f0, e.2]
      unfold MGraph.incFlow
      simp only [G', hπ_u', hf0e, hite_v4]
      abel
    have := hf'flow u'
    unfold MGraph.netFlow at this
    simp_rw [hflow_split, sum_add_distrib] at this
    exact this
  let f : E → V4 := fun e =>
    if h1 : e = euv then aw
    else if h2 : e = evw then au
    else if h3 : e = ewu then av
    else f' ⟨e, h1, h2, h3⟩
  have hf_eq_f0 : ∀ e : E', f e.1 = f0 e.1 := by
    intro e; simp [f, f0, e.2.1, e.2.2.1, e.2.2.2]
  refine ⟨f, ?_, ?_⟩
  · intro e; simp only [f]; split_ifs with h1 h2 h3
    · exact haw_nz
    · exact hau_nz
    · exact hav_nz
    · exact hf'nz ⟨e, h1, h2, h3⟩
  · intro z
    have hs := sum_fintype_split (fun e : E => e ≠ euv ∧ e ≠ evw ∧ e ≠ ewu) (fun e => G.incFlow f e z)
    rw [filter_not_ne3 euv evw ewu, sum_insert (by simp [he12, he13]), sum_pair he23] at hs
    have hcomm0 : (∑ e : E', G.incFlow f e.1 z) = ∑ e : E', G.incFlow f0 e.1 z := by
      apply sum_congr rfl; intro e _; simp [MGraph.incFlow, hf_eq_f0 e]
    unfold MGraph.netFlow
    rw [← hs]
    by_cases hzu : z = u
    · subst hzu
      rw [hcomm0,
        incFlow_of_incDeg_eq_one G hl f euv z huv_i.1,
        incFlow_of_incDeg_eq_zero G f evw z (hvw_i.2.2 z huv huw),
        incFlow_of_incDeg_eq_one G hl f ewu z hwu_i.1]
      have hf1 : f euv = aw := by simp [f]
      have hf3 : f ewu = av := by simp [f, he13.symm, he23.symm]
      rw [hf1, hf3, zero_add]
      change au + (aw + av) = 0
      rw [← hsum_uvw]; abel
    · by_cases hzv : z = v
      · subst hzv
        rw [hcomm0,
          incFlow_of_incDeg_eq_one G hl f euv z huv_i.2.1,
          incFlow_of_incDeg_eq_one G hl f evw z hvw_i.1,
          incFlow_of_incDeg_eq_zero G f ewu z (hwu_i.2.2 z huv.symm hvw)]
        have hf1 : f euv = aw := by simp [f]
        have hf2 : f evw = au := by simp [f, he12.symm]
        rw [hf1, hf2, add_zero]
        change av + (aw + au) = 0
        rw [← hsum_uvw]; abel
      · by_cases hzw : z = w
        · subst hzw
          rw [hcomm0,
            incFlow_of_incDeg_eq_zero G f euv z (huv_i.2.2 z huw.symm hvw.symm),
            incFlow_of_incDeg_eq_one G hl f evw z hvw_i.2.1,
            incFlow_of_incDeg_eq_one G hl f ewu z hwu_i.2.1]
          have hf2 : f evw = au := by simp [f, he12.symm]
          have hf3 : f ewu = av := by simp [f, he13.symm, he23.symm]
          rw [hf2, hf3, zero_add]
          change aw + (au + av) = 0
          rw [← hsum_uvw]; abel
        · let hz' : V' := ⟨z, hzv, hzw⟩
          have hzne : hz' ≠ u' := fun h => hzu (congrArg Subtype.val h)
          rw [incFlow_of_incDeg_eq_zero G f euv z (huv_i.2.2 z hzu hzv),
              incFlow_of_incDeg_eq_zero G f evw z (hvw_i.2.2 z hzv hzw),
              incFlow_of_incDeg_eq_zero G f ewu z (hwu_i.2.2 z hzu hzw),
              add_zero, add_zero, add_zero]
          have heq : (∑ e : E', G.incFlow f e.1 z) = G'.netFlow f' hz' := by
            apply sum_congr rfl; intro e _
            simp [MGraph.incFlow, G', f, e.2.1, e.2.2.1, e.2.2.2, hπ_ne _ hz' hzne, hz']
          rw [heq]; exact hf'flow hz'

/- Main strong induction on `|E| + |V|` -/

private lemma mgraph_hasNZ4Flow :
    ∀ (N : ℕ) (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (G : MGraph V E),
      Fintype.card E + Fintype.card V = N →
      G.IsBridgeless → (∀ v, G.deg v ≤ 3) →
      (univ.filter (fun v => G.deg v = 3)).card ≤ 8 →
      G.HasNZ4Flow := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V E _ _ _ _ G hN hbr hsub hdeg3
  have ih' : ∀ (V' E' : Type) [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
      (G' : MGraph V' E'), Fintype.card E' + Fintype.card V' < Fintype.card E + Fintype.card V →
      G'.IsBridgeless → (∀ v, G'.deg v ≤ 3) → (univ.filter (fun v => G'.deg v = 3)).card ≤ 8 →
      G'.HasNZ4Flow :=
    fun V' E' _ _ _ _ G' hlt => ih _ (hN ▸ hlt) V' E' G' rfl
  by_cases hloop : ∃ e₀ : E, G.src e₀ = G.dst e₀
  · obtain ⟨e₀, he₀⟩ := hloop
    exact reduce_loop G hbr hsub hdeg3 e₀ he₀ ih'
  have hl : ∀ e : E, G.src e ≠ G.dst e := fun e h => hloop ⟨e, h⟩
  by_cases hdeg0 : ∃ v₀ : V, G.deg v₀ = 0
  · obtain ⟨v₀, hv₀⟩ := hdeg0
    exact reduce_deg0 G hbr hsub hdeg3 v₀ hv₀ ih'
  have hne1 : ∀ v : V, G.deg v ≠ 1 := deg_ne_one_of_bridgeless G hl hbr
  by_cases hdeg2 : ∃ v₀ : V, G.deg v₀ = 2
  · obtain ⟨v₀, hv₀⟩ := hdeg2
    exact reduce_deg2 G hl hbr hsub hdeg3 v₀ hv₀ ih'
  have hreg : ∀ v : V, G.deg v = 3 := by
    intro v
    have hle := hsub v
    have h0 : G.deg v ≠ 0 := fun h => hdeg0 ⟨v, h⟩
    have h1 := hne1 v
    have h2 : G.deg v ≠ 2 := fun h => hdeg2 ⟨v, h⟩
    omega
  have hcardV8 : Fintype.card V ≤ 8 := by
    have : univ.filter (fun v : V => G.deg v = 3) = univ := by ext v; simp [hreg v]
    rw [this, card_univ] at hdeg3; exact hdeg3
  by_cases hpar : ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧ s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂)
  · obtain ⟨e₁, e₂, he₁₂, hpar_eq⟩ := hpar
    exact reduce_parallel G hl hbr hreg hcardV8 e₁ e₂ he₁₂ hpar_eq ih'
  have hsimp : ∀ e₁ e₂ : E, s(G.src e₁, G.dst e₁) = s(G.src e₂, G.dst e₂) → e₁ = e₂ := by
    intro e₁ e₂ h; by_contra hne; exact hpar ⟨e₁, e₂, hne, h⟩
  by_cases htri : ∃ u v w : V,
      (∃ e, s(G.src e, G.dst e) = s(u, v)) ∧
      (∃ e, s(G.src e, G.dst e) = s(v, w)) ∧
      (∃ e, s(G.src e, G.dst e) = s(u, w))
  · obtain ⟨u, v, w, ⟨euv, heuv⟩, ⟨evw, hevw⟩, ⟨ewu, hewu⟩⟩ := htri
    exact reduce_triangle G hl hbr hreg hcardV8 u v w euv evw ewu heuv hevw hewu ih'
  have htrifree : ∀ u v w : V,
      (∃ e, s(G.src e, G.dst e) = s(u, v)) →
      (∃ e, s(G.src e, G.dst e) = s(v, w)) →
      ¬ ∃ e, s(G.src e, G.dst e) = s(u, w) :=
    fun u v w h1 h2 h3 => htri ⟨u, v, w, h1, h2, h3⟩
  exact simple_tri_free_le_eight G hl hsimp hreg hcardV8 htrifree

/- Bridge from `SimpleGraph` to `MGraph` and back to two even edge sets -/

/-- A walk whose endpoints lie on opposite sides of `A` contains an edge crossing `A`. -/
private lemma walk_exists_crossing {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {x y : V} (p : G.Walk x y) (hxy : (x ∈ A) ≠ (y ∈ A)) :
    ∃ u v : V, G.Adj u v ∧ (u ∈ A) ≠ (v ∈ A) := by
  induction p with
  | nil => exact absurd rfl hxy
  | @cons a b c hab q ih =>
    by_cases h : (a ∈ A) ≠ (b ∈ A)
    · exact ⟨a, b, hab, h⟩
    · push Not at h
      exact ih (by rwa [← h])

end OMA.Proof_AlonTarsi_Subcubic8

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3.H1 := by
  intro V _ _ G _ hbr hsub hdeg3
  classical
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  let M : OMA.Proof_AlonTarsi_Subcubic8.MGraph V E :=
    ⟨fun e => e.1.out.1, fun e => e.1.out.2⟩
  have hMeq : ∀ e : E, s(M.src e, M.dst e) = e.1 := fun e => Quot.out_eq e.1
  have hMne : ∀ e : E, M.src e ≠ M.dst e := by
    intro e h
    have hd : e.1.IsDiag := by rw [← hMeq e, Sym2.mk_isDiag_iff]; exact h
    exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp e.2) hd
  have hMinc : ∀ (e : E) (v : V), M.incDeg e v = if v ∈ e.1 then 1 else 0 := by
    intro e v
    have hne := hMne e
    rw [← hMeq e]
    unfold OMA.Proof_AlonTarsi_Subcubic8.MGraph.incDeg
    simp only [Sym2.mem_iff]
    by_cases h1 : M.src e = v
    · have h2 : M.dst e ≠ v := fun hd => hne (h1.trans hd.symm)
      simp [h1, h2]
    · by_cases h2 : M.dst e = v
      · simp [h1, h2]
      · have h1' : v ≠ M.src e := fun h => h1 h.symm
        have h2' : v ≠ M.dst e := fun h => h2 h.symm
        simp [h1, h2, h1', h2']
  have hMdeg : ∀ v : V, M.deg v = G.degree v := by
    intro v
    rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter]
    unfold OMA.Proof_AlonTarsi_Subcubic8.MGraph.deg
    simp_rw [hMinc]
    rw [Finset.card_filter]
    exact (Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl) (fun e => if v ∈ e then 1 else 0)).symm
  have hMbr : M.IsBridgeless := by
    intro A h1
    unfold OMA.Proof_AlonTarsi_Subcubic8.MGraph.cutCard at h1
    rw [← Finset.card_filter] at h1
    obtain ⟨e₀, he₀eq⟩ := Finset.card_eq_one.mp h1
    have he₀m : e₀ ∈ univ.filter (fun e : E => M.crosses A e) := by rw [he₀eq]; simp
    have hcr₀ : (M.src e₀ ∈ A) ≠ (M.dst e₀ ∈ A) := (mem_filter.mp he₀m).2
    have hadj₀ : G.Adj (M.src e₀) (M.dst e₀) := by
      have : s(M.src e₀, M.dst e₀) ∈ G.edgeFinset := by rw [hMeq e₀]; exact e₀.2
      exact mem_edgeFinset.mp this
    have hnb := hbr s(M.src e₀, M.dst e₀) hadj₀
    rw [SimpleGraph.isBridge_iff, not_not] at hnb
    obtain ⟨p⟩ := hnb
    obtain ⟨u, v, huv, hcr1⟩ := OMA.Proof_AlonTarsi_Subcubic8.walk_exists_crossing p hcr₀
    rw [SimpleGraph.deleteEdges_adj] at huv
    let e₁ : E := ⟨s(u, v), mem_edgeFinset.mpr huv.1⟩
    have hcr₁ : M.crosses A e₁ := by
      unfold OMA.Proof_AlonTarsi_Subcubic8.MGraph.crosses
      have heq := Sym2.eq_iff.mp (hMeq e₁)
      rcases heq with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · simpa [h1', h2'] using hcr1
      · simpa [h1', h2', iff_comm] using hcr1
    have he₁m : e₁ ∈ univ.filter (fun e : E => M.crosses A e) := mem_filter.mpr ⟨mem_univ _, hcr₁⟩
    rw [he₀eq, mem_singleton] at he₁m
    have hse : s(u, v) = s(M.src e₀, M.dst e₀) := by
      calc s(u, v) = e₁.1 := rfl
        _ = e₀.1 := congrArg Subtype.val he₁m
        _ = s(M.src e₀, M.dst e₀) := (hMeq e₀).symm
    exact huv.2 (by simp [hse])
  have hMsub : ∀ v, M.deg v ≤ 3 := fun v => by rw [hMdeg v]; exact hsub v
  have hMdeg3 : (univ.filter (fun v => M.deg v = 3)).card ≤ 8 := by
    have : univ.filter (fun v => M.deg v = 3) = univ.filter (fun v => G.degree v = 3) := by
      ext v; simp [hMdeg v]
    rw [this]; exact hdeg3
  obtain ⟨f, hfnz, hfflow⟩ :=
    OMA.Proof_AlonTarsi_Subcubic8.mgraph_hasNZ4Flow _ V E M rfl hMbr hMsub hMdeg3
  let S : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).1 = 1 else False)
  let T : Finset (Sym2 V) :=
    G.edgeFinset.filter (fun e => if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).2 = 1 else False)
  refine ⟨S, T, filter_subset _ _, filter_subset _ _, ?_, ?_, ?_⟩
  · ext e
    simp only [S, T, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      rcases OMA.Proof_AlonTarsi_Subcubic8.v4_ne_zero_fst_or_snd (f ⟨e, h⟩) (hfnz ⟨e, h⟩) with h1 | h2
      · exact Or.inl ⟨h, by simp [h, h1]⟩
      · exact Or.inr ⟨h, by simp [h, h2]⟩
  · intro v
    have hnet1 : (M.netFlow f v).1 = 0 := congrArg Prod.fst (hfflow v)
    unfold OMA.Proof_AlonTarsi_Subcubic8.MGraph.netFlow at hnet1
    rw [Prod.fst_sum] at hnet1
    have hterm : ∀ e : E, (M.incFlow f e v).1 = if v ∈ e.1 then (f e).1 else 0 := by
      intro e
      have hne := hMne e
      rw [← hMeq e]
      unfold OMA.Proof_AlonTarsi_Subcubic8.MGraph.incFlow
      simp only [Prod.fst_add, Sym2.mem_iff]
      by_cases h1 : M.src e = v
      · have h2 : M.dst e ≠ v := fun hd => hne (h1.trans hd.symm)
        simp [h1, h2]
      · by_cases h2 : M.dst e = v
        · simp [h1, h2]
        · have h1' : v ≠ M.src e := fun h => h1 h.symm
          have h2' : v ≠ M.dst e := fun h => h2 h.symm
          simp [h1, h2, h1', h2']
    simp_rw [hterm] at hnet1
    have hfilt : ∑ e : E, (if v ∈ e.1 then (f e).1 else 0) =
        ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).1 else 0) := by
      have h1 : (∑ e : E, if v ∈ e.1 then (f e).1 else 0) =
          ∑ e ∈ G.edgeFinset, if v ∈ e then (if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).1 else 0) else 0 := by
        rw [Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl)
          (fun e => if v ∈ e then (if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).1 else 0) else 0)]
        apply sum_congr rfl; intro e _
        by_cases hv : v ∈ e.1 <;> simp [hv, e.2]
      rw [h1, Finset.sum_filter]
    rw [hfilt, OMA.Proof_AlonTarsi_Subcubic8.sum_zmod2_eq_zero_iff_even] at hnet1
    convert hnet1 using 2
    ext e
    simp only [S, mem_filter]
    constructor
    · rintro ⟨⟨he, hf1⟩, hv⟩
      refine ⟨⟨he, hv⟩, ?_⟩
      simpa [he] using hf1
    · rintro ⟨⟨he, hv⟩, hf1⟩
      refine ⟨⟨he, ?_⟩, hv⟩
      simpa [he] using hf1
  · intro v
    have hnet2 : (M.netFlow f v).2 = 0 := congrArg Prod.snd (hfflow v)
    unfold OMA.Proof_AlonTarsi_Subcubic8.MGraph.netFlow at hnet2
    rw [Prod.snd_sum] at hnet2
    have hterm : ∀ e : E, (M.incFlow f e v).2 = if v ∈ e.1 then (f e).2 else 0 := by
      intro e
      have hne := hMne e
      rw [← hMeq e]
      unfold OMA.Proof_AlonTarsi_Subcubic8.MGraph.incFlow
      simp only [Prod.snd_add, Sym2.mem_iff]
      by_cases h1 : M.src e = v
      · have h2 : M.dst e ≠ v := fun hd => hne (h1.trans hd.symm)
        simp [h1, h2]
      · by_cases h2 : M.dst e = v
        · simp [h1, h2]
        · have h1' : v ≠ M.src e := fun h => h1 h.symm
          have h2' : v ≠ M.dst e := fun h => h2 h.symm
          simp [h1, h2, h1', h2']
    simp_rw [hterm] at hnet2
    have hfilt : ∑ e : E, (if v ∈ e.1 then (f e).2 else 0) =
        ∑ e ∈ G.edgeFinset.filter (v ∈ ·), (if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).2 else 0) := by
      have h1 : (∑ e : E, if v ∈ e.1 then (f e).2 else 0) =
          ∑ e ∈ G.edgeFinset, if v ∈ e then (if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).2 else 0) else 0 := by
        rw [Finset.sum_subtype G.edgeFinset (fun _ => Iff.rfl)
          (fun e => if v ∈ e then (if h : e ∈ G.edgeFinset then (f ⟨e, h⟩).2 else 0) else 0)]
        apply sum_congr rfl; intro e _
        by_cases hv : v ∈ e.1 <;> simp [hv, e.2]
      rw [h1, Finset.sum_filter]
    rw [hfilt, OMA.Proof_AlonTarsi_Subcubic8.sum_zmod2_eq_zero_iff_even] at hnet2
    convert hnet2 using 2
    ext e
    simp only [T, mem_filter]
    constructor
    · rintro ⟨⟨he, hf2⟩, hv⟩
      refine ⟨⟨he, hv⟩, ?_⟩
      simpa [he] using hf2
    · rintro ⟨⟨he, hv⟩, hf2⟩
      refine ⟨⟨he, ?_⟩, hv⟩
      simpa [he] using hf2
