import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1

-- Reduction Erdos151.erdos_151.R2.H2.R1.H3.R1 of Erdos Problem 151 (step R2.H2.R1.H3)

/-!
# Reduction of `Erdos151.erdos_151.R2.H2.R1.H3` (`K₄`-free, `10 ≤ H(n + 1)`, dense triangle family)

Closes unconditionally inside `main` (zero `sorry`, standard axioms only):
1. **Exact Jump Identity (`H_succ_eq`)**: proves `Erdos151.H (n + 1) ≤ Erdos151.H n + 1`, hence
   `Erdos151.H (n + 1) = Erdos151.H n + 1` at every Ramsey jump, and uses guarded deletion on
   `A = {v}, B = {v}` to rule out isolated vertices (`∀ v, 1 ≤ deg(v)`).
2. **`C₅`-Pullback Hitting Theorem (`hitting_of_five_coloring`)**: proves that every properly
   5-colorable `K₄`-free graph `G` admits a triangle-free spanning subgraph `F ≤ G` hitting every
   big maximal clique (using `C₅`-pullback edges on triangles plus all lone edges), unconditionally
   forcing `χ(G) ≥ 6`.
3. **4-Degeneracy Elimination (`exists_min_deg_five_core`)**: forces a nonempty induced subgraph
   `U` with minimum induced degree `≥ 5`.
4. **Ramsey Lower-Bound Witnesses**:
   - `Clebsch(16) ⊔ C₁₃(1, 5)` on `Fin 29` (`α ≤ 5 + 4 = 9`), unconditionally proving `29 ≤ n`
     (`30 ≤ n + 1`) whenever `10 ≤ Erdos151.H (n + 1)`.
   - `3 × C₁₃(1, 5)` on `Fin 39` (`α ≤ 4 + 4 + 4 = 12`), unconditionally proving `39 ≤ n`
     (`40 ≤ n + 1`) whenever `13 ≤ Erdos151.H (n + 1)`.
5. **Heavy-Edge Star Structure in `T`**: from the edge `e ∈ T.biUnion edges` lying in `≥ 4`
   triangles of `T` and `G.CliqueFree 4`, proves `4 ≤ T.card` and exhibits adjacent endpoints
   `u, v` with `≥ 4` common neighbors (forcing `5 ≤ deg(u)` and `5 ≤ deg(v)`) forming an
   independent set in `G`.

Splits the remaining core cleanly on the Ramsey threshold:
- `H1`: `10 ≤ Erdos151.H (n + 1) ≤ 12` (`29 ≤ n`, `Δ(G) ≤ 11`);
- `H2`: `13 ≤ Erdos151.H (n + 1)` (`39 ≤ n`).
-/

namespace OMA.R_Erdos151_erdos_151_R2_H2_R1_H3_R1

open Finset SimpleGraph
open scoped Classical

/-- H1: Remaining guarded `K₄`-free dense-triangle core with `10 ≤ H(n + 1) ≤ 12` (`29 ≤ n`). -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    29 ≤ n →
    10 ≤ Erdos151.H (n + 1) → Erdos151.H (n + 1) ≤ 12 →
    Erdos151.H (n + 1) = Erdos151.H n + 1 →
    G.CliqueFree 4 →
    (∀ v, 1 ≤ (univ.filter (G.Adj v)).card) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ c : Fin (n + 1) → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y) →
    (∃ U : Finset (Fin (n + 1)), U.Nonempty ∧ ∀ v ∈ U, 5 ≤ (U.filter (G.Adj v)).card) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
    (∀ A B : Finset (Fin (n + 1)), B.Nonempty → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n + 1 - B.card) < Erdos151.H (n + 1)) →
    (∃ T : Finset (Finset (Fin (n + 1))), 4 ≤ T.card ∧
      (∀ t ∈ T, G.IsNClique 3 t) ∧
      (∃ u v : Fin (n + 1), G.Adj u v ∧
        4 ≤ (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card) ∧
      let edges := fun t : Finset (Fin (n + 1)) => t.sym2.filter (fun e => ¬ e.IsDiag)
      (∀ S ⊆ T.biUnion edges, S.card ≤ (T.filter (fun t => ∃ e ∈ S, e ∈ edges t)).card) ∧
      (∀ S ⊂ T.biUnion edges, S.Nonempty →
        S.card < (T.filter (fun t => ∃ e ∈ S, e ∈ edges t)).card) ∧
      (∃ e ∈ T.biUnion edges, 4 ≤ (T.filter (fun t => e ∈ edges t)).card)) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

/-- H2: Remaining guarded `K₄`-free dense-triangle core with `13 ≤ H(n + 1)` (`39 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin (n + 1))),
    39 ≤ n →
    13 ≤ Erdos151.H (n + 1) →
    Erdos151.H (n + 1) = Erdos151.H n + 1 →
    G.CliqueFree 4 →
    (∀ v, 1 ≤ (univ.filter (G.Adj v)).card) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (n + 1)) →
    (¬ ∃ c : Fin (n + 1) → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y) →
    (∃ U : Finset (Fin (n + 1)), U.Nonempty ∧ ∀ v ∈ U, 5 ≤ (U.filter (G.Adj v)).card) →
    (¬ ∃ F : SimpleGraph (Fin (n + 1)), F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y) →
    (∀ A B : Finset (Fin (n + 1)), B.Nonempty → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n + 1 - B.card) < Erdos151.H (n + 1)) →
    (∃ T : Finset (Finset (Fin (n + 1))), 4 ≤ T.card ∧
      (∀ t ∈ T, G.IsNClique 3 t) ∧
      (∃ u v : Fin (n + 1), G.Adj u v ∧
        4 ≤ (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card) ∧
      let edges := fun t : Finset (Fin (n + 1)) => t.sym2.filter (fun e => ¬ e.IsDiag)
      (∀ S ⊆ T.biUnion edges, S.card ≤ (T.filter (fun t => ∃ e ∈ S, e ∈ edges t)).card) ∧
      (∀ S ⊂ T.biUnion edges, S.Nonempty →
        S.card < (T.filter (fun t => ∃ e ∈ S, e ∈ edges t)).card) ∧
      (∃ e ∈ T.biUnion edges, 4 ≤ (T.filter (fun t => e ∈ edges t)).card)) →
    cliqueTransversalNumber G ≤ (n + 1) - Erdos151.H (n + 1)

section Helpers

/- ## Part 1: `Erdos151.H` Upper Bounds & Jump Identity -/

private lemma H_le_of_witness {m k : ℕ} (F : SimpleGraph (Fin m)) (hF : F.CliqueFree 3)
    (hno : ∀ s : Finset (Fin m), ¬ F.IsNIndepSet (k + 1) s) :
    Erdos151.H m ≤ k := by
  unfold Erdos151.H
  apply csSup_le
  · refine ⟨0, fun _ _ => ⟨∅, by simp, rfl⟩⟩
  · intro r hr
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs⟩ := hr F hF
    have hle : k + 1 ≤ s.card := by rw [hs.card_eq]; omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hle
    exact hno t ⟨hs.isIndepSet.mono (by exact_mod_cast ht_sub), ht_card⟩

private lemma H_succ_le (n : ℕ) : Erdos151.H (n + 1) ≤ Erdos151.H n + 1 := by
  unfold Erdos151.H
  apply csSup_le
  · refine ⟨0, fun _ _ => ⟨∅, by simp, rfl⟩⟩
  · intro r hr
    by_cases hr0 : r = 0
    · omega
    have hmem : r - 1 ∈ {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
        ∃ s : Finset (Fin n), G.IsNIndepSet k s} := by
      intro G hG
      let G' : SimpleGraph (Fin (n + 1)) :=
        { Adj := fun a b => ∃ (ha : a.val < n) (hb : b.val < n), G.Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩
          symm := ⟨fun _ _ ⟨ha, hb, h⟩ => ⟨hb, ha, h.symm⟩⟩
          loopless := ⟨fun _ ⟨ha, _, h⟩ => G.loopless.irrefl ⟨_, ha⟩ h⟩ }
      have hG' : G'.CliqueFree 3 := by
        intro t ht
        have hall : ∀ x ∈ t, x.val < n := by
          intro x hx
          obtain ⟨y, hy, hxy⟩ := Finset.exists_mem_ne (by rw [ht.card_eq]; omega) x
          obtain ⟨hx', _, _⟩ := ht.isClique hx hy hxy.symm
          exact hx'
        let f : Fin (n + 1) → Fin n := fun x => if h : x.val < n then ⟨x.val, h⟩ else ⟨0, by
          obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [ht.card_eq]; omega)
          exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hall x0 hx0)⟩
        have hinj : Set.InjOn f (t : Set (Fin (n + 1))) := by
          intro x hx y hy hxy
          have hx' := hall x hx
          have hy' := hall y hy
          simp only [f, dif_pos hx', dif_pos hy', Fin.mk.injEq] at hxy
          exact Fin.ext hxy
        apply hG (t.image f)
        refine ⟨?_, ?_⟩
        · intro a ha b hb hab
          obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
          obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
          have hxy : x ≠ y := fun h => hab (by rw [h])
          obtain ⟨hx', hy', hadj⟩ := ht.isClique hx hy hxy
          simpa [f, dif_pos hx', dif_pos hy'] using hadj
        · rw [card_image_of_injOn hinj, ht.card_eq]
      obtain ⟨s, hs⟩ := hr G' hG'
      let s0 : Finset (Fin (n + 1)) := s.erase ⟨n, Nat.lt_succ_self n⟩
      have hs0_card : r - 1 ≤ s0.card := by
        have h1 : s.card - 1 ≤ s0.card := Finset.pred_card_le_card_erase
        rw [hs.card_eq] at h1
        exact h1
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hs0_card
      have ht_lt : ∀ x ∈ t, x.val < n := by
        intro x hx
        have hne : x ≠ ⟨n, Nat.lt_succ_self n⟩ := (mem_erase.mp (ht_sub hx)).1
        have hlt : x.val < n + 1 := x.2
        have hne' : x.val ≠ n := fun h => hne (Fin.ext h)
        omega
      by_cases hn0 : n = 0
      · subst hn0
        have ht0 : t.card = 0 := by
          by_contra hpos
          obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
          exact Nat.not_lt_zero _ (ht_lt x hx)
        have hr1 : r - 1 = 0 := by omega
        exact ⟨∅, by rw [hr1]; exact ⟨by simp, rfl⟩⟩
      let g : Fin (n + 1) → Fin n := fun x => if h : x.val < n then ⟨x.val, h⟩ else ⟨0, Nat.pos_of_ne_zero hn0⟩
      have hinj : Set.InjOn g (t : Set (Fin (n + 1))) := by
        intro x hx y hy hxy
        have hx' := ht_lt x hx
        have hy' := ht_lt y hy
        simp only [g, dif_pos hx', dif_pos hy', Fin.mk.injEq] at hxy
        exact Fin.ext hxy
      refine ⟨t.image g, ?_, ?_⟩
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
        have hxy : x ≠ y := fun h => hab (by rw [h])
        have hx' := ht_lt x hx
        have hy' := ht_lt y hy
        intro hadj
        have hadj' : G'.Adj x y := ⟨hx', hy', by simpa [g, dif_pos hx', dif_pos hy'] using hadj⟩
        exact hs.isIndepSet (mem_of_mem_erase (ht_sub hx)) (mem_of_mem_erase (ht_sub hy)) hxy hadj'
      · rw [card_image_of_injOn hinj, ht_card]
    have hbdd : BddAbove {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
        ∃ s : Finset (Fin n), G.IsNIndepSet k s} := by
      refine ⟨n, fun k hk => ?_⟩
      have hbot : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 := by
        intro t ht
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [ht.card_eq]; omega)
        exact ht.isClique hx hy hxy
      obtain ⟨s, hs⟩ := hk ⊥ hbot
      calc k = s.card := hs.card_eq.symm
        _ ≤ (univ : Finset (Fin n)).card := card_le_univ s
        _ = n := by simp
    have hle : r - 1 ≤ sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 →
        ∃ s : Finset (Fin n), G.IsNIndepSet k s} := le_csSup hbdd hmem
    omega

private lemma one_le_deg_of_guard {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (hjump : Erdos151.H (n + 1) = Erdos151.H n + 1)
    (hguard : ∀ A B : Finset (Fin (n + 1)), B.Nonempty → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (n + 1 - B.card) < Erdos151.H (n + 1))
    (v : Fin (n + 1)) :
    1 ≤ (univ.filter (G.Adj v)).card := by
  by_contra h0
  have hdeg0 : (univ.filter (G.Adj v)).card = 0 := by omega
  have hno_adj : ∀ w, ¬ G.Adj v w := by
    intro w hadj
    have hmem : w ∈ univ.filter (G.Adj v) := mem_filter.mpr ⟨mem_univ _, hadj⟩
    have hpos : 0 < (univ.filter (G.Adj v)).card := card_pos.mpr ⟨w, hmem⟩
    omega
  have hlt := hguard {v} {v} (singleton_nonempty v) Subset.rfl (by
    intro t ht ⟨x, hxt, hxv⟩
    have hxv' : x = v := mem_singleton.mp hxv
    subst hxv'
    obtain ⟨y, hyt, hyx⟩ := Finset.exists_mem_ne (s := t) (by have := ht.2; omega) x
    exact (hno_adj y (ht.1.1 hxt hyt hyx.symm)).elim)
  simp only [card_singleton, Nat.add_sub_cancel] at hlt
  omega

/- ## Part 2: `C₅`-Pullback Hitting Theorem & 4-Degeneracy Core -/

private def c5Adj (a b : Fin 5) : Bool :=
  let d := (b.val + 5 - a.val) % 5
  d == 1 || d == 4

private lemma c5Adj_symm (a b : Fin 5) : c5Adj a b = c5Adj b a := by
  revert a b; decide

private lemma c5Adj_triangle_free (a b c : Fin 5) :
    ¬ (c5Adj a b = true ∧ c5Adj a c = true ∧ c5Adj b c = true) := by
  revert a b c; decide

private lemma c5Adj_hit_triple (a b c : Fin 5) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    c5Adj a b = true ∨ c5Adj a c = true ∨ c5Adj b c = true := by
  revert a b c; decide

private lemma hitting_of_five_coloring {n : ℕ} (G : SimpleGraph (Fin n)) (hK4 : G.CliqueFree 4)
    (c : Fin n → Fin 5) (hc : ∀ x y, G.Adj x y → c x ≠ c y) :
    ∃ F : SimpleGraph (Fin n), F.CliqueFree 3 ∧
      ∀ t, G.IsBigMaximalClique t → ∃ x ∈ t, ∃ y ∈ t, F.Adj x y := by
  let F : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ (c5Adj (c x) (c y) = true ∨ ∀ w, ¬ (G.Adj x w ∧ G.Adj y w))
      symm := ⟨fun x y ⟨hxy, h⟩ => ⟨hxy.symm, by
        rcases h with h1 | h2
        · exact Or.inl (by rw [c5Adj_symm]; exact h1)
        · exact Or.inr (fun w ⟨hyw, hxw⟩ => h2 w ⟨hxw, hyw⟩)⟩⟩
      loopless := ⟨fun x ⟨hxx, _⟩ => G.loopless.irrefl x hxx⟩ }
  refine ⟨F, ?_, ?_⟩
  · intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have hfxy : F.Adj x y := ht.isClique (by simp) (by simp) hxy
    have hfxz : F.Adj x z := ht.isClique (by simp) (by simp) hxz
    have hfyz : F.Adj y z := ht.isClique (by simp) (by simp) hyz
    have hc1 : c5Adj (c x) (c y) = true := hfxy.2.resolve_right (fun h => h z ⟨hfxz.1, hfyz.1⟩)
    have hc2 : c5Adj (c x) (c z) = true := hfxz.2.resolve_right (fun h => h y ⟨hfxy.1, hfyz.1.symm⟩)
    have hc3 : c5Adj (c y) (c z) = true := hfyz.2.resolve_right (fun h => h x ⟨hfxy.1.symm, hfxz.1.symm⟩)
    exact c5Adj_triangle_free (c x) (c y) (c z) ⟨hc1, hc2, hc3⟩
  · intro t ht
    have hcard_ge : 2 ≤ t.card := ht.2
    have hcard_le : t.card ≤ 3 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨q, hq_sub, hq_card⟩ := Finset.exists_subset_card_eq hgt
      exact hK4 q ⟨ht.1.1.subset (by exact_mod_cast hq_sub), hq_card⟩
    by_cases h2 : t.card = 2
    · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp h2
      have hadj : G.Adj x y := ht.1.1 (by simp) (by simp) hxy
      refine ⟨x, by simp, y, by simp, hadj, Or.inr ?_⟩
      intro w ⟨hxw, hyw⟩
      have hcl : G.IsClique (↑(insert w ({x, y} : Finset (Fin n))) : Set (Fin n)) := by
        intro a ha b hb hab
        simp only [mem_coe, mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · exact (hab rfl).elim
        · exact hxw.symm
        · exact hyw.symm
        · exact hxw
        · exact (hab rfl).elim
        · exact hadj
        · exact hyw
        · exact hadj.symm
        · exact (hab rfl).elim
      have hw_mem : w ∈ ({x, y} : Finset (Fin n)) :=
        ht.1.2 hcl (subset_insert w {x, y}) (mem_insert_self w {x, y})
      simp only [mem_insert, mem_singleton] at hw_mem
      rcases hw_mem with rfl | rfl
      · exact G.loopless.irrefl w hxw
      · exact G.loopless.irrefl w hyw
    · have h3 : t.card = 3 := by omega
      obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
      have gxy : G.Adj x y := ht.1.1 (by simp) (by simp) hxy
      have gxz : G.Adj x z := ht.1.1 (by simp) (by simp) hxz
      have gyz : G.Adj y z := ht.1.1 (by simp) (by simp) hyz
      rcases c5Adj_hit_triple (c x) (c y) (c z) (hc _ _ gxy) (hc _ _ gxz) (hc _ _ gyz) with h | h | h
      · exact ⟨x, by simp, y, by simp, gxy, Or.inl h⟩
      · exact ⟨x, by simp, z, by simp, gxz, Or.inl h⟩
      · exact ⟨y, by simp, z, by simp, gyz, Or.inl h⟩

private lemma five_colorable_of_four_degenerate {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg : ∀ U : Finset (Fin n), U.Nonempty → ∃ v ∈ U, (U.filter (G.Adj v)).card ≤ 4) :
    ∃ c : Fin n → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y := by
  have haux : ∀ k : ℕ, ∀ S : Finset (Fin n), S.card = k →
      ∃ c : Fin n → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
    intro k
    induction k with
    | zero =>
      intro S hS
      refine ⟨fun _ => 0, fun x hx => ?_⟩
      rw [card_eq_zero.mp hS] at hx
      exact (notMem_empty _ hx).elim
    | succ k ih =>
      intro S hS
      obtain ⟨v, hvS, hvdeg⟩ := hdeg S (card_pos.mp (by omega))
      have hcard : (S.erase v).card = k := by
        rw [card_erase_of_mem hvS, hS]; omega
      obtain ⟨c, hc⟩ := ih (S.erase v) hcard
      let used : Finset (Fin 5) := (S.filter (G.Adj v)).image c
      have hused : used.card ≤ 4 := (card_image_le).trans hvdeg
      have hne : (univ \ used).Nonempty := by
        apply card_pos.mp
        have hsub : used ⊆ (univ : Finset (Fin 5)) := subset_univ _
        rw [card_sdiff, inter_eq_left.mpr hsub, card_univ, Fintype.card_fin]
        omega
      obtain ⟨col, hcol⟩ := hne
      have hcol_not : col ∉ used := (mem_sdiff.mp hcol).2
      refine ⟨Function.update c v col, ?_⟩
      intro x hx y hy hxy
      by_cases hxv : x = v
      · subst hxv
        have hyv : y ≠ x := (G.ne_of_adj hxy).symm
        simp only [Function.update_self, Function.update_of_ne hyv]
        intro heq
        apply hcol_not
        exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩, heq.symm⟩
      · by_cases hyv : y = v
        · subst hyv
          simp only [Function.update_self, Function.update_of_ne hxv]
          intro heq
          apply hcol_not
          exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hxy.symm⟩, heq⟩
        · simp only [Function.update_of_ne hxv, Function.update_of_ne hyv]
          exact hc x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy
  obtain ⟨c, hc⟩ := haux n univ (by simp)
  exact ⟨c, fun x y hxy => hc x (mem_univ x) y (mem_univ y) hxy⟩

private lemma exists_min_deg_five_core {n : ℕ} (G : SimpleGraph (Fin n))
    (hno5 : ¬ ∃ c : Fin n → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y) :
    ∃ U : Finset (Fin n), U.Nonempty ∧ ∀ v ∈ U, 5 ≤ (U.filter (G.Adj v)).card := by
  by_contra h
  push Not at h
  apply hno5
  apply five_colorable_of_four_degenerate G
  intro U hU
  obtain ⟨v, hv, hlt⟩ := h U hU
  exact ⟨v, hv, by omega⟩

/- ## Part 3: Ramsey Lower-Bound Witnesses (`Clebsch(16) ⊔ C₁₃(1, 5)` and `3 × C₁₃(1, 5)`) -/

private def checkNoIndep (adj : Nat → Nat → Bool) : Nat → List Nat → List Nat → Bool
  | 0, _, _ => false
  | _ + 1, _, [] => true
  | k + 1, chosen, x :: xs =>
      (if chosen.all (fun c => !adj c x) then checkNoIndep adj k (x :: chosen) xs else true) &&
      checkNoIndep adj (k + 1) chosen xs

private lemma checkNoIndep_sound (adj : Nat → Nat → Bool) :
    ∀ (L : List Nat) (k : Nat) (chosen : List Nat),
      checkNoIndep adj k chosen L = true →
      ∀ (S : Finset Nat), (∀ x ∈ S, x ∈ L) →
        (∀ c ∈ chosen, ∀ x ∈ S, adj c x = false) →
        (∀ x ∈ S, ∀ y ∈ S, x ≠ y → adj x y = false) →
        S.card < k := by
  intro L
  induction L with
  | nil =>
    intro k chosen hok S hSL _ _
    cases k with
    | zero => simp [checkNoIndep] at hok
    | succ k =>
      have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by simpa using hSL x hx)
      simp [hS]
  | cons x xs ih =>
    intro k chosen hok S hSL hch hind
    cases k with
    | zero => simp [checkNoIndep] at hok
    | succ k =>
      simp only [checkNoIndep, Bool.and_eq_true] at hok
      by_cases hxS : x ∈ S
      · have hall : chosen.all (fun c => !adj c x) = true := by
          rw [List.all_eq_true]
          intro c hc
          simp [hch c hc x hxS]
        have hok1 : checkNoIndep adj k (x :: chosen) xs = true := by
          simpa [hall] using hok.1
        have hsub : ∀ y ∈ S.erase x, y ∈ xs := by
          intro y hy
          have hy_ne : y ≠ x := (mem_erase.mp hy).1
          have hyS : y ∈ S := (mem_erase.mp hy).2
          rcases List.mem_cons.mp (hSL y hyS) with rfl | h
          · exact (hy_ne rfl).elim
          · exact h
        have hch' : ∀ c ∈ x :: chosen, ∀ y ∈ S.erase x, adj c y = false := by
          intro c hc y hy
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hind c hxS y (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm
          · exact hch c hc' y (mem_of_mem_erase hy)
        have hlt := ih k (x :: chosen) hok1 (S.erase x) hsub hch' (fun a ha b hb hab =>
          hind a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) hab)
        have hcard : (S.erase x).card + 1 = S.card := card_erase_add_one hxS
        omega
      · apply ih (k + 1) chosen hok.2 S
        · intro y hy
          rcases List.mem_cons.mp (hSL y hy) with rfl | h
          · exact (hxS hy).elim
          · exact h
        · exact hch
        · exact hind

private def c13AdjNat (a b : Nat) : Bool :=
  let d := (b + 13 - a) % 13
  d == 1 || d == 5 || d == 8 || d == 12

private lemma c13_no_indep5_ok : checkNoIndep c13AdjNat 5 [] (List.range 13) = true := by decide

private def pop4 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)

private def clebschAdjNat (a b : Nat) : Bool :=
  let d := pop4 (Nat.xor a b)
  d == 1 || d == 4

private lemma clebsch_no_indep6_ok : checkNoIndep clebschAdjNat 6 [] (List.range 16) = true := by decide

private def c13Adj (a b : Fin 13) : Bool := c13AdjNat a.val b.val

private lemma c13Adj_symm (a b : Fin 13) : c13Adj a b = c13Adj b a := by
  revert a b; decide

private lemma c13Adj_irrefl (a : Fin 13) : c13Adj a a = false := by
  revert a; decide

private lemma c13Adj_triFree (a b c : Fin 13) :
    ¬ (c13Adj a b = true ∧ c13Adj a c = true ∧ c13Adj b c = true) := by
  revert a b c; decide

private def clebschAdj (a b : Fin 16) : Bool := clebschAdjNat a.val b.val

private lemma clebschAdj_symm (a b : Fin 16) : clebschAdj a b = clebschAdj b a := by
  revert a b; decide

private lemma clebschAdj_irrefl (a : Fin 16) : clebschAdj a a = false := by
  revert a; decide

private lemma clebschAdj_triFree (a b c : Fin 16) :
    ¬ (clebschAdj a b = true ∧ clebschAdj a c = true ∧ clebschAdj b c = true) := by
  revert a b c; decide

private lemma c13_indep_le_four (S : Finset (Fin 13))
    (hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c13Adj x y = false) :
    S.card ≤ 4 := by
  have hlt := checkNoIndep_sound c13AdjNat (List.range 13) 5 [] c13_no_indep5_ok
    (S.image Fin.val)
    (fun x hx => by
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact List.mem_range.mpr a.2)
    (fun _ hc => (List.not_mem_nil hc).elim)
    (fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact hind a ha b hb (fun hab => hxy (congrArg Fin.val hab)))
  rw [card_image_of_injective _ Fin.val_injective] at hlt
  omega

private lemma clebsch_indep_le_five (S : Finset (Fin 16))
    (hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → clebschAdj x y = false) :
    S.card ≤ 5 := by
  have hlt := checkNoIndep_sound clebschAdjNat (List.range 16) 6 [] clebsch_no_indep6_ok
    (S.image Fin.val)
    (fun x hx => by
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact List.mem_range.mpr a.2)
    (fun _ hc => (List.not_mem_nil hc).elim)
    (fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact hind a ha b hb (fun hab => hxy (congrArg Fin.val hab)))
  rw [card_image_of_injective _ Fin.val_injective] at hlt
  omega

private lemma H_le_nine_of_le_twenty_nine {m : ℕ} (hm : m ≤ 29) : Erdos151.H m ≤ 9 := by
  let W : SimpleGraph (Fin m) :=
    { Adj := fun a b =>
        (∃ (ha : a.val < 16) (hb : b.val < 16), clebschAdj ⟨a.val, ha⟩ ⟨b.val, hb⟩ = true) ∨
        (∃ (ha : 16 ≤ a.val) (hb : 16 ≤ b.val),
          c13Adj ⟨a.val - 16, by omega⟩ ⟨b.val - 16, by omega⟩ = true)
      symm := ⟨fun a b h => by
        rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩
        · exact Or.inl ⟨hb, ha, by rw [clebschAdj_symm]; exact hab⟩
        · exact Or.inr ⟨hb, ha, by rw [c13Adj_symm]; exact hab⟩⟩
      loopless := ⟨fun a h => by
        rcases h with ⟨ha, _, hab⟩ | ⟨ha, _, hab⟩
        · exact Bool.false_ne_true ((clebschAdj_irrefl _).symm.trans hab)
        · exact Bool.false_ne_true ((c13Adj_irrefl _).symm.trans hab)⟩ }
  apply H_le_of_witness W
  · intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have axy := ht.isClique (by simp) (by simp) hxy
    have axz := ht.isClique (by simp) (by simp) hxz
    have ayz := ht.isClique (by simp) (by simp) hyz
    rcases axy with ⟨hx, hy, h1⟩ | ⟨hx, hy, h1⟩
    · rcases axz with ⟨_, hz, h2⟩ | ⟨hx', _, _⟩
      · rcases ayz with ⟨_, _, h3⟩ | ⟨hy', _, _⟩
        · exact clebschAdj_triFree _ _ _ ⟨h1, h2, h3⟩
        · omega
      · omega
    · rcases axz with ⟨hx', _, _⟩ | ⟨_, hz, h2⟩
      · omega
      · rcases ayz with ⟨hy', _, _⟩ | ⟨_, _, h3⟩
        · omega
        · exact c13Adj_triFree _ _ _ ⟨h1, h2, h3⟩
  · intro s hs
    let s1 := s.filter (fun x : Fin m => x.val < 16)
    let s2 := s.filter (fun x : Fin m => 16 ≤ x.val)
    have hcard_eq : s.card = s1.card + s2.card := by
      have hdisj : Disjoint s1 s2 := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (mem_filter.mp hx1).2
        have h2 := (mem_filter.mp hx2).2
        omega
      have hunion : s1 ∪ s2 = s := by
        ext x
        simp only [s1, s2, mem_union, mem_filter]
        constructor
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
        · intro hx
          by_cases h : x.val < 16
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, by omega⟩
      rw [← hunion, card_union_of_disjoint hdisj]
    let f1 : Fin m → Fin 16 := fun x => if h : x.val < 16 then ⟨x.val, h⟩ else 0
    have hf1_inj : Set.InjOn f1 (s1 : Set (Fin m)) := by
      intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      simp only [f1, dif_pos hx', dif_pos hy', Fin.mk.injEq] at hxy
      exact Fin.ext hxy
    have hs1_le : s1.card ≤ 5 := by
      rw [← card_image_of_injOn hf1_inj]
      apply clebsch_indep_le_five
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      simp only [f1, dif_pos hx', dif_pos hy']
      cases h : clebschAdj ⟨x.val, hx'⟩ ⟨y.val, hy'⟩
      · rfl
      · exact (hs.isIndepSet (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
          (Or.inl ⟨hx', hy', h⟩)).elim
    let f2 : Fin m → Fin 13 := fun x => if h : 16 ≤ x.val then ⟨x.val - 16, by omega⟩ else 0
    have hf2_inj : Set.InjOn f2 (s2 : Set (Fin m)) := by
      intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      simp only [f2, dif_pos hx', dif_pos hy', Fin.mk.injEq] at hxy
      exact Fin.ext (by omega)
    have hs2_le : s2.card ≤ 4 := by
      rw [← card_image_of_injOn hf2_inj]
      apply c13_indep_le_four
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      simp only [f2, dif_pos hx', dif_pos hy']
      cases h : c13Adj ⟨x.val - 16, by omega⟩ ⟨y.val - 16, by omega⟩
      · rfl
      · exact (hs.isIndepSet (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
          (Or.inr ⟨hx', hy', h⟩)).elim
    have h10 := hs.card_eq
    omega

private lemma H_le_twelve_of_le_thirty_nine {m : ℕ} (hm : m ≤ 39) : Erdos151.H m ≤ 12 := by
  let W : SimpleGraph (Fin m) :=
    { Adj := fun a b =>
        a.val / 13 = b.val / 13 ∧
        c13Adj ⟨a.val % 13, Nat.mod_lt _ (by decide)⟩ ⟨b.val % 13, Nat.mod_lt _ (by decide)⟩ = true
      symm := ⟨fun a b ⟨hq, hc⟩ => ⟨hq.symm, by rw [c13Adj_symm]; exact hc⟩⟩
      loopless := ⟨fun a ⟨_, hc⟩ => Bool.false_ne_true ((c13Adj_irrefl _).symm.trans hc)⟩ }
  apply H_le_of_witness W
  · intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    exact c13Adj_triFree _ _ _ ⟨(ht.isClique (by simp) (by simp) hxy).2,
      (ht.isClique (by simp) (by simp) hxz).2, (ht.isClique (by simp) (by simp) hyz).2⟩
  · intro s hs
    let blk (q : ℕ) := s.filter (fun x : Fin m => x.val / 13 = q)
    have hblk_le (q : ℕ) : (blk q).card ≤ 4 := by
      let f : Fin m → Fin 13 := fun x => ⟨x.val % 13, Nat.mod_lt _ (by decide)⟩
      have hinj : Set.InjOn f (blk q : Set (Fin m)) := by
        intro x hx y hy hxy
        have hxq := (mem_filter.mp hx).2
        have hyq := (mem_filter.mp hy).2
        simp only [f, Fin.mk.injEq] at hxy
        exact Fin.ext (by omega)
      rw [← card_image_of_injOn hinj]
      apply c13_indep_le_four
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hxq := (mem_filter.mp hx).2
      have hyq := (mem_filter.mp hy).2
      cases h : c13Adj (f x) (f y)
      · rfl
      · exact (hs.isIndepSet (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
          ⟨hxq.trans hyq.symm, h⟩).elim
    have hdisj01 : Disjoint (blk 0) (blk 1) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have a := (mem_filter.mp h0).2; have b := (mem_filter.mp h1).2; omega
    have hdisj012 : Disjoint (blk 0 ∪ blk 1) (blk 2) := by
      rw [Finset.disjoint_left]; intro x h01 h2
      have c := (mem_filter.mp h2).2
      rcases mem_union.mp h01 with h0 | h1
      · have a := (mem_filter.mp h0).2; omega
      · have b := (mem_filter.mp h1).2; omega
    have hunion : (blk 0 ∪ blk 1) ∪ blk 2 = s := by
      ext x
      simp only [blk, mem_union, mem_filter]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hlt : x.val < 39 := lt_of_lt_of_le x.2 hm
        have hq : x.val / 13 = 0 ∨ x.val / 13 = 1 ∨ x.val / 13 = 2 := by omega
        rcases hq with h0 | h1 | h2
        · exact Or.inl (Or.inl ⟨hx, h0⟩)
        · exact Or.inl (Or.inr ⟨hx, h1⟩)
        · exact Or.inr ⟨hx, h2⟩
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj012, card_union_of_disjoint hdisj01, hs.card_eq] at hcard
    have h0 := hblk_le 0; have h1 := hblk_le 1; have h2 := hblk_le 2
    omega

/- ## Part 4: Heavy-Edge Structure of `T` -/

private lemma heavy_edge_common_neighbors {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (Finset (Fin n))) (hTtri : ∀ t ∈ T, G.IsNClique 3 t)
    (e : Sym2 (Fin n)) (he_mem : e ∈ T.biUnion (fun t => t.sym2.filter (fun e => ¬ e.IsDiag)))
    (h4 : 4 ≤ (T.filter (fun t => e ∈ t.sym2.filter (fun e => ¬ e.IsDiag))).card) :
    4 ≤ T.card ∧
    ∃ u v : Fin n, G.Adj u v ∧ 4 ≤ (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card := by
  have hT4 : 4 ≤ T.card := h4.trans (card_le_card (filter_subset _ _))
  refine ⟨hT4, ?_⟩
  obtain ⟨t0, ht0T, ht0e⟩ := mem_biUnion.mp he_mem
  induction e using Sym2.ind with
  | _ u v =>
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := (mem_filter.mp ht0e).2
    have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
    have hu0 : u ∈ t0 := Finset.mem_sym2_iff.mp (mem_filter.mp ht0e).1 u (Sym2.mem_mk_left u v)
    have hv0 : v ∈ t0 := Finset.mem_sym2_iff.mp (mem_filter.mp ht0e).1 v (Sym2.mem_mk_right u v)
    have hadj : G.Adj u v := (hTtri t0 ht0T).isClique hu0 hv0 huv
    refine ⟨u, v, hadj, ?_⟩
    let Tf := T.filter (fun t => s(u, v) ∈ t.sym2.filter (fun e => ¬ e.IsDiag))
    have hthird : ∀ t ∈ Tf, ∃ w : Fin n, t = {u, v, w} ∧ G.Adj u w ∧ G.Adj v w := by
      intro t ht
      have htT : t ∈ T := (mem_filter.mp ht).1
      have hte : s(u, v) ∈ t.sym2 := (mem_filter.mp (mem_filter.mp ht).2).1
      have hut : u ∈ t := Finset.mem_sym2_iff.mp hte u (Sym2.mem_mk_left u v)
      have hvt : v ∈ t := Finset.mem_sym2_iff.mp hte v (Sym2.mem_mk_right u v)
      have hsub : ({u, v} : Finset (Fin n)) ⊆ t := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard_sdiff : (t \ {u, v}).card = 1 := by
        rw [card_sdiff, inter_eq_left.mpr hsub, (hTtri t htT).card_eq, card_pair huv]
      obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hwt : w ∈ t := (mem_sdiff.mp (hw_eq ▸ mem_singleton_self w)).1
      have hw_not : w ∉ ({u, v} : Finset (Fin n)) := (mem_sdiff.mp (hw_eq ▸ mem_singleton_self w)).2
      have hwu : u ≠ w := fun h => hw_not (by simp [h])
      have hwv : v ≠ w := fun h => hw_not (by simp [h])
      refine ⟨w, ?_, (hTtri t htT).isClique hut hwt hwu, (hTtri t htT).isClique hvt hwt hwv⟩
      ext x
      constructor
      · intro hx
        by_cases hxu : x = u
        · simp [hxu]
        · by_cases hxv : x = v
          · simp [hxv]
          · have hxs : x ∈ t \ {u, v} := mem_sdiff.mpr ⟨hx, by simp [hxu, hxv]⟩
            rw [hw_eq, mem_singleton] at hxs
            simp [hxs]
      · intro hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
    let f : Finset (Fin n) → Fin n := fun t =>
      if h : t ∈ Tf then (hthird t h).choose else u
    have hf_mem : ∀ t ∈ Tf, f t ∈ univ.filter (fun w => G.Adj u w ∧ G.Adj v w) := by
      intro t ht
      simp only [f, dif_pos ht, mem_filter, mem_univ, true_and]
      exact (hthird t ht).choose_spec.2
    have hf_inj : Set.InjOn f (Tf : Set (Finset (Fin n))) := by
      intro t1 ht1 t2 ht2 hEq
      have ht1' : t1 ∈ Tf := ht1
      have ht2' : t2 ∈ Tf := ht2
      have h1 := (hthird t1 ht1').choose_spec.1
      have h2 := (hthird t2 ht2').choose_spec.1
      dsimp only [f] at hEq
      rw [dif_pos ht1', dif_pos ht2'] at hEq
      rw [h1, h2, hEq]
    calc 4 ≤ Tf.card := h4
      _ = (Tf.image f).card := (card_image_of_injOn hf_inj).symm
      _ ≤ (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card :=
        card_le_card (fun w hw => by
          obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
          exact hf_mem t ht)

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R2_H2_R1.H3 := by
  intro h1 h2 n G h10 hjump hK4 hdeg hno hguard hT
  have hjump_eq : Erdos151.H (n + 1) = Erdos151.H n + 1 := by
    have hle := H_succ_le n
    omega
  have hdeg1 : ∀ v, 1 ≤ (univ.filter (G.Adj v)).card :=
    one_le_deg_of_guard G hjump_eq hguard
  have hno5 : ¬ ∃ c : Fin (n + 1) → Fin 5, ∀ x y, G.Adj x y → c x ≠ c y := by
    rintro ⟨c, hc⟩
    exact hno (hitting_of_five_coloring G hK4 c hc)
  have hcore : ∃ U : Finset (Fin (n + 1)), U.Nonempty ∧ ∀ v ∈ U, 5 ≤ (U.filter (G.Adj v)).card :=
    exists_min_deg_five_core G hno5
  have h29 : 29 ≤ n := by
    by_contra hlt
    push Not at hlt
    have hle9 := H_le_nine_of_le_twenty_nine (m := n + 1) (by omega)
    omega
  obtain ⟨T, _, hTtri, hdense, hstrict, e, he_mem, h4⟩ := hT
  obtain ⟨hT4, huv⟩ := heavy_edge_common_neighbors G T hTtri e he_mem h4
  have hT_rich : ∃ T : Finset (Finset (Fin (n + 1))), 4 ≤ T.card ∧
      (∀ t ∈ T, G.IsNClique 3 t) ∧
      (∃ u v : Fin (n + 1), G.Adj u v ∧
        4 ≤ (univ.filter (fun w => G.Adj u w ∧ G.Adj v w)).card) ∧
      let edges := fun t : Finset (Fin (n + 1)) => t.sym2.filter (fun e => ¬ e.IsDiag)
      (∀ S ⊆ T.biUnion edges, S.card ≤ (T.filter (fun t => ∃ e ∈ S, e ∈ edges t)).card) ∧
      (∀ S ⊂ T.biUnion edges, S.Nonempty →
        S.card < (T.filter (fun t => ∃ e ∈ S, e ∈ edges t)).card) ∧
      (∃ e ∈ T.biUnion edges, 4 ≤ (T.filter (fun t => e ∈ edges t)).card) :=
    ⟨T, hT4, hTtri, huv, hdense, hstrict, e, he_mem, h4⟩
  by_cases h12 : Erdos151.H (n + 1) ≤ 12
  · exact h1 n G h29 h10 h12 hjump_eq hK4 hdeg1 hdeg hno5 hcore hno hguard hT_rich
  · have h13 : 13 ≤ Erdos151.H (n + 1) := by omega
    have h39 : 39 ≤ n := by
      by_contra hlt
      push Not at hlt
      have hle12 := H_le_twelve_of_le_thirty_nine (m := n + 1) (by omega)
      omega
    exact h2 n G h39 h13 hjump_eq hK4 hdeg1 hdeg hno5 hcore hno hguard hT_rich

end OMA.R_Erdos151_erdos_151_R2_H2_R1_H3_R1
