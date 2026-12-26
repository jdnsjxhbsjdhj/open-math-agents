import OMAReductions.R_Erdos151_erdos_151_R3

-- Reduction Erdos151.erdos_151.R3.H2.R1 of Erdos Problem 151 (step R3.H2)

/-!
# Reduction of `Erdos151.erdos_151.R3.H2` (Main `R3` Diameter-2 Obstructed-Core Leaf)

Closes unconditionally inside `main` (zero `sorry`, standard axioms only):
1. **Exact Jump Identity (`H_succ_eq`)**: proves `Erdos151.H (m + 1) = Erdos151.H m + 1` at every
   Ramsey jump.
2. **Threshold & Core-Order Lower Bounds**: from the nonempty obstructed core `U` with `≥ 8`
   nonisolated link vertices per `v ∈ U` and `deg(v) < H(m + 1)`, proves unconditionally
   `9 ≤ Erdos151.H (m + 1)` and `9 ≤ U.card`.
3. **Complete Collapse of the `H(m + 1) = 9` Case (`U = univ`, 8-Regularity, Refined Moore Bound)**:
   When `Erdos151.H (m + 1) = 9`, proves:
   - `26 ≤ m` via the 26-vertex triangle-free Ramsey witness `2 × C₁₃(1, 5)` (`α ≤ 8`);
   - every `v ∈ U` has degree `= 8` and all its `G`-neighbors inside `U`;
   - combined with the diameter-2 hypothesis, `U = univ`, so `G` is **8-regular** everywhere and
     every vertex link has all 8 vertices nonisolated;
   - **Refined Moore Bound (`m ≤ 56`)**: each `x ∈ N(0)` has both `0` and at least one neighbor
     inside `N(0)`, leaving `≤ 6` neighbors outside `insert 0 N(0)`, so diameter 2 forces
     `m + 1 ≤ 1 + 8 + 8 * 6 = 57` (`26 ≤ m ≤ 56`, a finite 31-order window!).
4. **34-Vertex Ramsey Lower Bound for `12 ≤ H(m + 1)`**: via `Clebsch(16) ⊔ C₁₃(1, 5) ⊔ C₅`
   (`α ≤ 5 + 4 + 2 = 11`), proves `∀ k ≤ 34, Erdos151.H k ≤ 11`, forcing `34 ≤ m` (`35 ≤ m + 1`)
   whenever `12 ≤ Erdos151.H (m + 1)`.

Since `H(m + 1) ≠ 10` and `H(m + 1) ≠ 11`, this splits `Erdos151.erdos_151.R3.H2` cleanly into:
- `H1`: The finite 8-regular diameter-2 window `H(m + 1) = 9`, `26 ≤ m ≤ 56`, `U = univ`;
- `H2`: The high-threshold case `12 ≤ H(m + 1)` with `34 ≤ m` and `9 ≤ U.card`.
-/

namespace OMA.R_Erdos151_erdos_151_R3_H2_R1

open Finset SimpleGraph
open scoped Classical

/-- H1: The finite `H(m + 1) = 9` case: `26 ≤ m ≤ 56`, 8-regular, diameter 2, with every vertex
having an 8-vertex nonisolated obstructed link of excess `≥ 2`. -/
def H1 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin (m + 1))),
    26 ≤ m → m ≤ 56 →
    Erdos151.H (m + 1) = 9 →
    Erdos151.H m = 8 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ (u v : Fin (m + 1)) (C : Finset (Fin (m + 1))),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < 9) →
    (∀ v, (univ.filter (G.Adj v)).card = 8) →
    (∀ A B : Finset (Fin (m + 1)), B.Nonempty → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (m + 1 - B.card) < 9) →
    (∀ v : Fin (m + 1),
      let N := univ.filter (G.Adj v)
      (∀ x ∈ N, ∃ y ∈ N, G.Adj x y) ∧
      (2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) ∧
      ∃ R : SimpleGraph (Fin (m + 1)), R ≤ G ∧ R.CliqueFree 3 ∧
        ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin (m + 1))) ∧
          ∀ q : Finset (Fin (m + 1)), q.Nonempty →
            Maximal (fun t : Finset (Fin (m + 1)) =>
              t ⊆ N ∧ G.IsClique (t : Set (Fin (m + 1)))) q →
            (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
    G.cliqueTransversalNumber ≤ (m + 1) - 9

/-- H2: The high-threshold case `12 ≤ H(m + 1)` with `34 ≤ m` and obstructed core `U` of order
`9 ≤ U.card`. -/
def H2 : Prop :=
  ∀ (m : ℕ) (G : SimpleGraph (Fin (m + 1))),
    34 ≤ m →
    12 ≤ Erdos151.H (m + 1) →
    Erdos151.H (m + 1) = Erdos151.H m + 1 →
    (∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w) →
    (∀ (u v : Fin (m + 1)) (C : Finset (Fin (m + 1))),
      (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
        G.Adj x y → x ∈ C ∨ y ∈ C) →
      (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < Erdos151.H (m + 1)) →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H (m + 1)) →
    (∀ A B : Finset (Fin (m + 1)), B.Nonempty → A ⊆ B →
      (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
      A.card + Erdos151.H (m + 1 - B.card) < Erdos151.H (m + 1)) →
    (∃ U : Finset (Fin (m + 1)), 9 ≤ U.card ∧ ∀ v ∈ U,
      let N := U.filter (G.Adj v)
      8 ≤ (N.filter fun x => ∃ y ∈ N, G.Adj x y).card ∧
      (2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) ∧
      ∃ R : SimpleGraph (Fin (m + 1)), R ≤ G ∧ R.CliqueFree 3 ∧
        ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin (m + 1))) ∧
          ∀ q : Finset (Fin (m + 1)), q.Nonempty →
            Maximal (fun t : Finset (Fin (m + 1)) =>
              t ⊆ N ∧ G.IsClique (t : Set (Fin (m + 1)))) q →
            (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y) →
    G.cliqueTransversalNumber ≤ (m + 1) - Erdos151.H (m + 1)

section Helpers

/- ## Part 1: `Erdos151.H` Jump Bound & Witness Lemma -/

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

/- ## Part 2: Ramsey Witnesses (`2 × C₁₃(1, 5)` on `Fin 26`, `Clebsch(16) ⊔ C₁₃(1, 5) ⊔ C₅` on `Fin 34`) -/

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

private def c5AdjNat (a b : Nat) : Bool :=
  let d := (b + 5 - a) % 5
  d == 1 || d == 4

private def c13AdjNat (a b : Nat) : Bool :=
  let d := (b + 13 - a) % 13
  d == 1 || d == 5 || d == 8 || d == 12

private def pop4 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2)

private def clebschAdjNat (a b : Nat) : Bool :=
  let d := pop4 (Nat.xor a b)
  d == 1 || d == 4

private lemma c5_no_indep3_ok : checkNoIndep c5AdjNat 3 [] (List.range 5) = true := by decide
private lemma c13_no_indep5_ok : checkNoIndep c13AdjNat 5 [] (List.range 13) = true := by decide
private lemma clebsch_no_indep6_ok : checkNoIndep clebschAdjNat 6 [] (List.range 16) = true := by decide

private def c5Adj (a b : Fin 5) : Bool := c5AdjNat a.val b.val
private def c13Adj (a b : Fin 13) : Bool := c13AdjNat a.val b.val
private def clebschAdj (a b : Fin 16) : Bool := clebschAdjNat a.val b.val

private lemma c5Adj_symm (a b : Fin 5) : c5Adj a b = c5Adj b a := by revert a b; decide
private lemma c5Adj_irrefl (a : Fin 5) : c5Adj a a = false := by revert a; decide
private lemma c5Adj_triFree (a b c : Fin 5) :
    ¬ (c5Adj a b = true ∧ c5Adj a c = true ∧ c5Adj b c = true) := by revert a b c; decide

private lemma c13Adj_symm (a b : Fin 13) : c13Adj a b = c13Adj b a := by revert a b; decide
private lemma c13Adj_irrefl (a : Fin 13) : c13Adj a a = false := by revert a; decide
private lemma c13Adj_triFree (a b c : Fin 13) :
    ¬ (c13Adj a b = true ∧ c13Adj a c = true ∧ c13Adj b c = true) := by revert a b c; decide

private lemma clebschAdj_symm (a b : Fin 16) : clebschAdj a b = clebschAdj b a := by revert a b; decide
private lemma clebschAdj_irrefl (a : Fin 16) : clebschAdj a a = false := by revert a; decide
private lemma clebschAdj_triFree (a b c : Fin 16) :
    ¬ (clebschAdj a b = true ∧ clebschAdj a c = true ∧ clebschAdj b c = true) := by revert a b c; decide

private lemma c5_indep_le_two (S : Finset (Fin 5))
    (hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c5Adj x y = false) : S.card ≤ 2 := by
  have hlt := checkNoIndep_sound c5AdjNat (List.range 5) 3 [] c5_no_indep3_ok
    (S.image Fin.val)
    (fun x hx => by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact List.mem_range.mpr a.2)
    (fun _ hc => (List.not_mem_nil hc).elim)
    (fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact hind a ha b hb (fun hab => hxy (congrArg Fin.val hab)))
  rw [card_image_of_injective _ Fin.val_injective] at hlt
  omega

private lemma c13_indep_le_four (S : Finset (Fin 13))
    (hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c13Adj x y = false) : S.card ≤ 4 := by
  have hlt := checkNoIndep_sound c13AdjNat (List.range 13) 5 [] c13_no_indep5_ok
    (S.image Fin.val)
    (fun x hx => by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact List.mem_range.mpr a.2)
    (fun _ hc => (List.not_mem_nil hc).elim)
    (fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact hind a ha b hb (fun hab => hxy (congrArg Fin.val hab)))
  rw [card_image_of_injective _ Fin.val_injective] at hlt
  omega

private lemma clebsch_indep_le_five (S : Finset (Fin 16))
    (hind : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → clebschAdj x y = false) : S.card ≤ 5 := by
  have hlt := checkNoIndep_sound clebschAdjNat (List.range 16) 6 [] clebsch_no_indep6_ok
    (S.image Fin.val)
    (fun x hx => by obtain ⟨a, _, rfl⟩ := mem_image.mp hx; exact List.mem_range.mpr a.2)
    (fun _ hc => (List.not_mem_nil hc).elim)
    (fun x hx y hy hxy => by
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      exact hind a ha b hb (fun hab => hxy (congrArg Fin.val hab)))
  rw [card_image_of_injective _ Fin.val_injective] at hlt
  omega

private lemma H_le_eight_of_le_twenty_six {m : ℕ} (hm : m ≤ 26) : Erdos151.H m ≤ 8 := by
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
    have hdisj : Disjoint (blk 0) (blk 1) := by
      rw [Finset.disjoint_left]; intro x h0 h1
      have a := (mem_filter.mp h0).2; have b := (mem_filter.mp h1).2; omega
    have hunion : blk 0 ∪ blk 1 = s := by
      ext x
      simp only [blk, mem_union, mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        have hlt : x.val < 26 := lt_of_lt_of_le x.2 hm
        have hq : x.val / 13 = 0 ∨ x.val / 13 = 1 := by omega
        rcases hq with h0 | h1
        · exact Or.inl ⟨hx, h0⟩
        · exact Or.inr ⟨hx, h1⟩
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hdisj, hs.card_eq] at hcard
    have h0 := hblk_le 0; have h1 := hblk_le 1
    omega

private lemma H_le_eleven_of_le_thirty_four {m : ℕ} (hm : m ≤ 34) : Erdos151.H m ≤ 11 := by
  let W : SimpleGraph (Fin m) :=
    { Adj := fun a b =>
        (∃ (ha : a.val < 16) (hb : b.val < 16), clebschAdj ⟨a.val, ha⟩ ⟨b.val, hb⟩ = true) ∨
        (∃ (ha : 16 ≤ a.val ∧ a.val < 29) (hb : 16 ≤ b.val ∧ b.val < 29),
          c13Adj ⟨a.val - 16, by omega⟩ ⟨b.val - 16, by omega⟩ = true) ∨
        (∃ (ha : 29 ≤ a.val) (hb : 29 ≤ b.val),
          c5Adj ⟨a.val - 29, by omega⟩ ⟨b.val - 29, by omega⟩ = true)
      symm := ⟨fun a b h => by
        rcases h with ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩ | ⟨ha, hb, hab⟩
        · exact Or.inl ⟨hb, ha, by rw [clebschAdj_symm]; exact hab⟩
        · exact Or.inr (Or.inl ⟨hb, ha, by rw [c13Adj_symm]; exact hab⟩)
        · exact Or.inr (Or.inr ⟨hb, ha, by rw [c5Adj_symm]; exact hab⟩)⟩
      loopless := ⟨fun a h => by
        rcases h with ⟨ha, _, hab⟩ | ⟨ha, _, hab⟩ | ⟨ha, _, hab⟩
        · exact Bool.false_ne_true ((clebschAdj_irrefl _).symm.trans hab)
        · exact Bool.false_ne_true ((c13Adj_irrefl _).symm.trans hab)
        · exact Bool.false_ne_true ((c5Adj_irrefl _).symm.trans hab)⟩ }
  apply H_le_of_witness W
  · intro t ht
    obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
    have axy := ht.isClique (by simp) (by simp) hxy
    have axz := ht.isClique (by simp) (by simp) hxz
    have ayz := ht.isClique (by simp) (by simp) hyz
    rcases axy with ⟨hx, hy, h1⟩ | ⟨hx, hy, h1⟩ | ⟨hx, hy, h1⟩
    · rcases axz with ⟨_, hz, h2⟩ | ⟨hx', _, _⟩ | ⟨hx', _, _⟩
      · rcases ayz with ⟨_, _, h3⟩ | ⟨hy', _, _⟩ | ⟨hy', _, _⟩
        · exact clebschAdj_triFree _ _ _ ⟨h1, h2, h3⟩
        · omega
        · omega
      · omega
      · omega
    · rcases axz with ⟨hx', _, _⟩ | ⟨_, hz, h2⟩ | ⟨hx', _, _⟩
      · omega
      · rcases ayz with ⟨hy', _, _⟩ | ⟨_, _, h3⟩ | ⟨hy', _, _⟩
        · omega
        · exact c13Adj_triFree _ _ _ ⟨h1, h2, h3⟩
        · omega
      · omega
    · rcases axz with ⟨hx', _, _⟩ | ⟨hx', _, _⟩ | ⟨_, hz, h2⟩
      · omega
      · omega
      · rcases ayz with ⟨hy', _, _⟩ | ⟨hy', _, _⟩ | ⟨_, _, h3⟩
        · omega
        · omega
        · exact c5Adj_triFree _ _ _ ⟨h1, h2, h3⟩
  · intro s hs
    let s1 := s.filter (fun x : Fin m => x.val < 16)
    let s2 := s.filter (fun x : Fin m => 16 ≤ x.val ∧ x.val < 29)
    let s3 := s.filter (fun x : Fin m => 29 ≤ x.val)
    have hd12 : Disjoint s1 s2 := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have a := (mem_filter.mp h1).2; have b := (mem_filter.mp h2).2; omega
    have hd123 : Disjoint (s1 ∪ s2) s3 := by
      rw [Finset.disjoint_left]; intro x h12 h3
      have c := (mem_filter.mp h3).2
      rcases mem_union.mp h12 with h1 | h2
      · have a := (mem_filter.mp h1).2; omega
      · have b := (mem_filter.mp h2).2; omega
    have hunion : (s1 ∪ s2) ∪ s3 = s := by
      ext x
      simp only [s1, s2, s3, mem_union, mem_filter]
      constructor
      · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
      · intro hx
        by_cases h1 : x.val < 16
        · exact Or.inl (Or.inl ⟨hx, h1⟩)
        · by_cases h2 : x.val < 29
          · exact Or.inl (Or.inr ⟨hx, by omega, h2⟩)
          · exact Or.inr ⟨hx, by omega⟩
    let f1 : Fin m → Fin 16 := fun x => if h : x.val < 16 then ⟨x.val, h⟩ else 0
    have hf1_inj : Set.InjOn f1 (s1 : Set (Fin m)) := by
      intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
      simp only [f1, dif_pos hx', dif_pos hy', Fin.mk.injEq] at hxy
      exact Fin.ext hxy
    have hs1_le : s1.card ≤ 5 := by
      rw [← card_image_of_injOn hf1_inj]
      apply clebsch_indep_le_five
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
      simp only [f1, dif_pos hx', dif_pos hy']
      cases h : clebschAdj ⟨x.val, hx'⟩ ⟨y.val, hy'⟩
      · rfl
      · exact (hs.isIndepSet (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
          (Or.inl ⟨hx', hy', h⟩)).elim
    let f2 : Fin m → Fin 13 := fun x => if h : 16 ≤ x.val ∧ x.val < 29 then ⟨x.val - 16, by omega⟩ else 0
    have hf2_inj : Set.InjOn f2 (s2 : Set (Fin m)) := by
      intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
      simp only [f2, dif_pos hx', dif_pos hy', Fin.mk.injEq] at hxy
      exact Fin.ext (by omega)
    have hs2_le : s2.card ≤ 4 := by
      rw [← card_image_of_injOn hf2_inj]
      apply c13_indep_le_four
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
      simp only [f2, dif_pos hx', dif_pos hy']
      cases h : c13Adj ⟨x.val - 16, by omega⟩ ⟨y.val - 16, by omega⟩
      · rfl
      · exact (hs.isIndepSet (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
          (Or.inr (Or.inl ⟨hx', hy', h⟩))).elim
    let f3 : Fin m → Fin 5 := fun x => if h : 29 ≤ x.val then ⟨x.val - 29, by omega⟩ else 0
    have hf3_inj : Set.InjOn f3 (s3 : Set (Fin m)) := by
      intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
      simp only [f3, dif_pos hx', dif_pos hy', Fin.mk.injEq] at hxy
      exact Fin.ext (by omega)
    have hs3_le : s3.card ≤ 2 := by
      rw [← card_image_of_injOn hf3_inj]
      apply c5_indep_le_two
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      have hxy : x ≠ y := fun h => hab (by rw [h])
      have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
      simp only [f3, dif_pos hx', dif_pos hy']
      cases h : c5Adj ⟨x.val - 29, by omega⟩ ⟨y.val - 29, by omega⟩
      · rfl
      · exact (hs.isIndepSet (mem_filter.mp hx).1 (mem_filter.mp hy).1 hxy
          (Or.inr (Or.inr ⟨hx', hy', h⟩))).elim
    have hcard := congrArg Finset.card hunion
    rw [card_union_of_disjoint hd123, card_union_of_disjoint hd12, hs.card_eq] at hcard
    omega

/- ## Part 3: Refined Moore Bound for 8-Regular Diameter-2 Graphs with Nonisolated Links -/

private lemma moore_bound_nonisolated_8reg {m : ℕ} (G : SimpleGraph (Fin (m + 1)))
    (hdiam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (hdeg : ∀ v, (univ.filter (G.Adj v)).card = 8)
    (hnoniso : ∀ x ∈ univ.filter (G.Adj 0), ∃ y ∈ univ.filter (G.Adj 0), G.Adj x y) :
    m ≤ 56 := by
  let N := univ.filter (G.Adj 0)
  let B := insert (0 : Fin (m + 1)) N
  have h0_not : (0 : Fin (m + 1)) ∉ N := by simp [N, G.loopless.irrefl 0]
  have hB_card : B.card = 9 := by
    rw [card_insert_of_notMem h0_not, hdeg 0]
  let S (x : Fin (m + 1)) := (univ.filter (G.Adj x)) \ B
  have hS_le : ∀ x ∈ N, (S x).card ≤ 6 := by
    intro x hx
    obtain ⟨y, hyN, hxy⟩ := hnoniso x hx
    have hx0 : G.Adj x 0 := (mem_filter.mp hx).2.symm
    have h0_mem : (0 : Fin (m + 1)) ∈ (univ.filter (G.Adj x)) ∩ B :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hx0⟩, mem_insert_self 0 N⟩
    have hy_mem : y ∈ (univ.filter (G.Adj x)) ∩ B :=
      mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxy⟩, mem_insert_of_mem hyN⟩
    have h0y : (0 : Fin (m + 1)) ≠ y := fun h => h0_not (h ▸ hyN)
    have hinter : 2 ≤ ((univ.filter (G.Adj x)) ∩ B).card := by
      have hsub : ({0, y} : Finset (Fin (m + 1))) ⊆ (univ.filter (G.Adj x)) ∩ B := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc 2 = ({0, y} : Finset (Fin (m + 1))).card := (card_pair h0y).symm
        _ ≤ ((univ.filter (G.Adj x)) ∩ B).card := card_le_card hsub
    have hdiff := card_sdiff_add_card_inter (univ.filter (G.Adj x)) B
    rw [hdeg x] at hdiff
    dsimp only [S]
    omega
  have hcover : (univ : Finset (Fin (m + 1))) \ B ⊆ N.biUnion S := by
    intro z hz
    have hz_not : z ∉ B := (mem_sdiff.mp hz).2
    have hz0 : z ≠ 0 := fun h => hz_not (h ▸ mem_insert_self 0 N)
    have hna : ¬ G.Adj 0 z := fun h => hz_not (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, h⟩))
    obtain ⟨x, h0x, hzx⟩ := hdiam 0 z hz0.symm hna
    exact mem_biUnion.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, h0x⟩,
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzx.symm⟩, hz_not⟩⟩
  have hbi_le : (N.biUnion S).card ≤ 48 := by
    calc (N.biUnion S).card ≤ ∑ x ∈ N, (S x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ N, 6 := Finset.sum_le_sum hS_le
      _ = N.card * 6 := by simp
      _ = 48 := by rw [hdeg 0]
  have htot : ((univ : Finset (Fin (m + 1))) \ B).card + B.card = m + 1 := by
    have h := card_sdiff_add_card_inter (univ : Finset (Fin (m + 1))) B
    rw [univ_inter, card_univ, Fintype.card_fin] at h
    exact h
  have hle := (card_le_card hcover).trans hbi_le
  omega

end Helpers

theorem main : H1 → H2 → OMA.R_Erdos151_erdos_151_R3.H2 := by
  intro h1 h2 m G hdiam hcov hne10 hne11 hjump hdeg hguard hU
  have hjump_eq : Erdos151.H (m + 1) = Erdos151.H m + 1 := by
    have hle := H_succ_le m
    omega
  obtain ⟨U, hUne, hUprop⟩ := hU
  obtain ⟨v0, hv0U⟩ := hUne
  have hv0_8 : 8 ≤ ((U.filter (G.Adj v0)).filter fun x => ∃ y ∈ U.filter (G.Adj v0), G.Adj x y).card :=
    (hUprop v0 hv0U).1
  have hU_card : 9 ≤ U.card := by
    have hv0_not : v0 ∉ U.filter (G.Adj v0) := by simp [G.loopless.irrefl v0]
    have hsub : insert v0 (U.filter (G.Adj v0)) ⊆ U := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact hv0U
      · exact (mem_filter.mp hx').1
    have hN8 : 8 ≤ (U.filter (G.Adj v0)).card := hv0_8.trans (card_le_card (filter_subset _ _))
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hv0_not] at hle
    omega
  have h9 : 9 ≤ Erdos151.H (m + 1) := by
    have hN8 : 8 ≤ (U.filter (G.Adj v0)).card := hv0_8.trans (card_le_card (filter_subset _ _))
    have hsub : U.filter (G.Adj v0) ⊆ univ.filter (G.Adj v0) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    have hdeg_lt := hdeg v0
    have hle := card_le_card hsub
    omega
  by_cases hH9 : Erdos151.H (m + 1) = 9
  · have hHm8 : Erdos151.H m = 8 := by omega
    have h26 : 26 ≤ m := by
      by_contra hlt
      push Not at hlt
      have hle8 := H_le_eight_of_le_twenty_six (m := m + 1) (by omega)
      omega
    have hU_closed : ∀ v ∈ U, ∀ w, G.Adj v w → w ∈ U := by
      intro v hv w hvw
      have hN8 : 8 ≤ (U.filter (G.Adj v)).card :=
        (hUprop v hv).1.trans (card_le_card (filter_subset _ _))
      have hsub : U.filter (G.Adj v) ⊆ univ.filter (G.Adj v) :=
        fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
      have hlt : (univ.filter (G.Adj v)).card < 9 := hH9 ▸ hdeg v
      have heq : U.filter (G.Adj v) = univ.filter (G.Adj v) :=
        Finset.eq_of_subset_of_card_le hsub (by omega)
      have hw_mem : w ∈ U.filter (G.Adj v) := by
        rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hvw⟩
      exact (mem_filter.mp hw_mem).1
    have hU_univ : U = univ := by
      ext z
      simp only [mem_univ, iff_true]
      by_cases hzv0 : z = v0
      · exact hzv0 ▸ hv0U
      · by_cases hadj : G.Adj v0 z
        · exact hU_closed v0 hv0U z hadj
        · obtain ⟨w, hvw, hzw⟩ := hdiam v0 z (Ne.symm hzv0) hadj
          exact hU_closed w (hU_closed v0 hv0U w hvw) z hzw.symm
    have hdeg8 : ∀ v, (univ.filter (G.Adj v)).card = 8 := by
      intro v
      have hvU : v ∈ U := hU_univ ▸ mem_univ v
      have hN8 : 8 ≤ (U.filter (G.Adj v)).card :=
        (hUprop v hvU).1.trans (card_le_card (filter_subset _ _))
      rw [hU_univ] at hN8
      have hlt : (univ.filter (G.Adj v)).card < 9 := hH9 ▸ hdeg v
      omega
    have hlink_all : ∀ v : Fin (m + 1),
        let N := univ.filter (G.Adj v)
        (∀ x ∈ N, ∃ y ∈ N, G.Adj x y) ∧
        (2 ≤ ∑ x ∈ N, ((N.filter (G.Adj x)).card - 2)) ∧
        ∃ R : SimpleGraph (Fin (m + 1)), R ≤ G ∧ R.CliqueFree 3 ∧
          ¬ ∃ A ⊆ N, R.IsIndepSet (A : Set (Fin (m + 1))) ∧
            ∀ q : Finset (Fin (m + 1)), q.Nonempty →
              Maximal (fun t : Finset (Fin (m + 1)) =>
                t ⊆ N ∧ G.IsClique (t : Set (Fin (m + 1)))) q →
              (∃ x ∈ q, x ∈ A) ∨ ∃ x ∈ q, ∃ y ∈ q, R.Adj x y := by
      intro v
      have hvU : v ∈ U := hU_univ ▸ mem_univ v
      have hprop := hUprop v hvU
      rw [hU_univ] at hprop
      have hnoniso : ∀ x ∈ univ.filter (G.Adj v), ∃ y ∈ univ.filter (G.Adj v), G.Adj x y := by
        have hsub : (univ.filter (G.Adj v)).filter (fun x => ∃ y ∈ univ.filter (G.Adj v), G.Adj x y) ⊆
            univ.filter (G.Adj v) := filter_subset _ _
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hdeg8 v]; exact hprop.1)
        intro x hx
        rw [← heq] at hx
        exact (mem_filter.mp hx).2
      exact ⟨hnoniso, hprop.2.1, hprop.2.2⟩
    have h56 : m ≤ 56 := moore_bound_nonisolated_8reg G hdiam hdeg8 (hlink_all 0).1
    have hcov9 : ∀ (u v : Fin (m + 1)) (C : Finset (Fin (m + 1))),
        (∀ x y, G.Adj u x → ¬ G.Adj v x → G.Adj v y → ¬ G.Adj u y →
          G.Adj x y → x ∈ C ∨ y ∈ C) →
        (univ.filter (fun x => (G.Adj u x ∨ G.Adj v x) ∧ x ∉ C)).card < 9 := by
      intro u v C hC; exact hH9 ▸ hcov u v C hC
    have hguard9 : ∀ A B : Finset (Fin (m + 1)), B.Nonempty → A ⊆ B →
        (∀ t, G.IsBigMaximalClique t → (∃ x ∈ t, x ∈ A) → ∃ y ∈ t, y ∈ B \ A) →
        A.card + Erdos151.H (m + 1 - B.card) < 9 := by
      intro A B hB hAB hg; exact hH9 ▸ hguard A B hB hAB hg
    rw [hH9]
    exact h1 m G h26 h56 hH9 hHm8 hdiam hcov9 hdeg8 hguard9 hlink_all
  · have h12 : 12 ≤ Erdos151.H (m + 1) := by omega
    have h34 : 34 ≤ m := by
      by_contra hlt
      push Not at hlt
      have hle11 := H_le_eleven_of_le_thirty_four (m := m + 1) (by omega)
      omega
    exact h2 m G h34 h12 hjump_eq hdiam hcov hdeg hguard ⟨U, hU_card, hUprop⟩

end OMA.R_Erdos151_erdos_151_R3_H2_R1
