import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3

-- Proof of Arxiv.2607.06396.alon_tarsi_short_cycle_cover.R1.H2.R1.H1.R1.H2.R3.H2
-- Credit: @bigdegenenergy

/-!
Every bridgeless simple subcubic graph with at most 10 vertices of degree 3 has a Petersen colouring:
an edge map to the 15 edges of the Petersen graph, equal at every degree-2 vertex and injective onto a
star at every degree-3 vertex. Three Petersen edges that pairwise share an end form a star (the Petersen
graph has no triangle), so the star condition is the pairwise relation `PR`, and the degree-2 and triangle
eliminations for 3-edge-colourings apply with `PR` in place of `≠`. What remains is a triangle-free cubic
graph on at most 10 vertices; `check` searches all of them in the kernel.
-/

open Finset SimpleGraph

namespace OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H2

section PetersenBase

/-- Adjacency bitmasks of the line graph of the Petersen graph (edges `0..14`). -/
def prN (a b : ℕ) : Bool :=
  Nat.testBit ([114, 197, 394, 788, 553, 9233, 18435, 5126, 10252, 20504, 12448, 24896, 18048, 3360, 6720].getD a 0) b

/-- Two Petersen edges are distinct and share an end. -/
def PR (a b : Fin 15) : Prop := prN a.val b.val = true

instance (a b : Fin 15) : Decidable (PR a b) := inferInstanceAs (Decidable (_ = true))

lemma PR.symm {a b : Fin 15} (h : PR a b) : PR b a := by
  revert a b; decide +kernel

def n1 (k : Fin 15) : Fin 15 := ([4, 0, 1, 2, 0, 0, 0, 1, 2, 3, 5, 6, 7, 5, 6].getD k.val 0 : Fin 15)
def n2 (k : Fin 15) : Fin 15 := ([5, 6, 7, 8, 5, 4, 1, 2, 3, 4, 13, 14, 10, 10, 11].getD k.val 0 : Fin 15)

lemma pr_n (k : Fin 15) : PR k (n1 k) ∧ PR k (n2 k) ∧ PR (n1 k) (n2 k) := by
  revert k; decide +kernel

/-- Known neighbours of the index `i` in the edge list `E`. -/
def nb (E : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  E.filterMap (fun e => bif Nat.beq e.1 i then some e.2 else bif Nat.beq e.2 i then some e.1 else none)

lemma nb_eq (E : List (ℕ × ℕ)) (i : ℕ) : nb E i =
    E.filterMap (fun e => if e.1 = i then some e.2 else if e.2 = i then some e.1 else none) := by
  unfold nb
  have hb : ∀ a b : ℕ, Nat.beq a b = decide (a = b) := fun a b => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.beq_eq]
  simp only [hb, Bool.cond_decide]

def colGo : List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ) → List ℕ → Option (List ((ℕ × ℕ) × ℕ))
  | [], A, _ => some A
  | e :: es, A, cols => cols.findSome? (fun x =>
      if A.all (fun p => !(Nat.beq p.1.1 e.1 || Nat.beq p.1.1 e.2 || Nat.beq p.1.2 e.1 || Nat.beq p.1.2 e.2) || prN x p.2)
      then colGo es ((e, x) :: A) cols else none)

def look (C : List ((ℕ × ℕ) × ℕ)) (i j : ℕ) : Fin 15 :=
  match C.find? (fun p => (p.1.1 == i && p.1.2 == j) || (p.1.1 == j && p.1.2 == i)) with
  | some p => Fin.ofNat 15 p.2
  | none => 0

def leafC (n : ℕ) (E : List (ℕ × ℕ)) (C : List ((ℕ × ℕ) × ℕ)) : Bool :=
  (List.range n).all fun i => (nb E i).all fun j => (nb E i).all fun l =>
    j == l || prN (look C i j).val (look C i l).val

def leaf (n : ℕ) (E : List (ℕ × ℕ)) : Bool :=
  match colGo E.reverse [] [0, 4, 5] with
  | some C => leafC n E C
  | none => match colGo E.reverse [] [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] with
    | some C => leafC n E C
    | none => false

/-- Search over all triangle-free cubic graphs on `n` vertices, discovering vertices in order. -/
def check : ℕ → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, _, _, _, _ => false
  | t + 1, n, k, i0, lo, E =>
    match (List.range k).find? (fun i => Nat.ble (nb E i).length 2) with
    | some i => ((List.range k).all fun j => Nat.beq j i || (Nat.beq i i0 && Nat.ble (j + 1) lo) ||
          (nb E i).any (fun m => Nat.beq m j) ||
          Nat.ble 3 (nb E j).length ||
          (nb E i).any (fun m => (nb E j).any (fun l => Nat.beq l m)) ||
          check t n k i (j + 1) ((i, j) :: E)) &&
        (Nat.ble n k || check t n (k + 1) i (k + 1) ((i, k) :: E))
    | none => bif Nat.ble n k then leaf n E else check t n (k + 1) k 0 E

lemma look_symm (C : List ((ℕ × ℕ) × ℕ)) (i j : ℕ) : look C i j = look C j i := by
  unfold look
  have : (fun p : (ℕ × ℕ) × ℕ => (p.1.1 == i && p.1.2 == j) || (p.1.1 == j && p.1.2 == i)) =
      (fun p => (p.1.1 == j && p.1.2 == i) || (p.1.1 == i && p.1.2 == j)) := by
    funext p; exact Bool.or_comm _ _
  rw [this]

lemma mem_nb {E : List (ℕ × ℕ)} (hirr : ∀ e ∈ E, e.1 ≠ e.2) (i j : ℕ) :
    j ∈ nb E i ↔ (i, j) ∈ E ∨ (j, i) ∈ E := by
  rw [nb_eq, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    by_cases h1 : a = i
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      left; rw [← h, ← h1]; exact he
    · by_cases h2 : b = i
      · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h
        right; rw [← h, ← h2]; exact he
      · simp [h1, h2] at h
  · rintro (h | h)
    · exact ⟨_, h, by simp⟩
    · have : j ≠ i := hirr _ h
      exact ⟨_, h, by simp [this]⟩

lemma nb_cons (E : List (ℕ × ℕ)) (i j t : ℕ) :
    nb ((i, j) :: E) t = if i = t then j :: nb E t else if j = t then i :: nb E t else nb E t := by
  rw [nb_eq, nb_eq, List.filterMap_cons]
  by_cases h1 : i = t
  · simp [h1]
  · by_cases h2 : j = t <;> simp [h1, h2]

lemma nodup_cons {E : List (ℕ × ℕ)} (hirr : ∀ e ∈ E, e.1 ≠ e.2) (hnd : ∀ i, (nb E i).Nodup)
    {i j : ℕ} (hij : j ∉ nb E i) (t : ℕ) : (nb ((i, j) :: E) t).Nodup := by
  rw [nb_cons]
  split_ifs with h1 h2
  · subst h1; exact List.nodup_cons.mpr ⟨hij, hnd _⟩
  · subst h2
    refine List.nodup_cons.mpr ⟨fun h => hij ?_, hnd _⟩
    rw [mem_nb hirr] at h ⊢; exact h.symm
  · exact hnd t

variable {U : Type} [Fintype U] [DecidableEq U]

lemma surj_of_inj (k : ℕ) (f : ℕ → U) (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hk : Fintype.card U ≤ k) (y : U) : ∃ j < Fintype.card U, f j = y := by
  have hb : Function.Bijective (fun j : Fin (Fintype.card U) => f j.val) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => Fin.ext (hinj _ (by omega) _ (by omega) h), by simp⟩
  obtain ⟨j, hj⟩ := hb.2 y
  exact ⟨j.val, j.isLt, hj⟩

lemma full_nb (G : SimpleGraph U) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3)
    (k : ℕ) (E : List (ℕ × ℕ)) (f : ℕ → U) (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hadj : ∀ i, ∀ j ∈ nb E i, i < k ∧ j < k ∧ G.Adj (f i) (f j)) (hnd : ∀ i, (nb E i).Nodup)
    (j : ℕ) (h3 : 3 ≤ (nb E j).length) (y : U) (hy : G.Adj (f j) y) : ∃ m ∈ nb E j, f m = y := by
  have hsub : (nb E j).toFinset.image f ⊆ G.neighborFinset (f j) := by
    intro x hx
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
    exact (mem_neighborFinset G _ _).mpr (hadj j m (List.mem_toFinset.mp hm)).2.2
  have hcard : ((nb E j).toFinset.image f).card = (nb E j).length := by
    rw [card_image_of_injOn, List.toFinset_card_of_nodup (hnd j)]
    intro a ha b hb hab
    exact hinj a (hadj j a (List.mem_toFinset.mp ha)).2.1 b (hadj j b (List.mem_toFinset.mp hb)).2.1 hab
  have heq := eq_of_subset_of_card_le hsub (by
    rw [hcard, card_neighborFinset_eq_degree, hreg]; exact h3)
  have : y ∈ (nb E j).toFinset.image f := by rw [heq]; exact (mem_neighborFinset G _ _).mpr hy
  obtain ⟨m, hm, h⟩ := mem_image.mp this
  exact ⟨m, List.mem_toFinset.mp hm, h⟩

lemma leaf_sound (G : SimpleGraph U) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3)
    (k : ℕ) (E : List (ℕ × ℕ)) (f : ℕ → U) (hinj : ∀ i < k, ∀ j < k, f i = f j → i = j)
    (hadj : ∀ i, ∀ j ∈ nb E i, i < k ∧ j < k ∧ G.Adj (f i) (f j)) (hnd : ∀ i, (nb E i).Nodup)
    (hk : Fintype.card U ≤ k) (hfull : ∀ i < k, 3 ≤ (nb E i).length)
    (C : List ((ℕ × ℕ) × ℕ)) (hC : leafC (Fintype.card U) E C = true) :
    ∃ c : Sym2 U → Fin 15, ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w → PR (c s(v, u)) (c s(v, w)) := by
  choose g hg using surj_of_inj k f hinj hk
  have hgf : ∀ i < k, g (f i) = i := fun i hi =>
    hinj _ (lt_of_lt_of_le (hg (f i)).1 hk) _ hi (hg (f i)).2
  refine ⟨Sym2.lift ⟨fun x y => look C (g x) (g y), fun x y => look_symm C _ _⟩, ?_⟩
  intro v u w hvu hvw huw
  show prN (look C (g v) (g u)).val (look C (g v) (g w)).val = true
  have hgv := (hg v).1
  have hgvk := lt_of_lt_of_le hgv hk
  obtain ⟨a, ha, hau⟩ := full_nb G hreg k E f hinj hadj hnd (g v) (hfull _ hgvk) u
    (by rw [(hg v).2]; exact hvu)
  obtain ⟨b, hb, hbw⟩ := full_nb G hreg k E f hinj hadj hnd (g v) (hfull _ hgvk) w
    (by rw [(hg v).2]; exact hvw)
  have h1 : g u = a := by rw [← hau]; exact hgf a (hadj _ a ha).2.1
  have h2 : g w = b := by rw [← hbw]; exact hgf b (hadj _ b hb).2.1
  rw [h1, h2]
  unfold leafC at hC
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hC (g v)
    (List.mem_range.mpr hgv)) a ha) b hb
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (by rw [← hau, ← hbw, beq_iff_eq.mp h]) huw
  · exact h

lemma check_sound (G : SimpleGraph U) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c) :
    ∀ (t k i0 lo : ℕ) (E : List (ℕ × ℕ)) (f : ℕ → U), (∀ i < k, ∀ j < k, f i = f j → i = j) →
      (∀ e ∈ E, e.1 < k ∧ e.2 < k ∧ G.Adj (f e.1) (f e.2)) → (∀ i, (nb E i).Nodup) →
      (∀ j < lo, j < k → G.Adj (f i0) (f j) → j ∈ nb E i0) →
      check t (Fintype.card U) k i0 lo E = true →
      ∃ c : Sym2 U → Fin 15, ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w →
        PR (c s(v, u)) (c s(v, w)) := by
  intro t
  induction t with
  | zero => intro k i0 lo E f _ _ _ _ h; simp [check] at h
  | succ t ih =>
  intro k i0 lo E f hinj hE hnd hlo hch
  have hirr : ∀ e ∈ E, e.1 ≠ e.2 := fun e he h => (hE e he).2.2.ne (by rw [h])
  have hadj : ∀ i, ∀ j ∈ nb E i, i < k ∧ j < k ∧ G.Adj (f i) (f j) := by
    intro i j hj
    rcases (mem_nb hirr i j).mp hj with h | h
    · exact hE _ h
    · exact ⟨(hE _ h).2.1, (hE _ h).1, (hE _ h).2.2.symm⟩
  have hnew : ∀ y, (∀ j < k, f j ≠ y) →
      (∀ i < k + 1, ∀ j < k + 1, Function.update f k y i = Function.update f k y j → i = j) ∧
      (∀ e ∈ E, e.1 < k + 1 ∧ e.2 < k + 1 ∧
        G.Adj (Function.update f k y e.1) (Function.update f k y e.2)) := by
    intro y hy
    constructor
    · intro i hi j hj h
      by_cases h1 : i = k <;> by_cases h2 : j = k
      · rw [h1, h2]
      · rw [h1, Function.update_self, Function.update_of_ne h2] at h
        exact absurd h.symm (hy j (by omega))
      · rw [h2, Function.update_self, Function.update_of_ne h1] at h
        exact absurd h (hy i (by omega))
      · rw [Function.update_of_ne h1, Function.update_of_ne h2] at h
        exact hinj i (by omega) j (by omega) h
    · intro e he
      obtain ⟨h1, h2, h3⟩ := hE e he
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact ⟨by omega, by omega, h3⟩
  rw [check] at hch
  split at hch
  · rename_i i hfind
    have hik : i < k := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hlen : (nb E i).length < 3 := by
      have h : Nat.ble (nb E i).length 2 = true :=
        List.find?_some (p := fun i => Nat.ble (nb E i).length 2) hfind
      have := Nat.le_of_ble_eq_true h
      omega
    rw [Bool.and_eq_true] at hch
    obtain ⟨hall, hnw⟩ := hch
    obtain ⟨y, hy, hyn⟩ : ∃ y, G.Adj (f i) y ∧ ∀ m ∈ nb E i, f m ≠ y := by
      by_contra hno
      push Not at hno
      have hs : G.neighborFinset (f i) ⊆ (nb E i).toFinset.image f := by
        intro y hy
        obtain ⟨m, hm, h⟩ := hno y ((mem_neighborFinset G _ _).mp hy)
        exact mem_image.mpr ⟨m, List.mem_toFinset.mpr hm, h⟩
      have h1 := card_le_card hs
      rw [card_neighborFinset_eq_degree, hreg] at h1
      have h2 : ((nb E i).toFinset.image f).card ≤ (nb E i).length :=
        card_image_le.trans (List.toFinset_card_le _)
      omega
    by_cases hdis : ∃ j, j < k ∧ G.Adj (f i) (f j) ∧ j ∉ nb E i
    · classical
      obtain ⟨hjk, hy, hji⟩ := Nat.find_spec hdis
      have hmin := fun m => Nat.find_min (m := m) hdis
      set j := Nat.find hdis
      have h := List.all_eq_true.mp hall j (List.mem_range.mpr hjk)
      simp only [Bool.or_eq_true] at h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact absurd (by rw [Nat.eq_of_beq_eq_true h]) hy.ne
      · rw [Bool.and_eq_true] at h
        have h1 := Nat.eq_of_beq_eq_true h.1
        have h2 := Nat.le_of_ble_eq_true h.2
        subst h1
        exact absurd (hlo j (by omega) hjk hy) hji
      · obtain ⟨m, hm, h⟩ := List.any_eq_true.mp h
        exact absurd (Nat.eq_of_beq_eq_true h ▸ hm) hji
      · exfalso
        obtain ⟨m, hm, hmi⟩ := full_nb G hreg k E f hinj hadj hnd j (Nat.le_of_ble_eq_true h) (f i) hy.symm
        have : m = i := hinj m (hadj j m hm).2.1 i hik hmi
        subst this
        exact hji ((mem_nb hirr _ _).mpr ((mem_nb hirr _ _).mp hm).symm)
      · exfalso
        obtain ⟨m, hm, hmj⟩ := List.any_eq_true.mp h
        obtain ⟨l, hl, hlm⟩ := List.any_eq_true.mp hmj
        have hmj' : m ∈ nb E j := Nat.eq_of_beq_eq_true hlm ▸ hl
        exact htf _ _ _ (hadj i m hm).2.2 (hadj j m hmj').2.2.symm hy
      · refine ih k i (j + 1) _ f hinj ?_ (nodup_cons hirr hnd hji) ?_ h
        swap
        · intro m hm hmk ha
          rw [nb_cons, if_pos rfl, List.mem_cons]
          by_cases hmj : m = j
          · exact Or.inl hmj
          · right
            by_contra hno
            exact hmin m (by omega) ⟨hmk, ha, hno⟩
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨hik, hjk, hy⟩
        · exact hE e he
    · push Not at hdis
      have hknown := hdis
      replace hdis : ∀ j < k, f j ≠ y := by
        intro j hj h
        exact hyn j (hknown j hj (h ▸ hy)) h
      rw [Bool.or_eq_true] at hnw
      rcases hnw with h | h
      · obtain ⟨j, hj, hjy⟩ := surj_of_inj k f hinj (Nat.le_of_ble_eq_true h) y
        exact absurd hjy (hdis j (lt_of_lt_of_le hj (Nat.le_of_ble_eq_true h)))
      · obtain ⟨a1, a2⟩ := hnew y hdis
        have hki : k ∉ nb E i := fun hm => by have := (hadj i k hm).2.1; omega
        refine ih (k + 1) i (k + 1) _ _ a1 ?_ (nodup_cons hirr hnd hki) ?_ h
        swap
        · intro m hm _ ha
          rw [nb_cons, if_pos rfl, List.mem_cons]
          by_cases hmk : m = k
          · exact Or.inl hmk
          · right
            rw [Function.update_of_ne (by omega), Function.update_of_ne hmk] at ha
            exact hknown m (by omega) ha
        intro e he
        rcases List.mem_cons.mp he with rfl | he
        · refine ⟨by show i < k + 1; omega, by show k < k + 1; omega, ?_⟩
          show G.Adj (Function.update f k y i) (Function.update f k y k)
          rw [Function.update_self, Function.update_of_ne (by omega)]; exact hy
        · exact a2 e he
  · rename_i hfind
    have hfull : ∀ i < k, 3 ≤ (nb E i).length := by
      intro i hi
      have := List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)
      by_contra hlt
      exact this (Nat.ble_eq_true_of_le (by omega))
    by_cases hkn : ¬ Fintype.card U ≤ k
    · have hbl : Nat.ble (Fintype.card U) k = false := by
        rw [Bool.eq_false_iff]; exact fun h => hkn (Nat.le_of_ble_eq_true h)
      rw [hbl, cond_false] at hch
      obtain ⟨y, hy⟩ : ∃ y, ∀ j < k, f j ≠ y := by
        by_contra hno
        push Not at hno
        have hs : (Finset.univ : Finset U) ⊆ (Finset.range k).image f := by
          intro y _
          obtain ⟨j, hj, h⟩ := hno y
          exact mem_image.mpr ⟨j, Finset.mem_range.mpr hj, h⟩
        have h1 := (card_le_card hs).trans card_image_le
        rw [card_univ, card_range] at h1
        omega
      obtain ⟨a1, a2⟩ := hnew y hy
      exact ih (k + 1) k 0 E _ a1 a2 hnd (by intro j hj; omega) hch
    · rw [Nat.ble_eq_true_of_le (not_not.mp hkn), cond_true] at hch
      unfold leaf at hch
      split at hch
      · exact leaf_sound G hreg k E f hinj hadj hnd (by omega) hfull _ hch
      · split at hch
        · exact leaf_sound G hreg k E f hinj hadj hnd (by omega) hfull _ hch
        · simp at hch

lemma check_small : ∀ n ∈ [0, 2, 4, 6, 8], check 27 n 0 0 0 [] = true := by decide +kernel

lemma check_ten : check 27 10 0 0 0 [] = true := by decide +kernel

lemma check_all (n : ℕ) (hn : n ∈ [0, 2, 4, 6, 8, 10]) : check 27 n 0 0 0 [] = true := by
  by_cases h : n = 10
  · rw [h]; exact check_ten
  · exact check_small n (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hn ⊢; omega)

/-- Every triangle-free cubic graph on at most ten vertices has a Petersen colouring. -/
lemma color_tf_cubic (G : SimpleGraph U) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3)
    (htf : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj a c)
    (hcard : Fintype.card U ∈ [0, 2, 4, 6, 8, 10]) :
    ∃ c : Sym2 U → Fin 15, ∀ v u w, G.Adj v u → G.Adj v w → u ≠ w →
      PR (c s(v, u)) (c s(v, w)) := by
  by_cases hne : Nonempty U
  · obtain ⟨u⟩ := hne
    refine check_sound G hreg htf 27 0 0 0 [] (fun _ => u) ?_ ?_ ?_ ?_ (check_all _ hcard)
    · intro i hi; omega
    · intro e he; simp at he
    · intro i; simp [nb]
    · intro j hj; omega
  · exact ⟨fun _ => 0, fun v => absurd ⟨v⟩ hne⟩

end PetersenBase

section CutTools

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Number of darts leaving `S`. -/
def cut (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (Finset.univ.filter (fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S)).card

lemma cut_ne_one (G : SimpleGraph V) [DecidableRel G.Adj] (hb : G.IsBridgeless) (S : Finset V) :
    cut G S ≠ 1 := by
  intro h
  obtain ⟨d, hd⟩ := card_eq_one.mp h
  have hdm : d ∈ Finset.univ.filter (fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S) := by rw [hd]; simp
  obtain ⟨hdS, hdS'⟩ := (mem_filter.mp hdm).2
  have hnb := hb s(d.fst, d.snd) d.adj
  rw [isBridge_iff, not_not] at hnb
  obtain ⟨p⟩ := hnb
  obtain ⟨d', _, h1, h2⟩ := p.exists_boundary_dart (S : Set V) hdS hdS'
  have hadj := d'.adj
  rw [deleteEdges_adj] at hadj
  let d'' : G.Dart := ⟨d'.toProd, hadj.1⟩
  have hmem : d'' ∈ Finset.univ.filter (fun d : G.Dart => d.fst ∈ S ∧ d.snd ∉ S) :=
    mem_filter.mpr ⟨mem_univ _, h1, h2⟩
  rw [hd, mem_singleton] at hmem
  apply hadj.2
  have e1 : d'.fst = d.fst := congrArg (fun d : SimpleGraph.Dart _ => d.fst) hmem
  have e2 : d'.snd = d.snd := congrArg (fun d : SimpleGraph.Dart _ => d.snd) hmem
  show s(d'.toProd.1, d'.toProd.2) ∈ _
  change s(d'.fst, d'.snd) ∈ _
  rw [e1, e2]; rfl

lemma bridgeless_of_cut (G : SimpleGraph V) [DecidableRel G.Adj] (h : ∀ S, cut G S ≠ 1) :
    G.IsBridgeless := by
  intro e he hbr
  induction e using Sym2.ind with
  | _ a b =>
  rw [isBridge_iff] at hbr
  rw [mem_edgeSet] at he
  apply h (Finset.univ.filter (fun z => (G.deleteEdges {s(a, b)}).Reachable a z))
  apply card_eq_one.mpr
  refine ⟨⟨(a, b), he⟩, ?_⟩
  ext d
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hde : s(d.fst, d.snd) = s(a, b)
    · rcases Sym2.eq_iff.mp hde with ⟨x, y⟩ | ⟨x, y⟩
      · apply Dart.ext; exact Prod.ext x y
      · exfalso; rw [x] at h1; exact hbr h1
    · exfalso; apply h2
      exact h1.trans (Adj.reachable (by rw [deleteEdges_adj]; exact ⟨d.adj, by simpa using hde⟩))
  · rintro rfl
    exact ⟨Reachable.refl _, hbr⟩

lemma degree_ne_one (G : SimpleGraph V) [DecidableRel G.Adj] (hb : G.IsBridgeless) (v : V) :
    G.degree v ≠ 1 :=
  OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3.degree_ne_one_of_isBridgeless
    G hb v

lemma cut_eq_sum_edges (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cut G S = (G.edgeFinset.filter (fun e => ∃ a ∈ S, ∃ b ∉ S, e = s(a, b))).card := by
  unfold cut
  apply card_bij (fun d _ => s(d.fst, d.snd))
  · intro d hd
    simp only [mem_filter, mem_univ, true_and] at hd ⊢
    exact ⟨mem_edgeFinset.mpr d.adj, d.fst, hd.1, d.snd, hd.2, rfl⟩
  · intro d1 hd1 d2 hd2 hEq
    simp only [mem_filter, mem_univ, true_and] at hd1 hd2
    rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply Dart.ext; exact Prod.ext h1 h2
    · exfalso; exact hd2.2 (h1 ▸ hd1.1)
  · intro e he
    simp only [mem_filter, mem_edgeFinset] at he
    obtain ⟨hadj, a, ha, b, hb, rfl⟩ := he
    exact ⟨⟨(a, b), hadj⟩, mem_filter.mpr ⟨mem_univ _, ha, hb⟩, rfl⟩

/-- A valid 3-coloring of edges: equal at degree-2 vertices, pairwise distinct at degree-3 vertices. -/
def ValidColoring (G : SimpleGraph V) [DecidableRel G.Adj] (c : Sym2 V → Fin 15) : Prop :=
  (∀ v, G.degree v = 2 → ∀ u w, G.Adj v u → G.Adj v w → c s(v, u) = c s(v, w)) ∧
  (∀ v, G.degree v = 3 → ∀ u w, G.Adj v u → G.Adj v w → u ≠ w → PR (c s(v, u)) (c s(v, w)))

lemma pr_star : ∀ a b c : Fin 15, PR a b → PR a c → PR b c → ∃ w : Fin 10,
    (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
      {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] :
      Fin 10 → Finset (Fin 15)) w = {a, b, c} := by
  decide +kernel

lemma PR.ne {a b : Fin 15} (h : PR a b) : a ≠ b := by
  revert a b; decide +kernel

/-- A Petersen colouring pulls even edge sets of the Petersen graph back to even edge sets. -/
lemma pullback_of_validColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3)
    (c : Sym2 V → Fin 15) (hc : ValidColoring G c) (K : Finset (Fin 15))
    (hK : ∀ w, Even (K ∩
      (![{0, 4, 5}, {0, 1, 6}, {1, 2, 7}, {2, 3, 8}, {3, 4, 9},
        {5, 10, 13}, {6, 11, 14}, {7, 10, 12}, {8, 11, 13}, {9, 12, 14}] :
        Fin 10 → Finset (Fin 15)) w).card) (v : V) :
    Even ((G.edgeFinset.filter (fun e => c e ∈ K)).filter (v ∈ ·)).card := by
  have hdeg_le := hsub v
  have hdeg_ne1 := degree_ne_one G hb v
  have himg : (G.edgeFinset.filter (fun e => c e ∈ K)).filter (v ∈ ·) =
      ((G.neighborFinset v).filter (fun u => c s(v, u) ∈ K)).image (fun u => s(v, u)) := by
    ext e
    simp only [mem_filter, mem_image, mem_edgeFinset, mem_neighborFinset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp h3
      exact ⟨u, ⟨h1, h2⟩, rfl⟩
    · rintro ⟨u, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, by simp⟩
  rw [himg, card_image_of_injective _ (fun a b h => Sym2.congr_right.mp h)]
  by_cases h0 : G.degree v = 0
  · have hne : G.neighborFinset v = ∅ := by
      rw [← card_eq_zero, card_neighborFinset_eq_degree, h0]
    simp [hne]
  by_cases h2 : G.degree v = 2
  · have h2' := h2
    rw [← card_neighborFinset_eq_degree] at h2
    have hconst : ∀ u ∈ G.neighborFinset v, ∀ w ∈ G.neighborFinset v, c s(v, u) = c s(v, w) :=
      fun u hu w hw => hc.1 v h2' u w ((mem_neighborFinset G v u).mp hu)
        ((mem_neighborFinset G v w).mp hw)
    by_cases hex : ∃ u ∈ G.neighborFinset v, c s(v, u) ∈ K
    · obtain ⟨u, hu, huK⟩ := hex
      rw [filter_true_of_mem (fun w hw => by rw [hconst w hw u hu]; exact huK), h2]
      exact ⟨1, rfl⟩
    · rw [filter_false_of_mem (fun w hw h => hex ⟨w, hw, h⟩)]; simp
  · have h3 : G.degree v = 3 := by omega
    have h3' := h3
    rw [← card_neighborFinset_eq_degree] at h3
    obtain ⟨x, y, z, hxy, hxz, hyz, hN⟩ := card_eq_three.mp h3
    have hx : G.Adj v x := (mem_neighborFinset G v x).mp (by rw [hN]; simp)
    have hy : G.Adj v y := (mem_neighborFinset G v y).mp (by rw [hN]; simp)
    have hz : G.Adj v z := (mem_neighborFinset G v z).mp (by rw [hN]; simp)
    obtain ⟨w, hw⟩ := pr_star _ _ _ (hc.2 v h3' x y hx hy hxy) (hc.2 v h3' x z hx hz hxz)
      (hc.2 v h3' y z hy hz hyz)
    have hKw := hK w
    rw [hw] at hKw
    have himg2 : ((G.neighborFinset v).filter (fun u => c s(v, u) ∈ K)).image (fun u => c s(v, u)) =
        K ∩ {c s(v, x), c s(v, y), c s(v, z)} := by
      rw [hN]; ext t
      simp only [mem_image, mem_filter, mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨u, ⟨rfl | rfl | rfl, hu⟩, rfl⟩ <;> exact ⟨hu, by simp⟩
      · rintro ⟨ht, rfl | rfl | rfl⟩
        · exact ⟨x, ⟨by simp, ht⟩, rfl⟩
        · exact ⟨y, ⟨by simp, ht⟩, rfl⟩
        · exact ⟨z, ⟨by simp, ht⟩, rfl⟩
    rw [← himg2, card_image_of_injOn] at hKw
    · exact hKw
    · intro a ha b hb' hab
      by_contra hne
      exact (hc.2 v h3' a b ((mem_neighborFinset G v a).mp (mem_filter.mp ha).1)
        ((mem_neighborFinset G v b).mp (mem_filter.mp hb').1) hne).ne hab

/-- Helper: count of degree-3 vertices. -/
def deg3Card (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter (fun v => G.degree v = 3)).card

/-- Helper: extract 2 neighbors of a degree-2 vertex. -/
lemma exists_two_nbrs (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = 2) :
    ∃ u w, u ≠ w ∧ G.neighborFinset v = {u, w} := by
  rw [← card_neighborFinset_eq_degree] at hv
  exact card_eq_two.mp hv

/-- Helper: extract 3 neighbors of a degree-3 vertex. -/
lemma exists_three_nbrs (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hv : G.degree v = 3) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborFinset v = {a, b, c} := by
  rw [← card_neighborFinset_eq_degree] at hv
  exact card_eq_three.mp hv

/-- Helper: for a vertex of degree 3 with two known distinct neighbors, extract the third. -/
lemma exists_third_nbr (G : SimpleGraph V) [DecidableRel G.Adj] {v a b : V}
    (hv : G.degree v = 3) (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ c, c ≠ a ∧ c ≠ b ∧ G.neighborFinset v = {a, b, c} := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact (mem_neighborFinset G v _).mpr (by assumption)
  have hcard : ((G.neighborFinset v) \ {a, b}).card = 1 := by
    rw [card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hv, card_pair hab]
  obtain ⟨c, hc⟩ := card_eq_one.mp hcard
  have hc_mem : c ∈ (G.neighborFinset v) \ {a, b} := by rw [hc]; simp
  rw [mem_sdiff, mem_insert, mem_singleton, not_or] at hc_mem
  refine ⟨c, hc_mem.2.1, hc_mem.2.2, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxab : x ∈ ({a, b} : Finset V)
    · simp only [mem_insert, mem_singleton] at hxab ⊢; tauto
    · have : x ∈ (G.neighborFinset v) \ {a, b} := mem_sdiff.mpr ⟨hx, hxab⟩
      rw [hc, mem_singleton] at this
      simp [this]
  · intro hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (mem_neighborFinset G v _).mpr ha
    · exact (mem_neighborFinset G v _).mpr hb
    · exact hc_mem.1

private lemma equal2_colors (c : Sym2 V → Fin 15) {x a b : V} {k : Fin 15}
    (ha : c s(x, a) = k) (hb : c s(x, b) = k)
    {y z : V} (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    c s(x, y) = c s(x, z) := by
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> simp [ha, hb]

private lemma distinct3_colors (c : Sym2 V → Fin 15) {x a b d : V}
    {k1 k2 k3 : Fin 15} (h12 : PR k1 k2) (h13 : PR k1 k3) (h23 : PR k2 k3)
    (ha : c s(x, a) = k1) (hb : c s(x, b) = k2) (hd : c s(x, d) = k3)
    {y z : V} (hy : y = a ∨ y = b ∨ y = d) (hz : z = a ∨ z = b ∨ z = d) (hyz : y ≠ z) :
    PR (c s(x, y)) (c s(x, z)) := by
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl
  · exact absurd rfl hyz
  · rw [ha, hb]; exact h12
  · rw [ha, hd]; exact h13
  · rw [hb, ha]; exact h12.symm
  · exact absurd rfl hyz
  · rw [hb, hd]; exact h23
  · rw [hd, ha]; exact h13.symm
  · rw [hd, hb]; exact h23.symm
  · exact absurd rfl hyz

end CutTools

section Induction

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Deleting an isolated closed component preserves bridgelessness, subcubicity, and reduces edges. -/
lemma delete_closed_component (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3)
    (C : Finset V) (hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C) :
    let E_C : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ x ∈ C, x ∈ e)
    let G' := G.deleteEdges (E_C : Set (Sym2 V))
    G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
    (∀ v ∈ C, G'.degree v = 0) ∧ (∀ v ∉ C, G'.degree v = G.degree v) ∧
    G'.edgeFinset.card + E_C.card = G.edgeFinset.card := by
  classical
  intro E_C G'
  have hsubE : E_C ⊆ G.edgeFinset := filter_subset _ _
  have hE' : G'.edgeFinset = G.edgeFinset \ E_C := by
    convert edgeFinset_deleteEdges (G := G) E_C
  have hEC_mem : ∀ u v, G.Adj u v → (s(u, v) ∈ E_C ↔ u ∈ C) := by
    intro u v huv
    simp only [E_C, mem_filter, mem_edgeFinset, Sym2.mem_iff]
    constructor
    · rintro ⟨_, x, hxC, rfl | rfl⟩
      · exact hxC
      · exact hclosed x hxC u huv.symm
    · intro huC
      exact ⟨huv, u, huC, Or.inl rfl⟩
  have hdeg_in : ∀ v ∈ C, G'.degree v = 0 := by
    intro v hv
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro w hw
    rw [mem_neighborFinset] at hw
    simp only [G', deleteEdges_adj] at hw
    exact hw.2 ((hEC_mem v w hw.1).mpr hv)
  have hdeg_out : ∀ v ∉ C, G'.degree v = G.degree v := by
    intro v hv
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1; ext w
    simp only [G', mem_neighborFinset, deleteEdges_adj]
    constructor
    · exact fun h => h.1
    · intro hvw
      exact ⟨hvw, fun h => hv ((hEC_mem v w hvw).mp h)⟩
  have hb' : G'.IsBridgeless := by
    apply bridgeless_of_cut
    intro S
    have hcut_eq : cut G' S = cut G (S \ C) := by
      rw [cut_eq_sum_edges, cut_eq_sum_edges]
      congr 1; ext e
      induction e using Sym2.ind with
      | _ a b =>
      simp only [mem_filter, hE', mem_sdiff, mem_edgeFinset]
      constructor
      · rintro ⟨⟨hab, hna⟩, u, huS, v, hvS, hEq⟩
        have haC : a ∉ C := fun h => hna ((hEC_mem a b hab).mpr h)
        have hbC : b ∉ C := fun h => haC (hclosed b h a hab.symm)
        have huC : u ∉ C := by
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
        exact ⟨hab, u, ⟨huS, huC⟩, v, fun h => hvS h.1, hEq⟩
      · rintro ⟨hab, u, ⟨huS, huC⟩, v, hvSC, hEq⟩
        have huv : G.Adj u v := by
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hab
          · exact hab.symm
        have hvC : v ∉ C := fun h => huC (hclosed v h u huv.symm)
        have hvS : v ∉ S := fun h => hvSC ⟨h, hvC⟩
        have hna : s(a, b) ∉ E_C := by
          intro h
          have haC := (hEC_mem a b hab).mp h
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact huC haC
          · exact hvC haC
        exact ⟨⟨hab, hna⟩, u, huS, v, hvS, hEq⟩
    rw [hcut_eq]
    exact cut_ne_one G hb (S \ C)
  refine ⟨hb', ?_, hdeg_in, hdeg_out, ?_⟩
  · intro v
    by_cases hv : v ∈ C
    · rw [hdeg_in v hv]; omega
    · rw [hdeg_out v hv]; exact hsub v
  · rw [hE', card_sdiff_of_subset hsubE]
    have := card_le_card hsubE
    omega

/-- Contracting a gadget `K` to a representative vertex `z ∈ K` with external endpoints `Q`. -/
def contractGraph (G : SimpleGraph V) (K Q : Finset V) (z : V)
    (hdisj : Disjoint K Q) (hz : z ∈ K) : SimpleGraph V where
  Adj a b := (G.Adj a b ∧ a ∉ K ∧ b ∉ K) ∨ (a = z ∧ b ∈ Q) ∨ (b = z ∧ a ∈ Q)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, h3⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact Or.inl ⟨h1.symm, h3, h2⟩
    · exact Or.inr (Or.inr ⟨rfl, h2⟩)
    · exact Or.inr (Or.inl ⟨rfl, h2⟩)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨h1, _, _⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
    · exact G.irrefl h1
    · exact Finset.disjoint_left.mp hdisj hz h2
    · exact Finset.disjoint_left.mp hdisj hz h2⟩

/-- Properties of `contractGraph`: bridgeless, degrees, strict edge drop, `deg3Card` bound, and
color lifting. -/
lemma contractGraph_props (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3)
    (K Q : Finset V) (z : V) (partner : V → V)
    (hdisj : Disjoint K Q) (hz : z ∈ K)
    (hpartK : ∀ q ∈ Q, partner q ∈ K)
    (hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b)
    (hQle3 : Q.card ≤ 3)
    (hQ3 : Q.card = 3 → ∃ x ∈ K, G.degree x = 3)
    (hdrop : Q.card < ∑ x ∈ K, G.degree x) :
    let G' := contractGraph G K Q z hdisj hz
    letI : DecidableRel G'.Adj := Classical.decRel _
    G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
    G'.degree z = Q.card ∧ (∀ x ∈ K, x ≠ z → G'.degree x = 0) ∧
    (∀ x ∉ K, G'.degree x = G.degree x) ∧
    G'.edgeFinset.card < G.edgeFinset.card ∧ deg3Card G' ≤ deg3Card G := by
  classical
  intro G'
  have hzQ : z ∉ Q := Finset.disjoint_left.mp hdisj hz
  have hQnotK : ∀ q ∈ Q, q ∉ K := fun q hq hK => Finset.disjoint_left.mp hdisj hK hq
  -- Exact cut equality: cut G' S = cut G S'
  have hb' : G'.IsBridgeless := by
    apply bridgeless_of_cut
    intro S
    let S' : Finset V := Finset.univ.filter (fun x => if x ∈ K then z ∈ S else x ∈ S)
    have hmemS' : ∀ x, x ∈ S' ↔ (if x ∈ K then z ∈ S else x ∈ S) := by
      intro x; simp only [S', mem_filter, mem_univ, true_and]
    have hcut_eq : cut G' S = cut G S' := by
      rw [cut_eq_sum_edges, cut_eq_sum_edges]
      let f : Sym2 V → Sym2 V :=
        Sym2.lift ⟨fun a b =>
          if a = z ∧ b ∈ Q then s(partner b, b)
          else if b = z ∧ a ∈ Q then s(partner a, a)
          else s(a, b),
          by intro a b; dsimp only
             by_cases h1 : a = z ∧ b ∈ Q <;> by_cases h2 : b = z ∧ a ∈ Q
             · exfalso; exact hzQ (h1.1 ▸ h2.2)
             · rw [if_pos h1, if_neg h2, if_pos h1]
             · rw [if_neg h1, if_pos h2, if_pos h2]
             · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1, Sym2.eq_swap]⟩
      have hf_out : ∀ a b, a ∉ K → b ∉ K → f s(a, b) = s(a, b) := by
        intro a b ha hb
        have h1 : ¬ (a = z ∧ b ∈ Q) := fun h => ha (h.1 ▸ hz)
        have h2 : ¬ (b = z ∧ a ∈ Q) := fun h => hb (h.1 ▸ hz)
        simp [f, h1, h2]
      have hf_zq : ∀ q ∈ Q, f s(z, q) = s(partner q, q) := by
        intro q hq; simp [f, hq]
      apply card_bij (fun e _ => f e)
      · intro e he
        rw [mem_filter, mem_edgeFinset] at he ⊢
        obtain ⟨hadj, a, haS, b, hbS, rfl⟩ := he
        rcases hadj with ⟨hab, haK, hbK⟩ | ⟨rfl, hbQ⟩ | ⟨rfl, haQ⟩
        · rw [hf_out a b haK hbK]
          exact ⟨hab, a, (hmemS' a).mpr (by simp [haK, haS]), b,
            fun h => hbS (by simpa [hbK] using (hmemS' b).mp h), rfl⟩
        · rw [hf_zq b hbQ]
          have hpbK : partner b ∈ K := hpartK b hbQ
          have hbnotK : b ∉ K := hQnotK b hbQ
          have hadjG : G.Adj (partner b) b := (hbdry (partner b) hpbK b hbnotK).mpr ⟨hbQ, rfl⟩
          exact ⟨hadjG, partner b, (hmemS' _).mpr (by simp [hpbK, haS]), b,
            fun h => hbS (by simpa [hbnotK] using (hmemS' b).mp h), rfl⟩
        · rw [Sym2.eq_swap, hf_zq a haQ]
          have hpaK : partner a ∈ K := hpartK a haQ
          have hanotK : a ∉ K := hQnotK a haQ
          have hadjG : G.Adj (partner a) a := (hbdry (partner a) hpaK a hanotK).mpr ⟨haQ, rfl⟩
          exact ⟨hadjG, a, (hmemS' a).mpr (by simp [hanotK, haS]), partner a,
            fun h => hbS (by simpa [hpaK] using (hmemS' _).mp h), Sym2.eq_swap⟩
      · intro e1 he1 e2 he2 hEq
        rw [mem_filter, mem_edgeFinset] at he1 he2
        induction e1 using Sym2.ind with | _ a1 b1 =>
        induction e2 using Sym2.ind with | _ a2 b2 =>
        rcases he1.1 with ⟨_, ha1, hb1⟩ | ⟨rfl, hb1⟩ | ⟨rfl, ha1⟩ <;>
        rcases he2.1 with ⟨_, ha2, hb2⟩ | ⟨rfl, hb2⟩ | ⟨rfl, ha2⟩
        · rw [hf_out a1 b1 ha1 hb1, hf_out a2 b2 ha2 hb2] at hEq; exact hEq
        · rw [hf_out a1 b1 ha1 hb1, hf_zq b2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd (hpartK b2 hb2) ha1
          · exact absurd (hpartK b2 hb2) hb1
        · rw [hf_out a1 b1 ha1 hb1, Sym2.eq_swap (a := a2), hf_zq a2 ha2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨rfl, _⟩ | ⟨_, rfl⟩
          · exact absurd (hpartK a2 ha2) ha1
          · exact absurd (hpartK a2 ha2) hb1
        · rw [hf_zq b1 hb1, hf_out a2 b2 ha2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd (h ▸ hpartK b1 hb1) ha2
          · exact absurd (h ▸ hpartK b1 hb1) hb2
        · rw [hf_zq b1 hb1, hf_zq b2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h, _⟩
          · rfl
          · exact absurd (h ▸ hpartK b1 hb1) (hQnotK b2 hb2)
        · rw [hf_zq b1 hb1, Sym2.eq_swap (a := a2), hf_zq a2 ha2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact Sym2.eq_swap
          · exact absurd (h ▸ hpartK b1 hb1) (hQnotK a2 ha2)
        · rw [Sym2.eq_swap (a := a1), hf_zq a1 ha1, hf_out a2 b2 ha2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd (h ▸ hpartK a1 ha1) ha2
          · exact absurd (h ▸ hpartK a1 ha1) hb2
        · rw [Sym2.eq_swap (a := a1), hf_zq a1 ha1, hf_zq b2 hb2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h, _⟩
          · exact Sym2.eq_swap
          · exact absurd (h ▸ hpartK a1 ha1) (hQnotK b2 hb2)
        · rw [Sym2.eq_swap (a := a1), hf_zq a1 ha1, Sym2.eq_swap (a := a2), hf_zq a2 ha2] at hEq
          rcases Sym2.eq_iff.mp hEq with ⟨_, rfl⟩ | ⟨h, _⟩
          · rfl
          · exact absurd (h ▸ hpartK a1 ha1) (hQnotK a2 ha2)
      · intro e he
        rw [mem_filter, mem_edgeFinset] at he
        obtain ⟨hadj, a, haS', b, hbS', rfl⟩ := he
        by_cases haK : a ∈ K
        · by_cases hbK : b ∈ K
          · exfalso
            have h1 : z ∈ S := by simpa [haK] using (hmemS' a).mp haS'
            exact hbS' ((hmemS' b).mpr (by simp [hbK, h1]))
          · obtain ⟨hbQ, rfl⟩ := (hbdry a haK b hbK).mp hadj
            have hzS : z ∈ S := by simpa [haK] using (hmemS' _).mp haS'
            have hbS : b ∉ S := fun h => hbS' ((hmemS' b).mpr (by simp [hbK, h]))
            refine ⟨s(z, b), mem_filter.mpr ⟨mem_edgeFinset.mpr (Or.inr (Or.inl ⟨rfl, hbQ⟩)),
              z, hzS, b, hbS, rfl⟩, hf_zq b hbQ⟩
        · by_cases hbK : b ∈ K
          · obtain ⟨haQ, rfl⟩ := (hbdry b hbK a haK).mp hadj.symm
            have haS : a ∈ S := by simpa [haK] using (hmemS' a).mp haS'
            have hzS : z ∉ S := fun h => hbS' ((hmemS' _).mpr (by simp [hbK, h]))
            refine ⟨s(a, z), mem_filter.mpr ⟨mem_edgeFinset.mpr (Or.inr (Or.inr ⟨rfl, haQ⟩)),
              a, haS, z, hzS, rfl⟩, by rw [Sym2.eq_swap, hf_zq a haQ, Sym2.eq_swap]⟩
          · have haS : a ∈ S := by simpa [haK] using (hmemS' a).mp haS'
            have hbS : b ∉ S := fun h => hbS' ((hmemS' b).mpr (by simp [hbK, h]))
            refine ⟨s(a, b), mem_filter.mpr ⟨mem_edgeFinset.mpr (Or.inl ⟨hadj, haK, hbK⟩),
              a, haS, b, hbS, rfl⟩, hf_out a b haK hbK⟩
    rw [hcut_eq]; exact cut_ne_one G hb S'
  -- Degrees
  have hdeg_z : G'.degree z = Q.card := by
    rw [← card_neighborFinset_eq_degree]
    have hNz : G'.neighborFinset z = Q := by
      ext b; rw [mem_neighborFinset]
      constructor
      · rintro (⟨_, hzK, _⟩ | ⟨_, hbQ⟩ | ⟨rfl, hzQ'⟩)
        · exact absurd hz hzK
        · exact hbQ
        · exact absurd hzQ' hzQ
      · intro hbQ; exact Or.inr (Or.inl ⟨rfl, hbQ⟩)
    rw [hNz]
  have hdeg_K0 : ∀ x ∈ K, x ≠ z → G'.degree x = 0 := by
    intro x hxK hxz
    rw [← card_neighborFinset_eq_degree, card_eq_zero, eq_empty_iff_forall_notMem]
    intro b hb'; rw [mem_neighborFinset] at hb'
    rcases hb' with ⟨_, hx, _⟩ | ⟨h, _⟩ | ⟨_, hxQ⟩
    · exact hx hxK
    · exact hxz h
    · exact hQnotK x hxQ hxK
  have hdeg_out : ∀ x ∉ K, G'.degree x = G.degree x := by
    intro x hxK
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    apply card_bij (fun b _ => if b = z then partner x else b)
    · intro b hb'; rw [mem_neighborFinset] at hb' ⊢
      rcases hb' with ⟨hxb, _, hbK⟩ | ⟨hxz, _⟩ | ⟨rfl, hxQ⟩
      · have hbz : b ≠ z := fun h => hbK (h ▸ hz)
        simp [hbz, hxb]
      · exact absurd (hxz ▸ hz) hxK
      · simp [(hbdry (partner x) (hpartK x hxQ) x hxK).mpr ⟨hxQ, rfl⟩ |>.symm]
    · intro b1 hb1 b2 hb2 hEq
      rw [mem_neighborFinset] at hb1 hb2
      have hnotK : ∀ b, G'.Adj x b → b ≠ z → b ∉ K := by
        intro b hxb hbz
        rcases hxb with ⟨_, _, hbK⟩ | ⟨hxz, _⟩ | ⟨rfl, _⟩
        · exact hbK
        · exact absurd (hxz ▸ hz) hxK
        · exact absurd rfl hbz
      by_cases h1 : b1 = z <;> by_cases h2 : b2 = z
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hxQ : x ∈ Q := by
          rcases h1 ▸ hb1 with ⟨_, _, hzK⟩ | ⟨hxz, _⟩ | ⟨_, hxQ⟩
          · exact absurd hz hzK
          · exact absurd (hxz ▸ hz) hxK
          · exact hxQ
        exact absurd (hEq ▸ hpartK x hxQ) (hnotK b2 hb2 h2)
      · simp only [h1, h2, ↓reduceIte] at hEq
        have hxQ : x ∈ Q := by
          rcases h2 ▸ hb2 with ⟨_, _, hzK⟩ | ⟨hxz, _⟩ | ⟨_, hxQ⟩
          · exact absurd hz hzK
          · exact absurd (hxz ▸ hz) hxK
          · exact hxQ
        exact absurd (hEq.symm ▸ hpartK x hxQ) (hnotK b1 hb1 h1)
      · simp only [h1, h2, ↓reduceIte] at hEq; exact hEq
    · intro b hb'; rw [mem_neighborFinset] at hb'
      by_cases hbK : b ∈ K
      · obtain ⟨hxQ, rfl⟩ := (hbdry b hbK x hxK).mp hb'.symm
        exact ⟨z, (mem_neighborFinset G' x z).mpr (Or.inr (Or.inr ⟨rfl, hxQ⟩)), by simp⟩
      · have hbz : b ≠ z := fun h => hbK (h ▸ hz)
        exact ⟨b, (mem_neighborFinset G' x b).mpr (Or.inl ⟨hb', hxK, hbK⟩), by simp [hbz]⟩
  -- Subcubic
  have hsub' : ∀ v, G'.degree v ≤ 3 := by
    intro v
    by_cases hvK : v ∈ K
    · by_cases hvz : v = z
      · subst hvz; rw [hdeg_z]; exact hQle3
      · rw [hdeg_K0 v hvK hvz]; omega
    · rw [hdeg_out v hvK]; exact hsub v
  -- Strict edge drop via sum of degrees
  have hElt : G'.edgeFinset.card < G.edgeFinset.card := by
    have hs1 := G.sum_degrees_eq_twice_card_edges
    have hs2 := G'.sum_degrees_eq_twice_card_edges
    have hsumK' : ∑ x ∈ K, G'.degree x = Q.card := by
      rw [← add_sum_erase K (fun x => G'.degree x) hz, hdeg_z]
      have hzero : ∑ x ∈ K.erase z, G'.degree x = 0 :=
        sum_eq_zero (fun x hx => hdeg_K0 x (mem_of_mem_erase hx) (ne_of_mem_erase hx))
      omega
    have hsum_out : ∑ x ∈ Finset.univ \ K, G'.degree x = ∑ x ∈ Finset.univ \ K, G.degree x :=
      sum_congr rfl (fun x hx => hdeg_out x (mem_sdiff.mp hx).2)
    have hpart1 : ∑ x : V, G'.degree x = ∑ x ∈ K, G'.degree x + ∑ x ∈ Finset.univ \ K, G'.degree x := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ K)]
    have hpart2 : ∑ x : V, G.degree x = ∑ x ∈ K, G.degree x + ∑ x ∈ Finset.univ \ K, G.degree x := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (subset_univ K)]
    omega
  -- deg3Card G' <= deg3Card G
  have h3le : deg3Card G' ≤ deg3Card G := by
    unfold deg3Card
    have hsplit' : (Finset.univ.filter (fun v => G'.degree v = 3)).card =
        (K.filter (fun v => G'.degree v = 3)).card +
        ((Finset.univ \ K).filter (fun v => G'.degree v = 3)).card := by
      rw [← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset (subset_univ K)]
      exact Finset.disjoint_filter_filter disjoint_sdiff
    have hsplit : (Finset.univ.filter (fun v => G.degree v = 3)).card =
        (K.filter (fun v => G.degree v = 3)).card +
        ((Finset.univ \ K).filter (fun v => G.degree v = 3)).card := by
      rw [← card_union_of_disjoint, ← filter_union, union_sdiff_of_subset (subset_univ K)]
      exact Finset.disjoint_filter_filter disjoint_sdiff
    have hout_eq : ((Finset.univ \ K).filter (fun v => G'.degree v = 3)) =
        ((Finset.univ \ K).filter (fun v => G.degree v = 3)) := by
      apply filter_congr; intro x hx; rw [hdeg_out x (mem_sdiff.mp hx).2]
    have hKin : (K.filter (fun v => G'.degree v = 3)).card ≤ (K.filter (fun v => G.degree v = 3)).card := by
      by_cases h3 : Q.card = 3
      · obtain ⟨x, hxK, hxd⟩ := hQ3 h3
        have h1 : (K.filter (fun v => G'.degree v = 3)) ⊆ {z} := by
          intro v hv; rw [mem_filter] at hv; rw [mem_singleton]
          by_contra hne; have := hdeg_K0 v hv.1 hne; omega
        have h2 : 1 ≤ (K.filter (fun v => G.degree v = 3)).card :=
          card_pos.mpr ⟨x, mem_filter.mpr ⟨hxK, hxd⟩⟩
        have h3' : (K.filter (fun v => G'.degree v = 3)).card ≤ 1 := by
          calc _ ≤ ({z} : Finset V).card := card_le_card h1
            _ = 1 := card_singleton z
        omega
      · have hemp : K.filter (fun v => G'.degree v = 3) = ∅ := by
          rw [filter_eq_empty_iff]; intro v hv
          by_cases hvz : v = z
          · subst hvz; rw [hdeg_z]; exact h3
          · rw [hdeg_K0 v hv hvz]; omega
        rw [hemp]; simp
    rw [hout_eq] at hsplit'
    omega
  exact ⟨hb', hsub', hdeg_z, hdeg_K0, hdeg_out, hElt, h3le⟩

/-- Lifting a valid 3-coloring from `contractGraph G K Q z` back to `G`. -/
lemma lift_contract_coloring (G : SimpleGraph V) [DecidableRel G.Adj]
    (K Q : Finset V) (z : V) (partner : V → V)
    (hdisj : Disjoint K Q) (hz : z ∈ K)
    [DecidableRel (contractGraph G K Q z hdisj hz).Adj]
    (hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b)
    (hdeg_out : ∀ x ∉ K, (contractGraph G K Q z hdisj hz).degree x = G.degree x)
    (c' c : Sym2 V → Fin 15)
    (hc' : ValidColoring (contractGraph G K Q z hdisj hz) c')
    (hc_out : ∀ a b, G.Adj a b → a ∉ K → b ∉ K → c s(a, b) = c' s(a, b))
    (hc_bdry : ∀ q ∈ Q, c s(partner q, q) = c' s(z, q))
    (hc_K2 : ∀ x ∈ K, G.degree x = 2 → ∀ y w, G.Adj x y → G.Adj x w → c s(x, y) = c s(x, w))
    (hc_K3 : ∀ x ∈ K, G.degree x = 3 → ∀ y w, G.Adj x y → G.Adj x w → y ≠ w → PR (c s(x, y)) (c s(x, w))) :
    ValidColoring G c := by
  classical
  let G' := contractGraph G K Q z hdisj hz
  have hmap : ∀ x, x ∉ K → ∀ y, G.Adj x y →
      G'.Adj x (if y ∈ K then z else y) ∧ c s(x, y) = c' s(x, if y ∈ K then z else y) := by
    intro x hxK y hxy
    by_cases hyK : y ∈ K
    · obtain ⟨hxQ, rfl⟩ := (hbdry y hyK x hxK).mp hxy.symm
      simp only [hyK, ↓reduceIte]
      exact ⟨Or.inr (Or.inr ⟨rfl, hxQ⟩), by rw [Sym2.eq_swap, hc_bdry x hxQ, Sym2.eq_swap]⟩
    · simp only [hyK, ↓reduceIte]
      exact ⟨Or.inl ⟨hxy, hxK, hyK⟩, hc_out x y hxy hxK hyK⟩
  have hmap_inj : ∀ x, x ∉ K → ∀ y w, G.Adj x y → G.Adj x w → y ≠ w →
      (if y ∈ K then z else y) ≠ (if w ∈ K then z else w) := by
    intro x hxK y w hxy hxw hyw hEq
    by_cases hyK : y ∈ K <;> by_cases hwK : w ∈ K
    · obtain ⟨_, hy⟩ := (hbdry y hyK x hxK).mp hxy.symm
      obtain ⟨_, hw⟩ := (hbdry w hwK x hxK).mp hxw.symm
      exact hyw (hy.trans hw.symm)
    · simp only [hyK, hwK, ↓reduceIte] at hEq
      exact hwK (hEq ▸ hz)
    · simp only [hyK, hwK, ↓reduceIte] at hEq
      exact hyK (hEq.symm ▸ hz)
    · simp only [hyK, hwK, ↓reduceIte] at hEq
      exact hyw hEq
  refine ⟨?_, ?_⟩
  · intro x hx2 y w hxy hxw
    by_cases hxK : x ∈ K
    · exact hc_K2 x hxK hx2 y w hxy hxw
    · have hy := hmap x hxK y hxy
      have hw := hmap x hxK w hxw
      rw [hy.2, hw.2]
      exact hc'.1 x (by rw [hdeg_out x hxK]; exact hx2) _ _ hy.1 hw.1
  · intro x hx3 y w hxy hxw hyw
    by_cases hxK : x ∈ K
    · exact hc_K3 x hxK hx3 y w hxy hxw hyw
    · have hy := hmap x hxK y hxy
      have hw := hmap x hxK w hxw
      rw [hy.2, hw.2]
      exact hc'.2 x (by rw [hdeg_out x hxK]; exact hx3) _ _ hy.1 hw.1 (hmap_inj x hxK y w hxy hxw hyw)


private lemma step_deg2_tri_k4e (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 10)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 10 → ∃ c : Sym2 V → Fin 15, ValidColoring G' c)
    (v u w u' : V) (hv2 : G.degree v = 2) (huw : u ≠ w) (hNv : G.neighborFinset v = {u, w})
    (hvu : G.Adj v u) (hvw : G.Adj v w) (hvnbr : ∀ z, G.Adj v z ↔ z = u ∨ z = w)
    (hboth3 : G.degree u = 3 ∧ G.degree w = 3)
    (hu'v : u' ≠ v) (hu'w : u' ≠ w) (hNu : G.neighborFinset u = {v, w, u'})
    (hNw : G.neighborFinset w = {v, u, u'}) (huu' : G.Adj u u') (hww' : G.Adj w u') :
    ∃ c : Sym2 V → Fin 15, ValidColoring G c := by
  classical
  have hdu'2 : G.degree u' = 2 := by
    have hle := hsub u'
    have hge : 2 ≤ G.degree u' := by
      rw [← card_neighborFinset_eq_degree]
      calc 2 = ({u, w} : Finset V).card := (card_pair huw).symm
        _ ≤ (G.neighborFinset u').card := card_le_card (insert_subset_iff.mpr
            ⟨(mem_neighborFinset G u' u).mpr huu'.symm,
             singleton_subset_iff.mpr ((mem_neighborFinset G u' w).mpr hww'.symm)⟩)
    by_contra hne2
    have hdu'3 : G.degree u' = 3 := by omega
    obtain ⟨z, hzu, hzw, hNu'⟩ := exists_third_nbr G hdu'3 huu'.symm hww'.symm huw
    have hu'z : G.Adj u' z := (mem_neighborFinset G u' z).mp (by rw [hNu']; simp)
    have hzv : z ≠ v := fun hEq => by
      rcases (hvnbr u').mp (hEq ▸ hu'z.symm) with h | h
      · exact huu'.ne.symm h
      · exact hww'.ne.symm h
    apply cut_ne_one G hb {u, v, w, u'}
    rw [cut_eq_sum_edges, card_eq_one]
    refine ⟨s(u', z), ?_⟩
    ext e; induction e using Sym2.ind with | _ a b =>
    simp only [mem_filter, mem_edgeFinset, mem_singleton]
    constructor
    · rintro ⟨hab, x, hxS, y, hyS, hEq⟩
      have hxy : G.Adj x y := by
        rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
      have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
      simp only [mem_insert, mem_singleton, not_or] at hxS hyS
      rcases hxS with hx | hx | hx | hx
      · rw [hx, hNu] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
      · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
      · rw [hx, hNw] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
      · rw [hx, hNu'] at hyN; simp only [mem_insert, mem_singleton] at hyN
        rcases hyN with rfl | rfl | rfl
        · exact absurd rfl hyS.1
        · exact absurd rfl hyS.2.2.1
        · rw [← hx]; exact hEq
    · rintro hEq
      exact ⟨hEq ▸ hu'z, u', by simp, z, by simp [hzu, hzv, hzw, hu'z.ne.symm], hEq⟩
  have hNu' : G.neighborFinset u' = {u, w} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_pair huw, card_neighborFinset_eq_degree, hdu'2])
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_neighborFinset G u' _).mpr huu'.symm
    · exact (mem_neighborFinset G u' _).mpr hww'.symm
  let C : Finset V := {u, v, w, u'}
  have hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := by
    intro x hx y hxy
    have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    simp only [C, mem_insert, mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx | hx
    · rw [hx, hNu] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNw] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNu'] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
  set E_C : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ x ∈ C, x ∈ e)
  set G' := G.deleteEdges (E_C : Set (Sym2 V))
  have hdel := delete_closed_component G hb hsub C hclosed
  change G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
    (∀ v ∈ C, G'.degree v = 0) ∧ (∀ v ∉ C, G'.degree v = G.degree v) ∧
    G'.edgeFinset.card + E_C.card = G.edgeFinset.card at hdel
  obtain ⟨hb', hsub', hdin, hdout, hEcard⟩ := hdel
  have hECpos : 0 < E_C.card := card_pos.mpr
    ⟨s(v, u), mem_filter.mpr ⟨mem_edgeFinset.mpr hvu, v, by simp [C], by simp⟩⟩
  have hE'lt : G'.edgeFinset.card < G.edgeFinset.card := by omega
  have h3le' : deg3Card G' ≤ 10 := by
    refine le_trans (card_le_card ?_) h3le
    intro x hx; rw [mem_filter] at hx ⊢
    by_cases hxC : x ∈ C
    · have := hdin x hxC; omega
    · rw [hdout x hxC] at hx; exact hx
  obtain ⟨c', hc'⟩ := ih G' hE'lt hb' hsub' h3le'
  let c : Sym2 V → Fin 15 := fun e =>
    if e = s(u, v) ∨ e = s(v, w) then 0
    else if e = s(u, w) then 4
    else if e = s(u, u') ∨ e = s(w, u') then 5
    else c' e
  have hc_uv : c s(u, v) = 0 := by simp [c]
  have hc_vw : c s(v, w) = 0 := by simp [c]
  have hc_uw : c s(u, w) = 4 := by
    have h1 : s(u, w) ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw.ne.symm h; exact hvu.ne.symm h]
    have h2 : s(u, w) ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne.symm h; exact huw h]
    simp [c, h1, h2]
  have hc_uu' : c s(u, u') = 5 := by
    have h1 : s(u, u') ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'v h; exact hvu.ne.symm h]
    have h2 : s(u, u') ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne.symm h; exact huw h]
    have h3 : s(u, u') ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'w h; exact huw h]
    simp [c, h1, h2, h3]
  have hc_wu' : c s(w, u') = 5 := by
    have h1 : s(w, u') ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huw.symm h; exact hvw.ne.symm h]
    have h2 : s(w, u') ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hvw.ne.symm h; exact hu'v h]
    have h3 : s(w, u') ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact huw.symm h; exact huu'.ne.symm h]
    simp [c, h1, h2, h3]
  have hc_out_eq : ∀ x y, x ∉ C → c s(x, y) = c' s(x, y) := by
    intro x y hxC
    have hne : s(x, y) ≠ s(u, v) ∧ s(x, y) ≠ s(v, w) ∧ s(x, y) ≠ s(u, w) ∧
        s(x, y) ≠ s(u, u') ∧ s(x, y) ≠ s(w, u') := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hxC (by simp [C]))
    simp [c, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
  have hadj_out : ∀ x y, x ∉ C → G.Adj x y → G'.Adj x y := by
    intro x y hxC hxy
    have hyC : y ∉ C := fun hy => hxC (hclosed y hy x hxy.symm)
    show (G.deleteEdges (E_C : Set (Sym2 V))).Adj x y
    rw [deleteEdges_adj]; refine ⟨hxy, ?_⟩
    intro hmem; rw [Finset.mem_coe, mem_filter] at hmem
    obtain ⟨_, a, ha, hae⟩ := hmem
    rcases Sym2.mem_iff.mp hae with rfl | rfl <;> [exact hxC ha; exact hyC ha]
  refine ⟨c, ?_, ?_⟩
  · intro x hx2 y z hxy hxz
    by_cases hxC : x ∈ C
    · have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
      have hzN : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hxz
      simp only [C, mem_insert, mem_singleton] at hxC
      rcases hxC with hx | hx | hx | hx
      · rw [hx] at hx2; omega
      · rw [hx, hNv] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
        rw [hx]
        exact equal2_colors c (Eq.trans (congrArg c Sym2.eq_swap) hc_uv) hc_vw hyN hzN
      · rw [hx] at hx2; omega
      · rw [hx, hNu'] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
        rw [hx]
        exact equal2_colors c (Eq.trans (congrArg c Sym2.eq_swap) hc_uu')
          (Eq.trans (congrArg c Sym2.eq_swap) hc_wu') hyN hzN
    · rw [hc_out_eq x y hxC, hc_out_eq x z hxC]
      exact hc'.1 x (by rw [hdout x hxC]; exact hx2) y z (hadj_out x y hxC hxy) (hadj_out x z hxC hxz)
  · intro x hx3 y z hxy hxz hyz
    by_cases hxC : x ∈ C
    · have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
      have hzN : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hxz
      simp only [C, mem_insert, mem_singleton] at hxC
      rcases hxC with hx | hx | hx | hx
      · rw [hx, hNu] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
        rw [hx]
        exact distinct3_colors c (k1 := 0) (k2 := 4) (k3 := 5)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          hc_uv hc_uw hc_uu' hyN hzN hyz
      · rw [hx] at hx3; omega
      · rw [hx, hNw] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
        rw [hx]
        exact distinct3_colors c (k1 := 0) (k2 := 4) (k3 := 5)
          (by decide +kernel) (by decide +kernel) (by decide +kernel)
          (Eq.trans (congrArg c Sym2.eq_swap) hc_vw)
          (Eq.trans (congrArg c Sym2.eq_swap) hc_uw) hc_wu' hyN hzN hyz
      · rw [hx] at hx3; omega
    · rw [hc_out_eq x y hxC, hc_out_eq x z hxC]
      exact hc'.2 x (by rw [hdout x hxC]; exact hx3) y z (hadj_out x y hxC hxy) (hadj_out x z hxC hxz) hyz

private lemma step_deg2_tri_contract (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 10)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 10 → ∃ c : Sym2 V → Fin 15, ValidColoring G' c)
    (v u w u' w' : V) (hv2 : G.degree v = 2) (huw : u ≠ w) (hNv : G.neighborFinset v = {u, w})
    (hvu : G.Adj v u) (hvw : G.Adj v w) (hvnbr : ∀ z, G.Adj v z ↔ z = u ∨ z = w)
    (hboth3 : G.degree u = 3 ∧ G.degree w = 3)
    (hu'v : u' ≠ v) (hu'w : u' ≠ w) (hNu : G.neighborFinset u = {v, w, u'})
    (hw'v : w' ≠ v) (hw'u : w' ≠ u) (hNw : G.neighborFinset w = {v, u, w'})
    (huu' : G.Adj u u') (hww' : G.Adj w w') (hu'w' : u' ≠ w') :
    ∃ c : Sym2 V → Fin 15, ValidColoring G c := by
  classical
  let K : Finset V := {u, v, w}
  let Q : Finset V := {u', w'}
  let partner : V → V := fun q => if q = u' then u else w
  have hdisj : Disjoint K Q := by
    rw [Finset.disjoint_left]; intro x hxK hxQ
    simp only [K, Q, mem_insert, mem_singleton] at hxK hxQ
    rcases hxK with rfl | rfl | rfl <;> rcases hxQ with rfl | rfl
    · exact huu'.ne rfl
    · exact hw'u rfl
    · exact hu'v.symm rfl
    · exact hw'v.symm rfl
    · exact hu'w.symm rfl
    · exact hww'.ne rfl
  have hz : v ∈ K := by simp [K]
  have hpartK : ∀ q ∈ Q, partner q ∈ K := by
    intro q hq; simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [partner, K, Ne.symm hu'w']
  have hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b := by
    intro a haK b hbK
    constructor
    · intro hab
      have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      simp only [K, mem_insert, mem_singleton] at haK
      rcases haK with rfl | rfl | rfl
      · rw [hNu] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner]⟩
      · rw [hNv] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl <;> exact absurd (by simp [K]) hbK
      · rw [hNw] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner, Ne.symm hu'w']⟩
    · rintro ⟨hbQ, rfl⟩
      simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl
      · simp [partner, huu']
      · simp [partner, Ne.symm hu'w', hww']
  have hQcard : Q.card = 2 := card_pair hu'w'
  have hdrop : Q.card < ∑ x ∈ K, G.degree x := by
    have hKsum : ∑ x ∈ K, G.degree x = G.degree u + G.degree v + G.degree w := by
      rw [show K = insert u (insert v {w}) from rfl, sum_insert, sum_insert, sum_singleton]
      · omega
      · simp [hvw.ne]
      · simp [hvu.ne.symm, huw]
    omega
  have hprops := contractGraph_props G hb hsub K Q v partner hdisj hz hpartK hbdry
    (by omega) (by omega) hdrop
  dsimp only at hprops
  obtain ⟨hb', hsub', hdeg_v', _, hdeg_out, hElt, h3le'⟩ := hprops
  set G' := contractGraph G K Q v hdisj hz
  obtain ⟨c', hc'⟩ := ih G' hElt hb' hsub' (le_trans h3le' h3le)
  set k : Fin 15 := c' s(v, u')
  have hk2 : c' s(v, w') = k :=
    (hc'.1 v (by rw [hdeg_v', hQcard]) u' w' (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩))
      (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩))).symm
  have hfin_ne := pr_n k
  let c : Sym2 V → Fin 15 := fun e =>
    if e = s(u, u') ∨ e = s(w, w') then k
    else if e = s(u, w) then n1 k
    else if e = s(u, v) ∨ e = s(v, w) then n2 k
    else c' e
  have hcuu' : c s(u, u') = k := by simp [c]
  have hcww' : c s(w, w') = k := by simp [c]
  have hcuw : c s(u, w) = n1 k := by
    have h1 : s(u, w) ≠ s(u, u') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'w h.symm; exact huu'.ne h]
    have h2 : s(u, w) ≠ s(w, w') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huw h; exact hw'u h.symm]
    simp [c, h1, h2]
  have hcuv : c s(u, v) = n2 k := by
    have h1 : s(u, v) ≠ s(u, u') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'v h.symm; exact huu'.ne h]
    have h2 : s(u, v) ≠ s(w, w') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huw h; exact hw'u.symm h]
    have h3 : s(u, v) ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw.ne h; exact huw h]
    simp [c, h1, h2, h3]
  have hcvw : c s(v, w) = n2 k := by
    have h1 : s(v, w) ≠ s(u, u') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne h; exact hu'v.symm h]
    have h2 : s(v, w) ≠ s(w, w') := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvw.ne h; exact hw'v h.symm]
    have h3 : s(v, w) ≠ s(u, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne h; exact hvw.ne h]
    simp [c, h1, h2, h3]
  refine ⟨c, lift_contract_coloring G K Q v partner hdisj hz hbdry hdeg_out c' c hc' ?_ ?_ ?_ ?_⟩
  · intro a b _ haK hbK
    have hne : s(a, b) ≠ s(u, u') ∧ s(a, b) ≠ s(w, w') ∧ s(a, b) ≠ s(u, w) ∧
        s(a, b) ≠ s(u, v) ∧ s(a, b) ≠ s(v, w) := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])])
    simp [c, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2]
  · intro q hq; simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl
    · simp [partner, hcuu', k]
    · simp [partner, Ne.symm hu'w', hcww', hk2]
  · intro x hxK hx2 y z hxy hxz
    simp only [K, mem_insert, mem_singleton] at hxK
    rcases hxK with hx | hx | hx
    · rw [hx] at hx2; omega
    · rw [hx] at hxy hxz ⊢
      exact equal2_colors c (by rw [Sym2.eq_swap]; exact hcuv) hcvw
        ((hvnbr y).mp hxy) ((hvnbr z).mp hxz)
    · rw [hx] at hx2; omega
  · intro x hxK hx3 y z hxy hxz hyz
    have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    have hzN : z ∈ G.neighborFinset x := (mem_neighborFinset G x z).mpr hxz
    simp only [K, mem_insert, mem_singleton] at hxK
    rcases hxK with hx | hx | hx
    · rw [hx, hNu] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
      rw [hx]
      exact distinct3_colors c hfin_ne.2.2.symm hfin_ne.2.1.symm hfin_ne.1.symm
        hcuv hcuw hcuu' hyN hzN hyz
    · rw [hx] at hx3; omega
    · rw [hx, hNw] at hyN hzN; simp only [mem_insert, mem_singleton] at hyN hzN
      rw [hx]
      exact distinct3_colors c hfin_ne.2.2.symm hfin_ne.2.1.symm hfin_ne.1.symm
        (by rw [Sym2.eq_swap]; exact hcvw) (by rw [Sym2.eq_swap]; exact hcuw) hcww' hyN hzN hyz

private lemma step_deg2_tri_k3 (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 10)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 10 → ∃ c : Sym2 V → Fin 15, ValidColoring G' c)
    (v u w : V) (hv2 : G.degree v = 2) (huw : u ≠ w) (hNv : G.neighborFinset v = {u, w})
    (hvu : G.Adj v u) (hvw : G.Adj v w)
    (hdu2 : 2 ≤ G.degree u) (hdw2 : 2 ≤ G.degree w)
    (hadj_uw : G.Adj u w) (hboth3 : ¬ (G.degree u = 3 ∧ G.degree w = 3)) :
    ∃ c : Sym2 V → Fin 15, ValidColoring G c := by
  classical
  have hboth2 : G.degree u = 2 ∧ G.degree w = 2 := by
    have h1 : G.degree u = 2 → G.degree w = 2 := by
      intro hdu; by_contra hdw
      have hdw3 : G.degree w = 3 := by have := hsub w; omega
      have hNu2 : G.neighborFinset u = {v, w} := by
        symm
        apply eq_of_subset_of_card_le _ (by rw [card_pair hvw.ne, card_neighborFinset_eq_degree, hdu])
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_neighborFinset G u _).mpr hvu.symm
        · exact (mem_neighborFinset G u _).mpr hadj_uw
      obtain ⟨w', hw'v, hw'u, hNw⟩ := exists_third_nbr G hdw3 hvw.symm hadj_uw.symm hvu.ne
      have hww' : G.Adj w w' := (mem_neighborFinset G w w').mp (by rw [hNw]; simp)
      apply cut_ne_one G hb {u, v, w}
      rw [cut_eq_sum_edges, card_eq_one]
      refine ⟨s(w, w'), ?_⟩
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_filter, mem_edgeFinset, mem_singleton]
      constructor
      · rintro ⟨hab, x, hxS, y, hyS, hEq⟩
        have hxy : G.Adj x y := by rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
        have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
        simp only [mem_insert, mem_singleton, not_or] at hxS hyS
        rcases hxS with hx | hx | hx
        · rw [hx, hNu2] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
        · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
        · rw [hx, hNw] at hyN; simp only [mem_insert, mem_singleton] at hyN
          rcases hyN with rfl | rfl | rfl
          · exact absurd rfl hyS.2.1
          · exact absurd rfl hyS.1
          · rw [← hx]; exact hEq
      · rintro hEq
        exact ⟨hEq ▸ hww', w, by simp, w', by simp [hw'u, hw'v, hww'.ne.symm], hEq⟩
    have h2 : G.degree w = 2 → G.degree u = 2 := by
      intro hdw; by_contra hdu
      have hdu3 : G.degree u = 3 := by have := hsub u; omega
      have hNw2 : G.neighborFinset w = {v, u} := by
        symm
        apply eq_of_subset_of_card_le _ (by rw [card_pair hvu.ne, card_neighborFinset_eq_degree, hdw])
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (mem_neighborFinset G w _).mpr hvw.symm
        · exact (mem_neighborFinset G w _).mpr hadj_uw.symm
      obtain ⟨u', hu'v, hu'w, hNu⟩ := exists_third_nbr G hdu3 hvu.symm hadj_uw hvw.ne
      have huu' : G.Adj u u' := (mem_neighborFinset G u u').mp (by rw [hNu]; simp)
      apply cut_ne_one G hb {u, v, w}
      rw [cut_eq_sum_edges, card_eq_one]
      refine ⟨s(u, u'), ?_⟩
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_filter, mem_edgeFinset, mem_singleton]
      constructor
      · rintro ⟨hab, x, hxS, y, hyS, hEq⟩
        have hxy : G.Adj x y := by rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
        have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
        simp only [mem_insert, mem_singleton, not_or] at hxS hyS
        rcases hxS with hx | hx | hx
        · rw [hx, hNu] at hyN; simp only [mem_insert, mem_singleton] at hyN
          rcases hyN with rfl | rfl | rfl
          · exact absurd rfl hyS.2.1
          · exact absurd rfl hyS.2.2
          · rw [← hx]; exact hEq
        · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
        · rw [hx, hNw2] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
      · rintro hEq
        exact ⟨hEq ▸ huu', u, by simp, u', by simp [hu'v, hu'w, huu'.ne.symm], hEq⟩
    have hu_le := hsub u; have hw_le := hsub w
    by_cases hdu : G.degree u = 2
    · exact ⟨hdu, h1 hdu⟩
    · have hdw : G.degree w = 2 := by omega
      exact ⟨h2 hdw, hdw⟩
  have hNu2 : G.neighborFinset u = {v, w} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_pair hvw.ne, card_neighborFinset_eq_degree, hboth2.1])
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_neighborFinset G u _).mpr hvu.symm
    · exact (mem_neighborFinset G u _).mpr hadj_uw
  have hNw2 : G.neighborFinset w = {v, u} := by
    symm
    apply eq_of_subset_of_card_le _ (by rw [card_pair hvu.ne, card_neighborFinset_eq_degree, hboth2.2])
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (mem_neighborFinset G w _).mpr hvw.symm
    · exact (mem_neighborFinset G w _).mpr hadj_uw.symm
  let C : Finset V := {u, v, w}
  have hclosed : ∀ x ∈ C, ∀ y, G.Adj x y → y ∈ C := by
    intro x hx y hxy
    have hyN : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    simp only [C, mem_insert, mem_singleton] at hx ⊢
    rcases hx with hx | hx | hx
    · rw [hx, hNu2] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNv] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
    · rw [hx, hNw2] at hyN; simp only [mem_insert, mem_singleton] at hyN; tauto
  set E_C : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ x ∈ C, x ∈ e)
  set G' := G.deleteEdges (E_C : Set (Sym2 V))
  have hdel := delete_closed_component G hb hsub C hclosed
  change G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
    (∀ v ∈ C, G'.degree v = 0) ∧ (∀ v ∉ C, G'.degree v = G.degree v) ∧
    G'.edgeFinset.card + E_C.card = G.edgeFinset.card at hdel
  obtain ⟨hb', hsub', hdin, hdout, hEcard⟩ := hdel
  have hECpos : 0 < E_C.card := card_pos.mpr
    ⟨s(v, u), mem_filter.mpr ⟨mem_edgeFinset.mpr hvu, v, by simp [C], by simp⟩⟩
  have h3le' : deg3Card G' ≤ 10 := by
    refine le_trans (card_le_card ?_) h3le
    intro x hx; rw [mem_filter] at hx ⊢
    by_cases hxC : x ∈ C
    · have := hdin x hxC; omega
    · rw [hdout x hxC] at hx; exact hx
  obtain ⟨c', hc'⟩ := ih G' (by omega) hb' hsub' h3le'
  let c : Sym2 V → Fin 15 := fun e => if e ∈ E_C then 0 else c' e
  have hnotEC : ∀ x y, x ∉ C → G.Adj x y → s(x, y) ∉ E_C := by
    intro x y hxC hxy hmem
    have hyC : y ∉ C := fun hy => hxC (hclosed y hy x hxy.symm)
    rw [mem_filter] at hmem
    obtain ⟨_, a, ha, hae⟩ := hmem
    rcases Sym2.mem_iff.mp hae with rfl | rfl <;> [exact hxC ha; exact hyC ha]
  refine ⟨c, ?_, ?_⟩
  · intro x hx2 y z hxy hxz
    by_cases hxC : x ∈ C
    · have h1 : s(x, y) ∈ E_C := mem_filter.mpr ⟨mem_edgeFinset.mpr hxy, x, hxC, by simp⟩
      have h2 : s(x, z) ∈ E_C := mem_filter.mpr ⟨mem_edgeFinset.mpr hxz, x, hxC, by simp⟩
      simp [c, h1, h2]
    · have h1 := hnotEC x y hxC hxy; have h2 := hnotEC x z hxC hxz
      simp only [c, h1, h2, ↓reduceIte]
      exact hc'.1 x (by rw [hdout x hxC]; exact hx2) y z
        (deleteEdges_adj.mpr ⟨hxy, h1⟩) (deleteEdges_adj.mpr ⟨hxz, h2⟩)
  · intro x hx3 y z hxy hxz hyz
    have hxC : x ∉ C := by
      intro hxC; simp only [C, mem_insert, mem_singleton] at hxC
      rcases hxC with rfl | rfl | rfl <;> omega
    have h1 := hnotEC x y hxC hxy; have h2 := hnotEC x z hxC hxz
    simp only [c, h1, h2, ↓reduceIte]
    exact hc'.2 x (by rw [hdout x hxC]; exact hx3) y z
      (deleteEdges_adj.mpr ⟨hxy, h1⟩) (deleteEdges_adj.mpr ⟨hxz, h2⟩) hyz

private lemma step_deg2_nonadj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 10)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 10 → ∃ c : Sym2 V → Fin 15, ValidColoring G' c)
    (v u w : V) (hv2 : G.degree v = 2) (huw : u ≠ w)
    (hvu : G.Adj v u) (hvw : G.Adj v w) (hvnbr : ∀ z, G.Adj v z ↔ z = u ∨ z = w)
    (hdu2 : 2 ≤ G.degree u) (hadj_uw : ¬ G.Adj u w) :
    ∃ c : Sym2 V → Fin 15, ValidColoring G c := by
  classical
  let K : Finset V := {u, v}
  let Q : Finset V := insert w (G.neighborFinset u \ {v})
  let partner : V → V := fun q => if q = w then v else u
  have hw_not_Nu : w ∉ G.neighborFinset u \ {v} := fun h =>
    hadj_uw ((mem_neighborFinset G u w).mp (mem_sdiff.mp h).1)
  have hdisj : Disjoint K Q := by
    rw [Finset.disjoint_left]; intro x hxK hxQ
    simp only [K, Q, mem_insert, mem_singleton, mem_sdiff, mem_neighborFinset] at hxK hxQ
    rcases hxK with rfl | rfl
    · rcases hxQ with rfl | ⟨h, _⟩
      · exact huw rfl
      · exact G.irrefl h
    · rcases hxQ with rfl | ⟨_, h⟩
      · exact hvw.ne rfl
      · exact h rfl
  have hz : u ∈ K := by simp [K]
  have hpartK : ∀ q ∈ Q, partner q ∈ K := by
    intro q _; by_cases h : q = w <;> simp [partner, K, h]
  have hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b := by
    intro a haK b hbK
    have hbu : b ≠ u := fun h => hbK (by simp [K, h])
    have hbv : b ≠ v := fun h => hbK (by simp [K, h])
    constructor
    · intro hab
      simp only [K, mem_insert, mem_singleton] at haK
      rcases haK with ha | ha
      · rw [ha] at hab ⊢
        have hbw : b ≠ w := fun h => hadj_uw (h ▸ hab)
        exact ⟨mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_neighborFinset G u b).mpr hab, by simp [hbv]⟩),
          by simp [partner, hbw]⟩
      · rw [ha] at hab ⊢
        rcases (hvnbr b).mp hab with rfl | rfl
        · exact absurd rfl hbu
        · exact ⟨mem_insert_self _ _, by simp [partner]⟩
    · rintro ⟨hbQ, rfl⟩
      simp only [Q, mem_insert, mem_sdiff, mem_neighborFinset, mem_singleton] at hbQ
      rcases hbQ with rfl | ⟨hub, _⟩
      · simp [partner, hvw]
      · have hbw : b ≠ w := fun h => hadj_uw (h ▸ hub)
        simp [partner, hbw, hub]
  have hQcard : Q.card = G.degree u := by
    rw [card_insert_of_notMem hw_not_Nu,
      card_sdiff_of_subset (singleton_subset_iff.mpr ((mem_neighborFinset G u v).mpr hvu.symm)),
      card_neighborFinset_eq_degree, card_singleton]
    omega
  have hQle3 : Q.card ≤ 3 := by rw [hQcard]; exact hsub u
  have hQ3 : Q.card = 3 → ∃ x ∈ K, G.degree x = 3 := fun h => ⟨u, by simp [K], by omega⟩
  have hdrop : Q.card < ∑ x ∈ K, G.degree x := by
    rw [show K = {u, v} from rfl, sum_pair hvu.ne.symm]; omega
  have hprops := contractGraph_props G hb hsub K Q u partner hdisj hz hpartK hbdry
    hQle3 hQ3 hdrop
  dsimp only at hprops
  obtain ⟨hb', hsub', hdeg_u', _, hdeg_out, hElt, h3le'⟩ := hprops
  set G' := contractGraph G K Q u hdisj hz
  obtain ⟨c', hc'⟩ := ih G' hElt hb' hsub' (le_trans h3le' h3le)
  let c : Sym2 V → Fin 15 := fun e =>
    if e = s(u, v) ∨ e = s(v, w) then c' s(u, w) else c' e
  have hne_vu_vw : ∀ q ∈ Q, q ≠ w → s(u, q) ≠ s(u, v) ∧ s(u, q) ≠ s(v, w) := by
    intro q hq hqw
    have hqK : q ∉ K := Finset.disjoint_right.mp hdisj hq
    have hqv : q ≠ v := fun h => hqK (by simp [K, h])
    refine ⟨?_, ?_⟩
    · intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqv h; exact hvu.ne.symm h]
    · intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hvu.ne.symm h; exact huw h]
  refine ⟨c, lift_contract_coloring G K Q u partner hdisj hz hbdry hdeg_out c' c hc' ?_ ?_ ?_ ?_⟩
  · intro a b _ haK hbK
    have h1 : s(a, b) ≠ s(u, v) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])]
    have h2 : s(a, b) ≠ s(v, w) := by
      intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])]
    simp [c, h1, h2]
  · intro q hq
    by_cases hqw : q = w
    · subst hqw; simp [partner, c]
    · have hne := hne_vu_vw q hq hqw
      simp [partner, hqw, c, hne.1, hne.2]
  · intro x hxK hx2 y z hxy hxz
    simp only [K, mem_insert, mem_singleton] at hxK
    rcases hxK with hx | hx
    · rw [hx] at hx2 hxy hxz ⊢
      have hmap_u : ∀ t, G.Adj u t →
          G'.Adj u (if t = v then w else t) ∧ c s(u, t) = c' s(u, if t = v then w else t) := by
        intro t hut
        by_cases htv : t = v
        · subst htv; simp only [↓reduceIte]; exact ⟨Or.inr (Or.inl ⟨rfl, mem_insert_self _ _⟩), by simp [c]⟩
        · have htQ : t ∈ Q := mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_neighborFinset G u t).mpr hut, by simp [htv]⟩)
          have htw : t ≠ w := fun h => hadj_uw (h ▸ hut)
          have hne := hne_vu_vw t htQ htw
          simp only [htv, ↓reduceIte]; exact ⟨Or.inr (Or.inl ⟨rfl, htQ⟩), by simp [c, hne.1, hne.2]⟩
      have hy := hmap_u y hxy; have hz := hmap_u z hxz
      rw [hy.2, hz.2]
      exact hc'.1 u (by rw [hdeg_u', hQcard]; exact hx2) _ _ hy.1 hz.1
    · rw [hx] at hxy hxz ⊢
      exact equal2_colors c (k := c' s(u, w)) (Eq.trans (congrArg c Sym2.eq_swap) (by simp [c])) (by simp [c])
        ((hvnbr y).mp hxy) ((hvnbr z).mp hxz)
  · intro x hxK hx3 y z hxy hxz hyz
    simp only [K, mem_insert, mem_singleton] at hxK
    rcases hxK with hx | hx
    · rw [hx] at hx3 hxy hxz ⊢
      have hmap_u : ∀ t, G.Adj u t →
          G'.Adj u (if t = v then w else t) ∧ c s(u, t) = c' s(u, if t = v then w else t) := by
        intro t hut
        by_cases htv : t = v
        · subst htv; simp only [↓reduceIte]; exact ⟨Or.inr (Or.inl ⟨rfl, mem_insert_self _ _⟩), by simp [c]⟩
        · have htQ : t ∈ Q := mem_insert_of_mem (mem_sdiff.mpr ⟨(mem_neighborFinset G u t).mpr hut, by simp [htv]⟩)
          have htw : t ≠ w := fun h => hadj_uw (h ▸ hut)
          have hne := hne_vu_vw t htQ htw
          simp only [htv, ↓reduceIte]; exact ⟨Or.inr (Or.inl ⟨rfl, htQ⟩), by simp [c, hne.1, hne.2]⟩
      have hy := hmap_u y hxy; have hz := hmap_u z hxz
      rw [hy.2, hz.2]
      have hne_yz : (if y = v then w else y) ≠ (if z = v then w else z) := by
        split_ifs with a1 a2
        · exact absurd (a1.trans a2.symm) hyz
        · exact fun h => hadj_uw (h ▸ hxz)
        · exact fun h => hadj_uw (h.symm ▸ hxy)
        · exact hyz
      exact hc'.2 u (by rw [hdeg_u', hQcard]; exact hx3) _ _ hy.1 hz.1 hne_yz
    · rw [hx] at hx3; omega

private lemma step_tri_coinc (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 10)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 10 → ∃ c : Sym2 V → Fin 15, ValidColoring G' c)
    (hdeg2 : ∀ v : V, G.degree v ≠ 2) (hdeg3_of_adj : ∀ a b, G.Adj a b → G.degree a = 3)
    (p q r p' r' : V) (hpq : G.Adj p q) (hqr : G.Adj q r) (hpr : G.Adj p r)
    (hdp3 : G.degree p = 3) (hdq3 : G.degree q = 3) (hdr3 : G.degree r = 3)
    (hNp : G.neighborFinset p = {q, r, p'}) (hNq : G.neighborFinset q = {p, r, p'})
    (hNr : G.neighborFinset r = {p, q, r'}) :
    ∃ c : Sym2 V → Fin 15, ValidColoring G c := by
  classical
  have hpp' : G.Adj p p' := (mem_neighborFinset G p p').mp (by rw [hNp]; simp)
  have hqp' : G.Adj q p' := (mem_neighborFinset G q p').mp (by rw [hNq]; simp)
  have hrr' : G.Adj r r' := (mem_neighborFinset G r r').mp (by rw [hNr]; simp)
  have hdp'3 := hdeg3_of_adj p' p hpp'.symm
  obtain ⟨x, hxp, hxq, hNp'⟩ := exists_third_nbr G hdp'3 hpp'.symm hqp'.symm hpq.ne
  have hp'x : G.Adj p' x := (mem_neighborFinset G p' x).mp (by rw [hNp']; simp)
  by_cases hxr : x = r
  · -- {p, q, r, p'} is a K_4 component
    subst x
    have hr'p' : r' = p' := by
      have : p' ∈ G.neighborFinset r := (mem_neighborFinset G r p').mpr hp'x.symm
      rw [hNr] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact absurd h hpp'.ne.symm
      · exact absurd h hqp'.ne.symm
      · exact h.symm
    subst r'
    let C : Finset V := {p, q, r, p'}
    have hclosed : ∀ a ∈ C, ∀ b, G.Adj a b → b ∈ C := by
      intro a ha b hab
      have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      simp only [C, mem_insert, mem_singleton] at ha ⊢
      rcases ha with ha | ha | ha | ha
      · rw [ha, hNp] at hbN; simp only [mem_insert, mem_singleton] at hbN; tauto
      · rw [ha, hNq] at hbN; simp only [mem_insert, mem_singleton] at hbN; tauto
      · rw [ha, hNr] at hbN; simp only [mem_insert, mem_singleton] at hbN; tauto
      · rw [ha, hNp'] at hbN; simp only [mem_insert, mem_singleton] at hbN; tauto
    set E_C : Finset (Sym2 V) := G.edgeFinset.filter (fun e => ∃ a ∈ C, a ∈ e)
    set G' := G.deleteEdges (E_C : Set (Sym2 V))
    have hdel := delete_closed_component G hb hsub C hclosed
    change G'.IsBridgeless ∧ (∀ v, G'.degree v ≤ 3) ∧
      (∀ v ∈ C, G'.degree v = 0) ∧ (∀ v ∉ C, G'.degree v = G.degree v) ∧
      G'.edgeFinset.card + E_C.card = G.edgeFinset.card at hdel
    obtain ⟨hb', hsub', hdin, hdout, hEcard⟩ := hdel
    have hECpos : 0 < E_C.card := card_pos.mpr
      ⟨s(p, q), mem_filter.mpr ⟨mem_edgeFinset.mpr hpq, p, by simp [C], by simp⟩⟩
    have h3le' : deg3Card G' ≤ 10 := by
      refine le_trans (card_le_card ?_) h3le
      intro a ha; rw [mem_filter] at ha ⊢
      by_cases haC : a ∈ C
      · have := hdin a haC; omega
      · rw [hdout a haC] at ha; exact ha
    obtain ⟨c', hc'⟩ := ih G' (by omega) hb' hsub' h3le'
    let c : Sym2 V → Fin 15 := fun e =>
      if e = s(p, q) ∨ e = s(r, p') then 0
      else if e = s(p, r) ∨ e = s(q, p') then 4
      else if e = s(p, p') ∨ e = s(q, r) then 5
      else c' e
    have hc01 : c s(p, q) = 0 := by simp [c]
    have hc23 : c s(r, p') = 0 := by simp [c]
    have hc02 : c s(p, r) = 4 := by
      have h1 : s(p, r) ≠ s(p, q) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqr.ne.symm h; exact hpq.ne h]
      have h2 : s(p, r) ≠ s(r, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpr.ne h; exact hpp'.ne h]
      simp [c, h1, h2]
    have hc13 : c s(q, p') = 4 := by
      have h1 : s(q, p') ≠ s(p, q) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hpq.ne.symm h; exact hpp'.ne.symm h]
      have h2 : s(q, p') ≠ s(r, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqr.ne h; exact hqp'.ne h]
      simp [c, h1, h2]
    have hc03 : c s(p, p') = 5 := by
      have h1 : s(p, p') ≠ s(p, q) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqp'.ne.symm h; exact hpq.ne h]
      have h2 : s(p, p') ≠ s(r, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpr.ne h; exact hpp'.ne h]
      have h3 : s(p, p') ≠ s(p, r) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hp'x.ne h; exact hpr.ne h]
      have h4 : s(p, p') ≠ s(q, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpq.ne h; exact hpp'.ne h]
      simp [c, h1, h2, h3, h4]
    have hc12 : c s(q, r) = 5 := by
      have h1 : s(q, r) ≠ s(p, q) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hpq.ne.symm h; exact hpr.ne.symm h]
      have h2 : s(q, r) ≠ s(r, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqr.ne h; exact hqp'.ne h]
      have h3 : s(q, r) ≠ s(p, r) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpq.ne.symm h; exact hqr.ne h]
      have h4 : s(q, r) ≠ s(q, p') := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hp'x.ne.symm h; exact hqp'.ne h]
      simp [c, h1, h2, h3, h4]
    refine ⟨c, ?_, ?_⟩
    · intro a ha2; exact absurd ha2 (hdeg2 a)
    · intro a ha3 b d hab had hbd
      by_cases haC : a ∈ C
      · have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
        have hdN : d ∈ G.neighborFinset a := (mem_neighborFinset G a d).mpr had
        simp only [C, mem_insert, mem_singleton] at haC
        rcases haC with ha | ha | ha | ha
        · rw [ha, hNp] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
          rw [ha]
          exact distinct3_colors c (k1 := 0) (k2 := 4) (k3 := 5)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            hc01 hc02 hc03 hbN hdN hbd
        · rw [ha, hNq] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
          rw [ha]
          exact distinct3_colors c (k1 := 0) (k2 := 5) (k3 := 4)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (Eq.trans (congrArg c Sym2.eq_swap) hc01) hc12 hc13 hbN hdN hbd
        · rw [ha, hNr] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
          rw [ha]
          exact distinct3_colors c (k1 := 4) (k2 := 5) (k3 := 0)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (Eq.trans (congrArg c Sym2.eq_swap) hc02) (Eq.trans (congrArg c Sym2.eq_swap) hc12) hc23 hbN hdN hbd
        · rw [ha, hNp'] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
          rw [ha]
          exact distinct3_colors c (k1 := 5) (k2 := 4) (k3 := 0)
            (by decide +kernel) (by decide +kernel) (by decide +kernel)
            (Eq.trans (congrArg c Sym2.eq_swap) hc03) (Eq.trans (congrArg c Sym2.eq_swap) hc13)
            (Eq.trans (congrArg c Sym2.eq_swap) hc23) hbN hdN hbd
      · have hnotC : ∀ y, s(a, y) ≠ s(p, q) ∧ s(a, y) ≠ s(r, p') ∧ s(a, y) ≠ s(p, r) ∧
            s(a, y) ≠ s(q, p') ∧ s(a, y) ≠ s(p, p') ∧ s(a, y) ≠ s(q, r) := fun y => by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact haC (by simp [C]))
        have k1 := hnotC b; have k2 := hnotC d
        simp only [c, k1.1, k1.2.1, k1.2.2.1, k1.2.2.2.1, k1.2.2.2.2.1, k1.2.2.2.2.2,
          k2.1, k2.2.1, k2.2.2.1, k2.2.2.2.1, k2.2.2.2.2.1, k2.2.2.2.2.2, or_self, ↓reduceIte]
        have hnotEC : ∀ y, G.Adj a y → s(a, y) ∉ E_C := fun y hay hmem => by
          have hyC : y ∉ C := fun hy => haC (hclosed y hy a hay.symm)
          rw [mem_filter] at hmem
          obtain ⟨_, z, hz, hze⟩ := hmem
          rcases Sym2.mem_iff.mp hze with rfl | rfl <;> [exact haC hz; exact hyC hz]
        exact hc'.2 a (by rw [hdout a haC]; exact ha3) b d
          (deleteEdges_adj.mpr ⟨hab, hnotEC b hab⟩)
          (deleteEdges_adj.mpr ⟨had, hnotEC d had⟩) hbd
  · -- x ≠ r: K_4 - e gadget {p, q, r, p'} contracted to p with Q = {x, r'}
    have hr'p' : r' ≠ p' := fun hEq => by
      have : r ∈ G.neighborFinset p' := (mem_neighborFinset G p' r).mpr (hEq ▸ hrr'.symm)
      rw [hNp'] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with h | h | h
      · exact hpr.ne.symm h
      · exact hqr.ne.symm h
      · exact hxr h.symm
    have hr'_notK : r' ∉ ({p, q, r, p'} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]
      refine ⟨?_, ?_, hrr'.ne.symm, hr'p'⟩
      · intro h; subst h
        have hcard := card_neighborFinset_eq_degree G r
        rw [hNr, hdr3] at hcard
        have : ({r', q, r'} : Finset V) = {r', q} := by ext z; simp [or_comm]
        rw [this, card_pair hpq.ne] at hcard; omega
      · intro h; subst h
        have hcard := card_neighborFinset_eq_degree G r
        rw [hNr, hdr3] at hcard
        have : ({p, r', r'} : Finset V) = {p, r'} := by ext z; simp
        rw [this, card_pair hpq.ne] at hcard; omega
    have hx_notK : x ∉ ({p, q, r, p'} : Finset V) := by
      simp only [mem_insert, mem_singleton, not_or]; exact ⟨hxp, hxq, hxr, hp'x.ne.symm⟩
    have hp'_ne_r : p' ≠ r := by
      intro hEq'; have hc := card_neighborFinset_eq_degree G p
      rw [hNp, hEq', hdp3] at hc
      have : ({q, r, r} : Finset V) = {q, r} := by ext z; simp
      rw [this, card_pair hqr.ne] at hc; omega
    have hxr' : x ≠ r' := by
      intro hEq; subst hEq
      have hdx3 := hdeg3_of_adj x p' hp'x.symm
      obtain ⟨z, hzp', hzr, hNx⟩ := exists_third_nbr G hdx3 hp'x.symm hrr'.symm hp'_ne_r
      have hxz : G.Adj x z := (mem_neighborFinset G x z).mp (by rw [hNx]; simp)
      have hz_not : z ∉ ({p, q, r, p', x} : Finset V) := by
        simp only [mem_insert, mem_singleton, not_or]
        refine ⟨fun h => ?_, fun h => ?_, hzr, hzp', hxz.ne.symm⟩
        · have : x ∈ G.neighborFinset p := (mem_neighborFinset G p x).mpr (h ▸ hxz.symm)
          rw [hNp] at this; exact hx_notK (by simp only [mem_insert, mem_singleton] at this ⊢; tauto)
        · have : x ∈ G.neighborFinset q := (mem_neighborFinset G q x).mpr (h ▸ hxz.symm)
          rw [hNq] at this; exact hx_notK (by simp only [mem_insert, mem_singleton] at this ⊢; tauto)
      apply cut_ne_one G hb {p, q, r, p', x}
      rw [cut_eq_sum_edges, card_eq_one]
      refine ⟨s(x, z), ?_⟩
      ext e; induction e using Sym2.ind with | _ a b =>
      simp only [mem_filter, mem_edgeFinset, mem_singleton]
      constructor
      · rintro ⟨hab, s, hsS, t, htS, hEq⟩
        have hst : G.Adj s t := by rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hab; exact hab.symm]
        have htN : t ∈ G.neighborFinset s := (mem_neighborFinset G s t).mpr hst
        simp only [mem_insert, mem_singleton, not_or] at hsS htS
        rcases hsS with hs | hs | hs | hs | hs
        · rw [hs, hNp] at htN; simp only [mem_insert, mem_singleton] at htN; tauto
        · rw [hs, hNq] at htN; simp only [mem_insert, mem_singleton] at htN; tauto
        · rw [hs, hNr] at htN; simp only [mem_insert, mem_singleton] at htN; tauto
        · rw [hs, hNp'] at htN; simp only [mem_insert, mem_singleton] at htN; tauto
        · rw [hs, hNx] at htN; simp only [mem_insert, mem_singleton] at htN
          rcases htN with rfl | rfl | rfl
          · exact absurd rfl htS.2.2.2.1
          · exact absurd rfl htS.2.2.1
          · rw [← hs]; exact hEq
      · rintro hEq
        exact ⟨hEq ▸ hxz, x, by simp, z, hz_not, hEq⟩
    let K : Finset V := {p, q, r, p'}
    let Q : Finset V := {x, r'}
    let partner : V → V := fun b => if b = x then p' else r
    have hdisj : Disjoint K Q := by
      rw [Finset.disjoint_right]; intro b hbQ hbK
      simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl <;> [exact hx_notK hbK; exact hr'_notK hbK]
    have hz : p ∈ K := by simp [K]
    have hpartK : ∀ b ∈ Q, partner b ∈ K := by
      intro b hbQ; simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl <;> simp [partner, K, Ne.symm hxr']
    have hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b := by
      intro a haK b hbK
      constructor
      · intro hab
        have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
        simp only [K, mem_insert, mem_singleton] at haK
        rcases haK with rfl | rfl | rfl | rfl
        · rw [hNp] at hbN; simp only [mem_insert, mem_singleton] at hbN
          rcases hbN with rfl | rfl | rfl <;> exact absurd (by simp [K]) hbK
        · rw [hNq] at hbN; simp only [mem_insert, mem_singleton] at hbN
          rcases hbN with rfl | rfl | rfl <;> exact absurd (by simp [K]) hbK
        · rw [hNr] at hbN; simp only [mem_insert, mem_singleton] at hbN
          rcases hbN with rfl | rfl | rfl
          · exact absurd (by simp [K]) hbK
          · exact absurd (by simp [K]) hbK
          · exact ⟨by simp [Q], by simp [partner, Ne.symm hxr']⟩
        · rw [hNp'] at hbN; simp only [mem_insert, mem_singleton] at hbN
          rcases hbN with rfl | rfl | rfl
          · exact absurd (by simp [K]) hbK
          · exact absurd (by simp [K]) hbK
          · exact ⟨by simp [Q], by simp [partner]⟩
      · rintro ⟨hbQ, rfl⟩
        simp only [Q, mem_insert, mem_singleton] at hbQ
        rcases hbQ with rfl | rfl <;> simp [partner, Ne.symm hxr', hp'x, hrr']
    have hQcard : Q.card = 2 := card_pair hxr'
    have hdrop : Q.card < ∑ a ∈ K, G.degree a := by
      have hle : G.degree p ≤ ∑ a ∈ K, G.degree a :=
        single_le_sum (f := fun a => G.degree a) (fun _ _ => Nat.zero_le _) hz
      omega
    have hprops := contractGraph_props G hb hsub K Q p partner hdisj hz hpartK hbdry
      (by omega) (by omega) hdrop
    dsimp only at hprops
    obtain ⟨hb', hsub', hdeg_p', _, hdeg_out, hElt, h3le'⟩ := hprops
    set G' := contractGraph G K Q p hdisj hz
    obtain ⟨c', hc'⟩ := ih G' hElt hb' hsub' (le_trans h3le' h3le)
    set k : Fin 15 := c' s(p, x)
    have hk2 : c' s(p, r') = k :=
      (hc'.1 p (by rw [hdeg_p', hQcard]) x r' (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩))
        (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩))).symm
    have hfin_ne := pr_n k
    let c : Sym2 V → Fin 15 := fun e =>
      if e = s(p', x) ∨ e = s(r, r') ∨ e = s(p, q) then k
      else if e = s(p, p') ∨ e = s(q, r) then n1 k
      else if e = s(q, p') ∨ e = s(p, r) then n2 k
      else c' e
    have hne_rp' : r ≠ p' := hp'_ne_r.symm
    have hp_ne_r' : p ≠ r' := fun h => hr'_notK (by simp [h])
    have hq_ne_r' : q ≠ r' := fun h => hr'_notK (by simp [h])
    have hcp'x : c s(p', x) = k := by simp [c]
    have hcrr' : c s(r, r') = k := by simp [c]
    have hcpq : c s(p, q) = k := by simp [c]
    have hcpp' : c s(p, p') = n1 k := by
      have h1 : s(p, p') ≠ s(p', x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpp'.ne h; exact hxp h.symm]
      have h2 : s(p, p') ≠ s(r, r') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpr.ne h; exact hp_ne_r' h]
      have h3 : s(p, p') ≠ s(p, q) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqp'.ne.symm h; exact hpq.ne h]
      simp [c, h1, h2, h3]
    have hcqr : c s(q, r) = n1 k := by
      have h1 : s(q, r) ≠ s(p', x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqp'.ne h; exact hxq h.symm]
      have h2 : s(q, r) ≠ s(r, r') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqr.ne h; exact hq_ne_r' h]
      have h3 : s(q, r) ≠ s(p, q) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hpq.ne.symm h; exact hpr.ne.symm h]
      simp [c, h1, h2, h3]
    have hcqp' : c s(q, p') = n2 k := by
      have h1 : s(q, p') ≠ s(p', x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqp'.ne h; exact hxq h.symm]
      have h2 : s(q, p') ≠ s(r, r') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hqr.ne h; exact hq_ne_r' h]
      have h3 : s(q, p') ≠ s(p, q) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hpq.ne.symm h; exact hpp'.ne.symm h]
      have h4 : s(q, p') ≠ s(p, p') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpq.ne.symm h; exact hqp'.ne h]
      have h5 : s(q, p') ≠ s(q, r) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hne_rp' h.symm; exact hqr.ne h]
      simp [c, h1, h2, h3, h4, h5]
    have hcpr : c s(p, r) = n2 k := by
      have h1 : s(p, r) ≠ s(p', x) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpp'.ne h; exact hxp h.symm]
      have h2 : s(p, r) ≠ s(r, r') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpr.ne h; exact hp_ne_r' h]
      have h3 : s(p, r) ≠ s(p, q) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hqr.ne.symm h; exact hpq.ne h]
      have h4 : s(p, r) ≠ s(p, p') := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hne_rp' h; exact hpp'.ne h]
      have h5 : s(p, r) ≠ s(q, r) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact hpq.ne h; exact hpr.ne h]
      simp [c, h1, h2, h3, h4, h5]
    refine ⟨c, lift_contract_coloring G K Q p partner hdisj hz hbdry hdeg_out c' c hc' ?_ ?_ ?_ ?_⟩
    · intro a b _ haK hbK
      have hne : s(a, b) ≠ s(p', x) ∧ s(a, b) ≠ s(r, r') ∧ s(a, b) ≠ s(p, q) ∧
          s(a, b) ≠ s(p, p') ∧ s(a, b) ≠ s(q, r) ∧ s(a, b) ≠ s(q, p') ∧ s(a, b) ≠ s(p, r) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])])
      simp [c, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2]
    · intro b hbQ; simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl
      · simp [partner, hcp'x, k]
      · simp [partner, Ne.symm hxr', hcrr', hk2]
    · intro a _ ha2; exact absurd ha2 (hdeg2 a)
    · intro a haK _ b d hab had hbd
      have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      have hdN : d ∈ G.neighborFinset a := (mem_neighborFinset G a d).mpr had
      simp only [K, mem_insert, mem_singleton] at haK
      rcases haK with ha | ha | ha | ha
      · rw [ha, hNp] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
        rw [ha]
        exact distinct3_colors c hfin_ne.2.1 hfin_ne.1 hfin_ne.2.2.symm hcpq hcpr hcpp' hbN hdN hbd
      · rw [ha, hNq] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
        rw [ha]
        exact distinct3_colors c hfin_ne.1 hfin_ne.2.1 hfin_ne.2.2
          (by rw [Sym2.eq_swap]; exact hcpq) hcqr hcqp' hbN hdN hbd
      · rw [ha, hNr] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
        rw [ha]
        exact distinct3_colors c hfin_ne.2.2.symm hfin_ne.2.1.symm hfin_ne.1.symm
          (by rw [Sym2.eq_swap]; exact hcpr) (by rw [Sym2.eq_swap]; exact hcqr) hcrr' hbN hdN hbd
      · rw [ha, hNp'] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
        rw [ha]
        exact distinct3_colors c hfin_ne.2.2 hfin_ne.1.symm hfin_ne.2.1.symm
          (by rw [Sym2.eq_swap]; exact hcpp') (by rw [Sym2.eq_swap]; exact hcqp') hcp'x hbN hdN hbd

private lemma step_tri_distinct (G : SimpleGraph V) [DecidableRel G.Adj]
    (hb : G.IsBridgeless) (hsub : ∀ v, G.degree v ≤ 3) (h3le : deg3Card G ≤ 10)
    (ih : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 10 → ∃ c : Sym2 V → Fin 15, ValidColoring G' c)
    (hdeg2 : ∀ v : V, G.degree v ≠ 2)
    (u v w u' v' w' : V) (huv : G.Adj u v) (hvw : G.Adj v w) (huw : G.Adj u w)
    (hdu3 : G.degree u = 3) (hdv3 : G.degree v = 3) (hdw3 : G.degree w = 3)
    (hu'v : u' ≠ v) (hu'w : u' ≠ w) (hNu : G.neighborFinset u = {v, w, u'})
    (hv'u : v' ≠ u) (hv'w : v' ≠ w) (hNv : G.neighborFinset v = {u, w, v'})
    (hw'u : w' ≠ u) (hw'v : w' ≠ v) (hNw : G.neighborFinset w = {u, v, w'})
    (h12 : u' ≠ v') (h13 : u' ≠ w') (h23 : v' ≠ w') :
    ∃ c : Sym2 V → Fin 15, ValidColoring G c := by
  classical
  have huu' : G.Adj u u' := (mem_neighborFinset G u u').mp (by rw [hNu]; simp)
  have hvv' : G.Adj v v' := (mem_neighborFinset G v v').mp (by rw [hNv]; simp)
  have hww' : G.Adj w w' := (mem_neighborFinset G w w').mp (by rw [hNw]; simp)
  let K : Finset V := {u, v, w}
  let Q : Finset V := {u', v', w'}
  let partner : V → V := fun q => if q = u' then u else if q = v' then v else w
  have hdisj : Disjoint K Q := by
    rw [Finset.disjoint_left]; intro a haK haQ
    simp only [K, Q, mem_insert, mem_singleton] at haK haQ
    rcases haK with rfl | rfl | rfl <;> rcases haQ with rfl | rfl | rfl
    · exact huu'.ne rfl
    · exact hv'u rfl
    · exact hw'u rfl
    · exact hu'v.symm rfl
    · exact hvv'.ne rfl
    · exact hw'v rfl
    · exact hu'w.symm rfl
    · exact hv'w.symm rfl
    · exact hww'.ne rfl
  have hz : u ∈ K := by simp [K]
  have hpartK : ∀ q ∈ Q, partner q ∈ K := by
    intro q hq; simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> simp [partner, K, Ne.symm h12, Ne.symm h13, Ne.symm h23]
  have hbdry : ∀ a ∈ K, ∀ b ∉ K, G.Adj a b ↔ b ∈ Q ∧ a = partner b := by
    intro a haK b hbK
    constructor
    · intro hab
      have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
      simp only [K, mem_insert, mem_singleton] at haK
      rcases haK with rfl | rfl | rfl
      · rw [hNu] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner]⟩
      · rw [hNv] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner, Ne.symm h12]⟩
      · rw [hNw] at hbN; simp only [mem_insert, mem_singleton] at hbN
        rcases hbN with rfl | rfl | rfl
        · exact absurd (by simp [K]) hbK
        · exact absurd (by simp [K]) hbK
        · exact ⟨by simp [Q], by simp [partner, Ne.symm h13, Ne.symm h23]⟩
    · rintro ⟨hbQ, rfl⟩
      simp only [Q, mem_insert, mem_singleton] at hbQ
      rcases hbQ with rfl | rfl | rfl <;> simp [partner, Ne.symm h12, Ne.symm h13, Ne.symm h23, huu', hvv', hww']
  have hQcard : Q.card = 3 := by
    rw [card_insert_of_notMem, card_pair h23]; simp [h12, h13]
  have hdrop : Q.card < ∑ a ∈ K, G.degree a := by
    have hKsum : ∑ a ∈ K, G.degree a = G.degree u + G.degree v + G.degree w := by
      rw [show K = insert u (insert v {w}) from rfl, sum_insert, sum_insert, sum_singleton]
      · omega
      · simp [hvw.ne]
      · simp [huv.ne, huw.ne]
    omega
  have hprops := contractGraph_props G hb hsub K Q u partner hdisj hz hpartK hbdry
    (by omega) (fun _ => ⟨u, hz, hdu3⟩) hdrop
  dsimp only at hprops
  obtain ⟨hb', hsub', hdeg_u', _, hdeg_out, hElt, h3le'⟩ := hprops
  set G' := contractGraph G K Q u hdisj hz
  obtain ⟨c', hc'⟩ := ih G' hElt hb' hsub' (le_trans h3le' h3le)
  set k1 : Fin 15 := c' s(u, u')
  set k2 : Fin 15 := c' s(u, v')
  set k3 : Fin 15 := c' s(u, w')
  have hk12 : PR k1 k2 := hc'.2 u (by rw [hdeg_u', hQcard]) u' v'
    (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) h12
  have hk13 : PR k1 k3 := hc'.2 u (by rw [hdeg_u', hQcard]) u' w'
    (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) h13
  have hk23 : PR k2 k3 := hc'.2 u (by rw [hdeg_u', hQcard]) v' w'
    (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) (Or.inr (Or.inl ⟨rfl, by simp [Q]⟩)) h23
  let c : Sym2 V → Fin 15 := fun e =>
    if e = s(u, u') ∨ e = s(v, w) then k1
    else if e = s(v, v') ∨ e = s(u, w) then k2
    else if e = s(w, w') ∨ e = s(u, v) then k3
    else c' e
  have hcuu' : c s(u, u') = k1 := by simp [c]
  have hcvw : c s(v, w) = k1 := by simp [c]
  have hcvv' : c s(v, v') = k2 := by
    have h1 : s(v, v') ≠ s(u, u') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huv.ne.symm h; exact hu'v h.symm]
    have h2 : s(v, v') ≠ s(v, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hv'w h; exact hvw.ne h]
    simp [c, h1, h2]
  have hcuw : c s(u, w) = k2 := by
    have h1 : s(u, w) ≠ s(u, u') := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'w h.symm; exact huu'.ne h]
    have h2 : s(u, w) ≠ s(v, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huv.ne h; exact huw.ne h]
    simp [c, h1, h2]
  have hcww' : c s(w, w') = k3 := by
    have h1 : s(w, w') ≠ s(u, u') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huw.ne.symm h; exact hu'w h.symm]
    have h2 : s(w, w') ≠ s(v, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hvw.ne.symm h; exact hw'v h]
    have h3 : s(w, w') ≠ s(v, v') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact hvw.ne.symm h; exact hw'v h]
    have h4 : s(w, w') ≠ s(u, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> [exact huw.ne.symm h; exact hw'u h]
    simp [c, h1, h2, h3, h4]
  have hcuv : c s(u, v) = k3 := by
    have h1 : s(u, v) ≠ s(u, u') := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hu'v h.symm; exact huu'.ne h]
    have h2 : s(u, v) ≠ s(v, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huv.ne h; exact huw.ne h]
    have h3 : s(u, v) ≠ s(v, v') := by intro h; rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨h, _⟩ <;> [exact huv.ne h; exact hv'u.symm h]
    have h4 : s(u, v) ≠ s(u, w) := by intro h; rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h, _⟩ <;> [exact hvw.ne h; exact huw.ne h]
    simp [c, h1, h2, h3, h4]
  refine ⟨c, lift_contract_coloring G K Q u partner hdisj hz hbdry hdeg_out c' c hc' ?_ ?_ ?_ ?_⟩
  · intro a b _ haK hbK
    have hne : s(a, b) ≠ s(u, u') ∧ s(a, b) ≠ s(v, w) ∧ s(a, b) ≠ s(v, v') ∧
        s(a, b) ≠ s(u, w) ∧ s(a, b) ≠ s(w, w') ∧ s(a, b) ≠ s(u, v) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> [exact haK (by simp [K]); exact hbK (by simp [K])])
    simp [c, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  · intro q hq; simp only [Q, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · simp [partner, hcuu', k1]
    · simp [partner, Ne.symm h12, hcvv', k2]
    · simp [partner, Ne.symm h13, Ne.symm h23, hcww', k3]
  · intro a _ ha2; exact absurd ha2 (hdeg2 a)
  · intro a haK _ b d hab had hbd
    have hbN : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
    have hdN : d ∈ G.neighborFinset a := (mem_neighborFinset G a d).mpr had
    simp only [K, mem_insert, mem_singleton] at haK
    rcases haK with ha | ha | ha
    · rw [ha, hNu] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
      rw [ha]
      exact distinct3_colors c hk23.symm hk13.symm hk12.symm hcuv hcuw hcuu' hbN hdN hbd
    · rw [ha, hNv] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
      rw [ha]
      exact distinct3_colors c hk13.symm hk23.symm hk12
        (by rw [Sym2.eq_swap]; exact hcuv) hcvw hcvv' hbN hdN hbd
    · rw [ha, hNw] at hbN hdN; simp only [mem_insert, mem_singleton] at hbN hdN
      rw [ha]
      exact distinct3_colors c hk12.symm hk23 hk13
        (by rw [Sym2.eq_swap]; exact hcuw) (by rw [Sym2.eq_swap]; exact hcvw) hcww' hbN hdN hbd

private lemma step_tf_cubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (h3le : deg3Card G ≤ 10) (hdeg2 : ∀ v : V, G.degree v ≠ 2)
    (h03 : ∀ v, G.degree v = 0 ∨ G.degree v = 3)
    (htri : ∀ u v w : V, G.Adj u v → G.Adj v w → ¬ G.Adj u w) :
    ∃ c : Sym2 V → Fin 15, ValidColoring G c := by
  classical
  let U : Set V := {v | G.degree v = 3}
  let GU : SimpleGraph U := G.induce U
  have hUclosed : ∀ a b, G.Adj a b → (G.degree a = 3 ↔ G.degree b = 3) := by
    intro a b hab
    have ha : G.degree a = 3 := by
      rcases h03 a with h | h
      · exfalso; have : 0 < G.degree a := by
          rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨b, (mem_neighborFinset G a b).mpr hab⟩
        omega
      · exact h
    have hb' : G.degree b = 3 := by
      rcases h03 b with h | h
      · exfalso; have : 0 < G.degree b := by
          rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨a, (mem_neighborFinset G b a).mpr hab.symm⟩
        omega
      · exact h
    exact iff_of_true ha hb'
  have hGU_reg : ∀ x : U, GU.degree x = 3 := by
    intro x
    rw [OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3.degree_induce_of_closed
      G (fun v => G.degree v = 3) hUclosed x]
    exact x.2
  have hGU_tf : ∀ a b c : U, GU.Adj a b → GU.Adj b c → ¬ GU.Adj a c :=
    fun a b c h1 h2 => htri a.1 b.1 c.1 h1 h2
  have hUcard_eq : Fintype.card U = deg3Card G := by
    simp [U, deg3Card, Fintype.card_subtype]
  have hUeven : Even (Fintype.card U) := by
    have hs := GU.sum_degrees_eq_twice_card_edges
    simp only [hGU_reg, sum_const, card_univ, smul_eq_mul] at hs
    rw [Nat.even_iff]; omega
  have hGU_color : ∃ cU : Sym2 U → Fin 15, ∀ v u w, GU.Adj v u → GU.Adj v w → u ≠ w →
      PR (cU s(v, u)) (cU s(v, w)) := by
    have hle8 : Fintype.card U ≤ 10 := hUcard_eq ▸ h3le
    obtain ⟨k, hk⟩ := hUeven
    refine color_tf_cubic GU hGU_reg hGU_tf ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  obtain ⟨cU, hcU⟩ := hGU_color
  let c : Sym2 V → Fin 15 :=
    Sym2.lift ⟨fun a b =>
      if ha : G.degree a = 3 then
        if hb' : G.degree b = 3 then cU s(⟨a, ha⟩, ⟨b, hb'⟩) else 0
      else 0,
      by intro a b; by_cases ha : G.degree a = 3 <;> by_cases hb' : G.degree b = 3
         · simp only [ha, hb', ↓reduceDIte]; rw [Sym2.eq_swap]
         · simp only [ha, hb', ↓reduceDIte]
         · simp only [ha, hb', ↓reduceDIte]
         · simp only [ha, hb', ↓reduceDIte]⟩
  refine ⟨c, ?_, ?_⟩
  · intro v hv2; exact absurd hv2 (hdeg2 v)
  · intro v hv3 u w huv hvw huw
    have hu3 : G.degree u = 3 := (hUclosed v u huv).mp hv3
    have hw3 : G.degree w = 3 := (hUclosed v w hvw).mp hv3
    have h1 : c s(v, u) = cU s(⟨v, hv3⟩, ⟨u, hu3⟩) := by simp [c, hv3, hu3]
    have h2 : c s(v, w) = cU s(⟨v, hv3⟩, ⟨w, hw3⟩) := by simp [c, hv3, hw3]
    rw [h1, h2]
    exact hcU ⟨v, hv3⟩ ⟨u, hu3⟩ ⟨w, hw3⟩ huv hvw
      (fun h => huw (congrArg Subtype.val h))


/-- Main inductive theorem: every bridgeless simple subcubic graph with at most 10 vertices of
degree 3 has a valid 3-coloring. -/
theorem exists_validColoring :
    ∀ (n : ℕ) (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card = n → G.IsBridgeless → (∀ v, G.degree v ≤ 3) → deg3Card G ≤ 10 →
        ∃ c : Sym2 V → Fin 15, ValidColoring G c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ G _ hn hb hsub h3le
  classical
  have ihV : ∀ (G' : SimpleGraph V) [DecidableRel G'.Adj],
      G'.edgeFinset.card < G.edgeFinset.card → G'.IsBridgeless →
      (∀ v, G'.degree v ≤ 3) → deg3Card G' ≤ 10 → ∃ c : Sym2 V → Fin 15, ValidColoring G' c :=
    fun G' _ hlt => ih G'.edgeFinset.card (hn ▸ hlt) V G' rfl
  by_cases hdeg2 : ∃ v : V, G.degree v = 2
  · obtain ⟨v, hv2⟩ := hdeg2
    obtain ⟨u, w, huw, hNv⟩ := exists_two_nbrs G hv2
    have hvu : G.Adj v u := (mem_neighborFinset G v u).mp (by rw [hNv]; simp)
    have hvw : G.Adj v w := (mem_neighborFinset G v w).mp (by rw [hNv]; simp)
    have hvnbr : ∀ z, G.Adj v z ↔ z = u ∨ z = w := by
      intro z; rw [← mem_neighborFinset, hNv]; simp
    have hdu2 : 2 ≤ G.degree u := by
      have hne1 := degree_ne_one G hb u
      have hpos : 0 < G.degree u := by
        rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨v, (mem_neighborFinset G u v).mpr hvu.symm⟩
      omega
    have hdw2 : 2 ≤ G.degree w := by
      have hne1 := degree_ne_one G hb w
      have hpos : 0 < G.degree w := by
        rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨v, (mem_neighborFinset G w v).mpr hvw.symm⟩
      omega
    by_cases hadj_uw : G.Adj u w
    · by_cases hboth3 : G.degree u = 3 ∧ G.degree w = 3
      · obtain ⟨u', hu'v, hu'w, hNu⟩ := exists_third_nbr G hboth3.1 hvu.symm hadj_uw hvw.ne
        obtain ⟨w', hw'v, hw'u, hNw⟩ := exists_third_nbr G hboth3.2 hvw.symm hadj_uw.symm hvu.ne
        have huu' : G.Adj u u' := (mem_neighborFinset G u u').mp (by rw [hNu]; simp)
        have hww' : G.Adj w w' := (mem_neighborFinset G w w').mp (by rw [hNw]; simp)
        by_cases hu'w' : u' = w'
        · subst hu'w'
          exact step_deg2_tri_k4e G hb hsub h3le ihV v u w u' hv2 huw hNv hvu hvw hvnbr hboth3
            hu'v hu'w hNu hNw huu' hww'
        · exact step_deg2_tri_contract G hb hsub h3le ihV v u w u' w' hv2 huw hNv hvu hvw hvnbr hboth3
            hu'v hu'w hNu hw'v hw'u hNw huu' hww' hu'w'
      · exact step_deg2_tri_k3 G hb hsub h3le ihV v u w hv2 huw hNv hvu hvw hdu2 hdw2 hadj_uw hboth3
    · exact step_deg2_nonadj G hb hsub h3le ihV v u w hv2 huw hvu hvw hvnbr hdu2 hadj_uw
  · push Not at hdeg2
    have h03 : ∀ v, G.degree v = 0 ∨ G.degree v = 3 := by
      intro v; have := hsub v; have := degree_ne_one G hb v; have := hdeg2 v; omega
    by_cases htri : ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj u w
    · obtain ⟨u, v, w, huv, hvw, huw⟩ := htri
      have hdeg3_of_adj : ∀ a b, G.Adj a b → G.degree a = 3 := by
        intro a b hab
        rcases h03 a with h | h
        · exfalso; have : 0 < G.degree a := by
            rw [← card_neighborFinset_eq_degree]; exact card_pos.mpr ⟨b, (mem_neighborFinset G a b).mpr hab⟩
          omega
        · exact h
      have hdu3 := hdeg3_of_adj u v huv
      have hdv3 := hdeg3_of_adj v u huv.symm
      have hdw3 := hdeg3_of_adj w u huw.symm
      obtain ⟨u', hu'v, hu'w, hNu⟩ := exists_third_nbr G hdu3 huv huw hvw.ne
      obtain ⟨v', hv'u, hv'w, hNv⟩ := exists_third_nbr G hdv3 huv.symm hvw huw.ne
      obtain ⟨w', hw'u, hw'v, hNw⟩ := exists_third_nbr G hdw3 huw.symm hvw.symm huv.ne
      by_cases h12 : u' = v'
      · exact step_tri_coinc G hb hsub h3le ihV hdeg2 hdeg3_of_adj u v w u' w' huv hvw huw
          hdu3 hdv3 hdw3 hNu (h12 ▸ hNv) hNw
      by_cases h13 : u' = w'
      · exact step_tri_coinc G hb hsub h3le ihV hdeg2 hdeg3_of_adj u w v u' v' huw hvw.symm huv
          hdu3 hdw3 hdv3 (by rw [hNu]; ext z; simp only [mem_insert, mem_singleton]; tauto)
          (h13 ▸ hNw) hNv
      by_cases h23 : v' = w'
      · exact step_tri_coinc G hb hsub h3le ihV hdeg2 hdeg3_of_adj v w u v' u' hvw huw.symm huv.symm
          hdv3 hdw3 hdu3 (by rw [hNv]; ext z; simp only [mem_insert, mem_singleton]; tauto)
          (by rw [hNw, ← h23]; ext z; simp only [mem_insert, mem_singleton]; tauto) hNu
      exact step_tri_distinct G hb hsub h3le ihV hdeg2 u v w u' v' w' huv hvw huw
        hdu3 hdv3 hdw3 hu'v hu'w hNu hv'u hv'w hNv hw'u hw'v hNw h12 h13 h23
    · push Not at htri
      exact step_tf_cubic G h3le hdeg2 h03 htri

end Induction

end OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H2

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3.H2 := by
  intro V _ _ G _ _ hb h23 h10 _
  have hsub : ∀ v, G.degree v ≤ 3 := fun v => by rcases h23 v with h | h <;> omega
  obtain ⟨c, hc⟩ := OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H2.exists_validColoring
    G.edgeFinset.card V G rfl hb hsub h10.le
  exact ⟨c, fun K hK v => OMA.P_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H2_R3_H2.pullback_of_validColoring
    G hb hsub c hc K hK v⟩
