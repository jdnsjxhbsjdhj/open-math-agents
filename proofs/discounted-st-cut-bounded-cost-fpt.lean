import OMAStatements.S_discounted_st_cut_bounded_cost_fpt
import Mathlib

/-!
Credit: @asieke
-/

namespace DiscountedCutProof

open OMA.S_discounted_st_cut_bounded_cost_fpt

/-! ### Step 1: Universal K₄-Join Padding -/

def k4InternalEdges (n : ℕ) : List (ℕ × ℕ) :=
  [(n, n + 1), (n, n + 2), (n, n + 3), (n + 1, n + 2), (n + 1, n + 3), (n + 2, n + 3)]

def pushCrossLoop (n : ℕ) : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, acc => acc
  | u + 1, acc => pushCrossLoop n u ([(u, n), (u, n + 1), (u, n + 2), (u, n + 3)] ++ acc)

def paddedEdges (I : CliqueInput) : List (ℕ × ℕ) :=
  pushCrossLoop I.numVerts I.numVerts (k4InternalEdges I.numVerts ++ I.edgeList)

def padClique (I : CliqueInput) : CliqueInput where
  numVerts := I.numVerts + 4
  edgeList := paddedEdges I
  k₀ := I.k₀ + 4

lemma length_pushCrossLoop (n rem : ℕ) (acc : List (ℕ × ℕ)) :
    (pushCrossLoop n rem acc).length = 4 * rem + acc.length := by
  induction rem generalizing acc with
  | zero => simp [pushCrossLoop]
  | succ u ih =>
    simp only [pushCrossLoop, ih, List.length_append, List.length_cons, List.length_nil]
    omega

lemma length_paddedEdges (I : CliqueInput) :
    (paddedEdges I).length = 4 * I.numVerts + 6 + I.edgeList.length := by
  simp only [paddedEdges, length_pushCrossLoop, List.length_append, k4InternalEdges,
    List.length_cons, List.length_nil]
  omega

lemma mem_pushCrossLoop (n rem : ℕ) (acc : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    e ∈ pushCrossLoop n rem acc ↔
      e ∈ acc ∨ ∃ u < rem, e = (u, n) ∨ e = (u, n + 1) ∨ e = (u, n + 2) ∨ e = (u, n + 3) := by
  induction rem generalizing acc with
  | zero => simp [pushCrossLoop]
  | succ r ih =>
    rw [pushCrossLoop, ih, List.mem_append]
    constructor
    · rintro ((h | h) | ⟨u, hu, h⟩)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        exact Or.inr ⟨r, by omega, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, by omega, h⟩
    · rintro (h | ⟨u, hu, h⟩)
      · exact Or.inl (Or.inr h)
      · by_cases hur : u = r
        · subst hur
          refine Or.inl (Or.inl ?_)
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          exact h
        · exact Or.inr ⟨u, by omega, h⟩

lemma nodup_pushCrossLoop (n rem : ℕ) (acc : List (ℕ × ℕ))
    (hrem : rem ≤ n) (hnd : (acc.map (fun e => s(e.1, e.2))).Nodup)
    (hdisj : ∀ e ∈ acc, ¬ (e.1 < rem ∧ n ≤ e.2) ∧ ¬ (e.2 < rem ∧ n ≤ e.1)) :
    ((pushCrossLoop n rem acc).map (fun e => s(e.1, e.2))).Nodup := by
  induction rem generalizing acc with
  | zero => simpa [pushCrossLoop] using hnd
  | succ r ih =>
    rw [pushCrossLoop]
    apply ih
    · omega
    · rw [List.map_append, List.nodup_append]
      refine ⟨?_, hnd, ?_⟩
      · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true, not_or]
        repeat' constructor
        all_goals (intro h; first | (rcases h with ⟨_, _⟩; omega) | omega)
      · intro x hx1 y hy2 heq
        rw [List.mem_map] at hx1 hy2
        rcases hx1 with ⟨e1, he1, rfl⟩
        rcases hy2 with ⟨e2, he2, rfl⟩
        rw [Sym2.eq_iff] at heq
        have h2 := hdisj e2 he2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl <;>
          rcases heq with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ <;> dsimp only at h1 h2' <;> omega
    · intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
      · have h := hdisj e he
        omega

lemma padClique_valid {I : CliqueInput} (hI : I.Valid) : (padClique I).Valid := by
  constructor
  · intro e he
    simp only [padClique, paddedEdges, mem_pushCrossLoop, List.mem_append] at he
    rcases he with (he | he) | ⟨u, hu, he⟩
    · simp only [k4InternalEdges, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [padClique] <;> omega
    · have h := hI.1 e he
      dsimp [padClique]
      omega
    · rcases he with rfl | rfl | rfl | rfl <;> dsimp [padClique] <;> omega
  · dsimp [padClique, paddedEdges]
    apply nodup_pushCrossLoop I.numVerts I.numVerts _ (le_refl _)
    · rw [List.map_append, List.nodup_append]
      refine ⟨?_, hI.2, ?_⟩
      · simp only [k4InternalEdges, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true, not_or]
        repeat' constructor
        all_goals (intro h; first | (rcases h with ⟨_, _⟩; omega) | omega)
      · intro x hx1 y hy2 heq
        rw [List.mem_map] at hx1 hy2
        rcases hx1 with ⟨e1, he1, rfl⟩
        rcases hy2 with ⟨e2, he2, rfl⟩
        rw [Sym2.eq_iff] at heq
        have h2 := hI.1 e2 he2
        simp only [k4InternalEdges, List.mem_cons, List.not_mem_nil, or_false] at he1
        rcases he1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only at ha hb <;> omega
    · intro e he
      rw [List.mem_append] at he
      rcases he with he | he
      · simp only [k4InternalEdges, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
      · have h := hI.1 e he
        omega

lemma mem_paddedEdges_low {I : CliqueInput} {a b : ℕ}
    (ha : a < I.numVerts) (hb : b < I.numVerts) :
    (a, b) ∈ paddedEdges I ↔ (a, b) ∈ I.edgeList := by
  simp only [paddedEdges, mem_pushCrossLoop, List.mem_append]
  constructor
  · rintro ((h | h) | ⟨u, hu, h⟩)
    · simp only [k4InternalEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      omega
    · exact h
    · simp only [Prod.mk.injEq] at h
      omega
  · intro h
    exact Or.inl (Or.inr h)

lemma padClique_adj_low {I : CliqueInput} {x y : Fin (padClique I).numVerts}
    (hx : x.val < I.numVerts) (hy : y.val < I.numVerts) :
    (padClique I).toSimpleGraph.Adj x y ↔
      I.toSimpleGraph.Adj ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
  simp only [CliqueInput.toSimpleGraph, SimpleGraph.fromRel_adj, ne_eq, Fin.ext_iff]
  change (¬ x.val = y.val ∧ ((x.val, y.val) ∈ paddedEdges I ∨ (y.val, x.val) ∈ paddedEdges I)) ↔ _
  rw [mem_paddedEdges_low hx hy, mem_paddedEdges_low hy hx]

lemma padClique_adj_high {I : CliqueInput} {x y : Fin (padClique I).numVerts}
    (hne : x ≠ y) (hhigh : I.numVerts ≤ x.val ∨ I.numVerts ≤ y.val) :
    (padClique I).toSimpleGraph.Adj x y := by
  simp only [CliqueInput.toSimpleGraph, SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  change (x.val, y.val) ∈ paddedEdges I ∨ (y.val, x.val) ∈ paddedEdges I
  simp only [paddedEdges, mem_pushCrossLoop, List.mem_append, k4InternalEdges,
    List.mem_cons, List.not_mem_nil, or_false]
  have hxlt : x.val < I.numVerts + 4 := x.isLt
  have hylt : y.val < I.numVerts + 4 := y.isLt
  have hneval : x.val ≠ y.val := fun h => hne (Fin.ext h)
  by_cases hxl : x.val < I.numVerts
  · have hyl : I.numVerts ≤ y.val := by omega
    left; right
    refine ⟨x.val, hxl, ?_⟩
    have hyc : y.val = I.numVerts ∨ y.val = I.numVerts + 1 ∨
        y.val = I.numVerts + 2 ∨ y.val = I.numVerts + 3 := by omega
    rcases hyc with hyc | hyc | hyc | hyc <;> simp [hyc]
  · by_cases hyl : y.val < I.numVerts
    · right; right
      refine ⟨y.val, hyl, ?_⟩
      have hxc : x.val = I.numVerts ∨ x.val = I.numVerts + 1 ∨
          x.val = I.numVerts + 2 ∨ x.val = I.numVerts + 3 := by omega
      rcases hxc with hxc | hxc | hxc | hxc <;> simp [hxc]
    · have hxc : x.val = I.numVerts ∨ x.val = I.numVerts + 1 ∨
          x.val = I.numVerts + 2 ∨ x.val = I.numVerts + 3 := by omega
      have hyc : y.val = I.numVerts ∨ y.val = I.numVerts + 1 ∨
          y.val = I.numVerts + 2 ∨ y.val = I.numVerts + 3 := by omega
      rcases hxc with hxc | hxc | hxc | hxc <;> rcases hyc with hyc | hyc | hyc | hyc
      all_goals try omega
      all_goals simp [hxc, hyc]

lemma hasClique_padClique_iff {I : CliqueInput} :
    I.HasClique ↔ (padClique I).HasClique := by
  let emb : Fin I.numVerts ↪ Fin (padClique I).numVerts :=
    ⟨fun u => ⟨u.val, by dsimp [padClique]; omega⟩,
     fun u v h => Fin.ext (by simpa [Fin.ext_iff] using h)⟩
  let a0 : Fin (padClique I).numVerts := ⟨I.numVerts, by dsimp [padClique]; omega⟩
  let a1 : Fin (padClique I).numVerts := ⟨I.numVerts + 1, by dsimp [padClique]; omega⟩
  let a2 : Fin (padClique I).numVerts := ⟨I.numVerts + 2, by dsimp [padClique]; omega⟩
  let a3 : Fin (padClique I).numVerts := ⟨I.numVerts + 3, by dsimp [padClique]; omega⟩
  let apex : Finset (Fin (padClique I).numVerts) := {a0, a1, a2, a3}
  have hapex_card : apex.card = 4 := by
    have h01 : a0 ≠ a1 := by simp [a0, a1, Fin.ext_iff]
    have h02 : a0 ≠ a2 := by simp [a0, a2, Fin.ext_iff]
    have h03 : a0 ≠ a3 := by simp [a0, a3, Fin.ext_iff]
    have h12 : a1 ≠ a2 := by simp [a1, a2, Fin.ext_iff]
    have h13 : a1 ≠ a3 := by simp [a1, a3, Fin.ext_iff]
    have h23 : a2 ≠ a3 := by simp [a2, a3, Fin.ext_iff]
    simp [apex, h01, h02, h03, h12, h13, h23]
  have hapex_ge : ∀ x ∈ apex, I.numVerts ≤ x.val := by
    intro x hx
    simp only [apex, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> dsimp [a0, a1, a2, a3] <;> omega
  constructor
  · rintro ⟨S, hS_clq, hS_card⟩
    refine ⟨S.map emb ∪ apex, ?_, ?_⟩
    · intro x hx y hy hne
      by_cases hxl : x.val < I.numVerts
      · by_cases hyl : y.val < I.numVerts
        · rw [padClique_adj_low hxl hyl]
          have hxS : (⟨x.val, hxl⟩ : Fin I.numVerts) ∈ S := by
            rcases Finset.mem_union.mp hx with hx1 | hx2
            · rcases Finset.mem_map.mp hx1 with ⟨u, hu, rfl⟩
              exact hu
            · have := hapex_ge x hx2; omega
          have hyS : (⟨y.val, hyl⟩ : Fin I.numVerts) ∈ S := by
            rcases Finset.mem_union.mp hy with hy1 | hy2
            · rcases Finset.mem_map.mp hy1 with ⟨v, hv, rfl⟩
              exact hv
            · have := hapex_ge y hy2; omega
          exact hS_clq hxS hyS (fun h => hne (Fin.ext (by simpa [Fin.ext_iff] using h)))
        · exact padClique_adj_high hne (Or.inr (by omega))
      · exact padClique_adj_high hne (Or.inl (by omega))
    · have hdisj : Disjoint (S.map emb) apex := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
        have hge := hapex_ge (emb u) hx2
        have hlt : (emb u).val < I.numVerts := u.isLt
        omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, hS_card, hapex_card]
      rfl
  · rintro ⟨S', hS'_clq, hS'_card⟩
    let S_low := S'.filter (fun x : Fin (padClique I).numVerts => x.val < I.numVerts)
    let S_high := S'.filter (fun x : Fin (padClique I).numVerts => ¬ (x.val < I.numVerts))
    have hsplit : S_low.card + S_high.card = I.k₀ + 4 := by
      have h := Finset.card_filter_add_card_filter_not (s := S')
        (p := fun x : Fin (padClique I).numVerts => x.val < I.numVerts)
      rw [hS'_card] at h
      exact h
    have hhigh_sub : S_high ⊆ apex := by
      intro x hx
      have hge : ¬ x.val < I.numVerts := (Finset.mem_filter.mp hx).2
      have hlt : x.val < I.numVerts + 4 := x.isLt
      simp only [apex, Finset.mem_insert, Finset.mem_singleton, a0, a1, a2, a3, Fin.ext_iff]
      omega
    have hhigh_le : S_high.card ≤ 4 := (Finset.card_le_card hhigh_sub).trans_eq hapex_card
    have hlow_ge : I.k₀ ≤ S_low.card := by omega
    let S0 : Finset (Fin I.numVerts) := Finset.univ.filter (fun u : Fin I.numVerts => emb u ∈ S_low)
    have hS0_map : S0.map emb = S_low := by
      ext x
      simp only [Finset.mem_map, S0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact hu
      · intro hx
        have hlt : x.val < I.numVerts := (Finset.mem_filter.mp hx).2
        refine ⟨⟨x.val, hlt⟩, ?_, rfl⟩
        exact hx
    have hS0_card : I.k₀ ≤ S0.card := by
      rw [← Finset.card_map emb, hS0_map]
      exact hlow_ge
    obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hS0_card
    refine ⟨S, ?_, hS_card⟩
    intro u hu v hv hne
    have hu' : emb u ∈ S' := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS_sub hu)).2).1
    have hv' : emb v ∈ S' := (Finset.mem_filter.mp (Finset.mem_filter.mp (hS_sub hv)).2).1
    have hne' : emb u ≠ emb v := fun h => hne (emb.injective h)
    have hadj := hS'_clq hu' hv' hne'
    exact (padClique_adj_low u.isLt v.isLt).mp hadj

/-! ### Step 2: Explicit {1, 2}-Weighted Simple Graph Construction -/

def vtxTermEdgesAux : ℕ → ℕ → List ((ℕ × ℕ) × ℕ)
  | _, 0 => []
  | cur, cnt + 1 => ((cur, 1), 1) :: vtxTermEdgesAux (cur + 1) cnt

def basePathEdgesAux : ℕ → ℕ → List ((ℕ × ℕ) × ℕ)
  | _, 0 => []
  | cur, cnt + 1 => ((0, cur), 1) :: ((cur, 1), 1) :: basePathEdgesAux (cur + 1) cnt

def singleEdgeGadget (cur u v : ℕ) : List ((ℕ × ℕ) × ℕ) :=
  [ ((cur, 1), 2),
    ((0, cur + 1), 1), ((cur + 1, cur), 1),
    ((0, cur + 2), 1), ((cur + 2, cur), 1),
    ((0, cur + 3), 1), ((cur + 3, 2 + u), 1),
    ((2 + u, cur), 1),
    ((cur, cur + 4), 1), ((cur + 4, 1), 1),
    ((0, cur + 5), 1), ((cur + 5, 2 + v), 1),
    ((2 + v, cur), 1),
    ((cur, cur + 6), 1), ((cur + 6, 1), 1) ]

def gadgetEdgesAux : ℕ → List (ℕ × ℕ) → List ((ℕ × ℕ) × ℕ)
  | _, [] => []
  | cur, (u, v) :: rest => singleEdgeGadget cur u v ++ gadgetEdgesAux (cur + 7) rest

def buildCut (I' : CliqueInput) : CutInput :=
  let n' := I'.numVerts
  let m' := I'.edgeList.length
  let k := Nat.choose I'.k₀ 2
  { numVerts := 2 + n' + 2 * k + 7 * m'
    s := 0
    t := 1
    edges := vtxTermEdgesAux 2 n' ++
      basePathEdgesAux (2 + n') (2 * k) ++
      gadgetEdgesAux (2 + n' + 2 * k) I'.edgeList
    k := k
    budget := 4 * m' + I'.k₀ }

def Φ (I : CliqueInput) : CutInput := buildCut (padClique I)

lemma sym2_ne_of_max_ne {a b c d : ℕ} (h : max a b ≠ max c d) :
    s(a, b) ≠ s(c, d) := by
  intro heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h rfl
  · exact h (max_comm a b)

lemma length_vtxTermEdgesAux (cur cnt : ℕ) : (vtxTermEdgesAux cur cnt).length = cnt := by
  induction cnt generalizing cur with
  | zero => rfl
  | succ c ih => simp [vtxTermEdgesAux, ih]

lemma length_basePathEdgesAux (cur cnt : ℕ) : (basePathEdgesAux cur cnt).length = 2 * cnt := by
  induction cnt generalizing cur with
  | zero => rfl
  | succ c ih => simp [basePathEdgesAux, ih]; omega

lemma length_gadgetEdgesAux (cur : ℕ) (es : List (ℕ × ℕ)) :
    (gadgetEdgesAux cur es).length = 15 * es.length := by
  induction es generalizing cur with
  | nil => rfl
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    simp only [gadgetEdgesAux, List.length_append, singleEdgeGadget, List.length_cons,
      List.length_nil, ih]
    omega

lemma mem_vtxTermEdgesAux {cur cnt : ℕ} (hcur : 2 ≤ cur) {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ vtxTermEdgesAux cur cnt) :
    e.1.1 < cur + cnt ∧ e.1.2 < cur + cnt ∧ e.1.1 ≠ e.1.2 ∧
      cur ≤ max e.1.1 e.1.2 ∧ max e.1.1 e.1.2 < cur + cnt ∧ e.2 = 1 := by
  induction cnt generalizing cur with
  | zero => simp [vtxTermEdgesAux] at he
  | succ c ih =>
    simp only [vtxTermEdgesAux, List.mem_cons] at he
    rcases he with rfl | he
    · dsimp only; simp only [max_def]; split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
    · have h := ih (by omega) he
      refine ⟨by omega, by omega, by omega, by omega, by omega, h.2.2.2.2.2⟩

lemma nodup_vtxTermEdgesAux {cur cnt : ℕ} (hcur : 2 ≤ cur) :
    ((vtxTermEdgesAux cur cnt).map (fun e => s(e.1.1, e.1.2))).Nodup := by
  induction cnt generalizing cur with
  | zero => simp [vtxTermEdgesAux]
  | succ c ih =>
    simp only [vtxTermEdgesAux, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (by omega)⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨e, he, heq⟩
    have h := mem_vtxTermEdgesAux (by omega) he
    have hmax : max e.1.1 e.1.2 ≠ max cur 1 := by
      have hm1 : max cur 1 = cur := Nat.max_eq_left (by omega)
      omega
    exact sym2_ne_of_max_ne hmax heq

lemma mem_basePathEdgesAux {cur cnt : ℕ} (hcur : 2 ≤ cur) {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ basePathEdgesAux cur cnt) :
    e.1.1 < cur + cnt ∧ e.1.2 < cur + cnt ∧ e.1.1 ≠ e.1.2 ∧
      cur ≤ max e.1.1 e.1.2 ∧ max e.1.1 e.1.2 < cur + cnt ∧ e.2 = 1 := by
  induction cnt generalizing cur with
  | zero => simp [basePathEdgesAux] at he
  | succ c ih =>
    simp only [basePathEdgesAux, List.mem_cons] at he
    rcases he with rfl | rfl | he
    · dsimp only; simp only [max_def]; split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
    · dsimp only; simp only [max_def]; split_ifs <;> refine ⟨by omega, by omega, by omega, by omega, by omega, trivial⟩
    · have h := ih (by omega) he
      refine ⟨by omega, by omega, by omega, by omega, by omega, h.2.2.2.2.2⟩

lemma nodup_basePathEdgesAux {cur cnt : ℕ} (hcur : 2 ≤ cur) :
    ((basePathEdgesAux cur cnt).map (fun e => s(e.1.1, e.1.2))).Nodup := by
  induction cnt generalizing cur with
  | zero => simp [basePathEdgesAux]
  | succ c ih =>
    simp only [basePathEdgesAux, List.map_cons, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨?_, ?_⟩, ?_, ih (by omega)⟩
    · rw [Sym2.eq_iff]; omega
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨e, he, heq⟩
      have h := mem_basePathEdgesAux (by omega) he
      have hmax : max e.1.1 e.1.2 ≠ max 0 cur := by
        have hm1 : max 0 cur = cur := Nat.max_eq_right (by omega)
        omega
      exact sym2_ne_of_max_ne hmax heq
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨e, he, heq⟩
      have h := mem_basePathEdgesAux (by omega) he
      have hmax : max e.1.1 e.1.2 ≠ max cur 1 := by
        have hm1 : max cur 1 = cur := Nat.max_eq_left (by omega)
        omega
      exact sym2_ne_of_max_ne hmax heq

lemma mem_singleEdgeGadget {cur n' u v : ℕ} (hcur : 2 + n' ≤ cur)
    (hu : u < n') (hv : v < n') {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ singleEdgeGadget cur u v) :
    e.1.1 < cur + 7 ∧ e.1.2 < cur + 7 ∧ e.1.1 ≠ e.1.2 ∧
      cur ≤ max e.1.1 e.1.2 ∧ max e.1.1 e.1.2 < cur + 7 ∧ (e.2 = 1 ∨ e.2 = 2) := by
  simp only [singleEdgeGadget, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;>
    (dsimp only; simp only [max_def]; split_ifs <;>
      refine ⟨by omega, by omega, by omega, by omega, by omega, by simp⟩)

lemma nodup_singleEdgeGadget {cur n' u v : ℕ} (hcur : 2 + n' ≤ cur)
    (hu : u < n') (hv : v < n') (hne : u ≠ v) :
    ((singleEdgeGadget cur u v).map (fun e => s(e.1.1, e.1.2))).Nodup := by
  simp only [singleEdgeGadget, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
    List.not_mem_nil, or_false, Sym2.eq_iff, List.nodup_nil, and_true, not_or]
  repeat' constructor
  all_goals (intro h; first | (rcases h with ⟨_, _⟩; omega) | omega)

lemma mem_gadgetEdgesAux {cur n' : ℕ} {es : List (ℕ × ℕ)} (hcur : 2 + n' ≤ cur)
    (hes : ∀ uv ∈ es, uv.1 < n' ∧ uv.2 < n' ∧ uv.1 ≠ uv.2) {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ gadgetEdgesAux cur es) :
    e.1.1 < cur + 7 * es.length ∧ e.1.2 < cur + 7 * es.length ∧ e.1.1 ≠ e.1.2 ∧
      cur ≤ max e.1.1 e.1.2 ∧ max e.1.1 e.1.2 < cur + 7 * es.length ∧
      (e.2 = 1 ∨ e.2 = 2) := by
  induction es generalizing cur with
  | nil => simp [gadgetEdgesAux] at he
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have huv := hes (u, v) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 < n' ∧ p.2 < n' ∧ p.1 ≠ p.2 :=
      fun p hp => hes p (List.mem_cons_of_mem _ hp)
    simp only [gadgetEdgesAux, List.mem_append, List.length_cons] at he ⊢
    rcases he with he | he
    · have h := mem_singleEdgeGadget hcur huv.1 huv.2.1 he
      omega
    · have h := ih (by omega) hrest he
      omega

lemma nodup_gadgetEdgesAux {cur n' : ℕ} {es : List (ℕ × ℕ)} (hcur : 2 + n' ≤ cur)
    (hes : ∀ uv ∈ es, uv.1 < n' ∧ uv.2 < n' ∧ uv.1 ≠ uv.2) :
    ((gadgetEdgesAux cur es).map (fun e => s(e.1.1, e.1.2))).Nodup := by
  induction es generalizing cur with
  | nil => simp [gadgetEdgesAux]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have huv := hes (u, v) (List.mem_cons_self ..)
    have hrest : ∀ p ∈ rest, p.1 < n' ∧ p.2 < n' ∧ p.1 ≠ p.2 :=
      fun p hp => hes p (List.mem_cons_of_mem _ hp)
    simp only [gadgetEdgesAux, List.map_append, List.nodup_append]
    refine ⟨nodup_singleEdgeGadget hcur huv.1 huv.2.1 huv.2.2, ih (by omega) hrest, ?_⟩
    intro x hx1 y hy2 heq
    rw [List.mem_map] at hx1 hy2
    rcases hx1 with ⟨e1, he1, rfl⟩
    rcases hy2 with ⟨e2, he2, rfl⟩
    have h1 := mem_singleEdgeGadget hcur huv.1 huv.2.1 he1
    have h2 := mem_gadgetEdgesAux (by omega) hrest he2
    exact sym2_ne_of_max_ne (by omega) heq

lemma foldr_max_le {L : List ℕ} {M : ℕ} (h : ∀ x ∈ L, x ≤ M) : L.foldr max 0 ≤ M := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

lemma le_foldr_max {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at hx
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

lemma buildCut_edge_costs {I' : CliqueInput} (hI' : I'.Valid) :
    ∀ e ∈ (buildCut I').edges, e.2 = 1 ∨ e.2 = 2 := by
  intro e he
  dsimp [buildCut] at he
  rw [List.mem_append, List.mem_append] at he
  rcases he with (he | he) | he
  · exact Or.inl (mem_vtxTermEdgesAux (by omega) he).2.2.2.2.2
  · exact Or.inl (mem_basePathEdgesAux (by omega) he).2.2.2.2.2
  · exact (mem_gadgetEdgesAux (by omega) hI'.1 he).2.2.2.2.2

lemma buildCut_maxCost_eq_two {I' : CliqueInput} (hI' : I'.Valid)
    (hne : I'.edgeList ≠ []) : (buildCut I').maxCost = 2 := by
  apply le_antisymm
  · apply foldr_max_le
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨e, he, rfl⟩
    rcases buildCut_edge_costs hI' e he with h | h <;> omega
  · cases hlist : I'.edgeList with
    | nil => exact absurd hlist hne
    | cons uv rest =>
      rcases uv with ⟨u, v⟩
      apply le_foldr_max
      rw [List.mem_map]
      refine ⟨((2 + I'.numVerts + 2 * Nat.choose I'.k₀ 2, 1), 2), ?_, rfl⟩
      dsimp [buildCut]
      rw [hlist]
      simp [gadgetEdgesAux, singleEdgeGadget]

lemma choose_two_ge_self {k₀' : ℕ} (hk : 4 ≤ k₀') : k₀' ≤ Nat.choose k₀' 2 := by
  rw [Nat.choose_two_right]
  have h1 : 2 * k₀' ≤ k₀' * (k₀' - 1) := by
    have : 3 ≤ k₀' - 1 := by omega
    calc 2 * k₀' ≤ 3 * k₀' := by omega
      _ = k₀' * 3 := Nat.mul_comm _ _
      _ ≤ k₀' * (k₀' - 1) := Nat.mul_le_mul_left k₀' this
  omega

lemma buildCut_valid {I' : CliqueInput} (hI' : I'.Valid)
    (hk4 : 4 ≤ I'.k₀) (hm1 : 1 ≤ I'.edgeList.length) : (buildCut I').Valid := by
  have hne : I'.edgeList ≠ [] := by
    intro h; rw [h] at hm1; simp at hm1
  have hmax : (buildCut I').maxCost = 2 := buildCut_maxCost_eq_two hI' hne
  have hlen : (buildCut I').edges.length =
      I'.numVerts + 4 * Nat.choose I'.k₀ 2 + 15 * I'.edgeList.length := by
    dsimp [buildCut]
    rw [List.length_append, List.length_append, length_vtxTermEdgesAux,
      length_basePathEdgesAux, length_gadgetEdgesAux]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [buildCut]; omega
  · dsimp [buildCut]; omega
  · dsimp [buildCut]; omega
  · dsimp [buildCut]; omega
  · intro e he
    dsimp [buildCut] at he ⊢
    rw [List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · have h := mem_vtxTermEdgesAux (by omega) he; omega
    · have h := mem_basePathEdgesAux (by omega) he; omega
    · have h := mem_gadgetEdgesAux (by omega) hI'.1 he; omega
  · dsimp [buildCut]
    rw [List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨nodup_vtxTermEdgesAux (by omega), nodup_basePathEdgesAux (by omega), ?_⟩,
      nodup_gadgetEdgesAux (by omega) hI'.1, ?_⟩
    · intro x hx1 y hy2 heq
      rw [List.mem_map] at hx1 hy2
      rcases hx1 with ⟨e1, he1, rfl⟩
      rcases hy2 with ⟨e2, he2, rfl⟩
      have h1 := mem_vtxTermEdgesAux (by omega) he1
      have h2 := mem_basePathEdgesAux (by omega) he2
      exact sym2_ne_of_max_ne (by omega) heq
    · intro x hx1 y hy2 heq
      rw [List.mem_append, List.mem_map, List.mem_map] at hx1
      rw [List.mem_map] at hy2
      rcases hy2 with ⟨e2, he2, rfl⟩
      have h2 := mem_gadgetEdgesAux (by omega) hI'.1 he2
      rcases hx1 with ⟨e1, he1, rfl⟩ | ⟨e1, he1, rfl⟩
      · have h1 := mem_vtxTermEdgesAux (by omega) he1
        exact sym2_ne_of_max_ne (by omega) heq
      · have h1 := mem_basePathEdgesAux (by omega) he1
        exact sym2_ne_of_max_ne (by omega) heq
  · rw [hlen]; dsimp [buildCut]; omega
  · rw [hlen, hmax]; dsimp [buildCut]
    have hck := choose_two_ge_self hk4
    omega

/-! ### Step 3: {1, 2}-Discounted Cut Formula & Cut-Clique Equivalence -/

lemma sum_filter_one_two {α : Type*} [DecidableEq α] (R : Finset α) (c : α → ℕ)
    (hc : ∀ i ∈ R, c i = 1 ∨ c i = 2) :
    ∑ i ∈ R, c i = R.card + (R.filter (fun i => c i = 2)).card := by
  have h1 : ∑ i ∈ R, c i = ∑ i ∈ R, (1 + if c i = 2 then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro i hi
    rcases hc i hi with h | h <;> simp [h]
  rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    Finset.sum_boole, Nat.cast_id]

lemma costExp_eq_of_one_two {J : CutInput} (hc : ∀ e ∈ J.edges, e.2 = 1 ∨ e.2 = 2)
    (A B : Finset (Fin J.numVerts)) :
    let E_AB := J.crossingEdges A B
    let a := (E_AB.filter (fun i => (J.edges.get i).2 = 1)).card
    let b := (E_AB.filter (fun i => (J.edges.get i).2 = 2)).card
    J.costExp A B = (a + b - J.k) + (b - J.k) := by
  intro E_AB a b
  let c : Fin J.edges.length → ℕ := fun i => (J.edges.get i).2
  have hc' : ∀ i : Fin J.edges.length, c i = 1 ∨ c i = 2 :=
    fun i => hc (J.edges.get i) (List.get_mem _ _)
  let F₁ := E_AB.filter (fun i => c i = 1)
  let F₂ := E_AB.filter (fun i => c i = 2)
  have hF1 : F₁.card = a := rfl
  have hF2 : F₂.card = b := rfl
  have hdisj : Disjoint F₁ F₂ := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; omega
  have hunion : F₁ ∪ F₂ = E_AB := by
    ext i
    simp only [F₁, F₂, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases hc' i with h1 | h2
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h2⟩
  have hcard : E_AB.card = a + b := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hF1, hF2]
  have hsum : ∑ i ∈ E_AB, c i = a + 2 * b := by
    rw [sum_filter_one_two E_AB c (fun i _ => hc' i), hcard]
    change a + b + F₂.card = a + 2 * b
    rw [hF2]; omega
  have hsup : (E_AB.powerset.filter (fun R => R.card ≤ J.k)).sup (fun R => ∑ i ∈ R, c i) =
      min J.k (a + b) + min J.k b := by
    apply le_antisymm
    · apply Finset.sup_le
      intro R hR
      rw [Finset.mem_filter, Finset.mem_powerset] at hR
      rw [sum_filter_one_two R c (fun i _ => hc' i)]
      have h1 : R.card ≤ min J.k (a + b) :=
        le_min hR.2 (by rw [← hcard]; exact Finset.card_le_card hR.1)
      have h2 : (R.filter (fun i => c i = 2)).card ≤ min J.k b := by
        apply le_min
        · exact (Finset.card_filter_le R _).trans hR.2
        · exact (Finset.card_le_card (Finset.filter_subset_filter _ hR.1)).trans_eq hF2
      omega
    · by_cases hkb : J.k ≤ b
      · obtain ⟨R, hRF2, hRcard⟩ := Finset.exists_subset_card_eq (hkb.trans_eq hF2.symm)
        have hRE : R ⊆ E_AB := hRF2.trans (Finset.filter_subset _ _)
        have hRmem : R ∈ E_AB.powerset.filter (fun R => R.card ≤ J.k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRE, le_of_eq hRcard⟩
        have hRfilt : R.filter (fun i => c i = 2) = R := by
          rw [Finset.filter_eq_self]
          intro i hi; exact (Finset.mem_filter.mp (hRF2 hi)).2
        have hRsum : ∑ i ∈ R, c i = min J.k (a + b) + min J.k b := by
          rw [sum_filter_one_two R c (fun i _ => hc' i), hRfilt, hRcard]
          omega
        rw [← hRsum]
        exact Finset.le_sup (f := fun R => ∑ i ∈ R, c i) hRmem
      · have hle : min (J.k - b) a ≤ F₁.card := (Nat.min_le_right _ _).trans_eq hF1.symm
        obtain ⟨R₁, hR₁F₁, hR₁card⟩ := Finset.exists_subset_card_eq hle
        have hdisjR : Disjoint F₂ R₁ := Disjoint.symm (hdisj.mono_left hR₁F₁)
        let R := F₂ ∪ R₁
        have hRE : R ⊆ E_AB := Finset.union_subset (Finset.filter_subset _ _)
          (hR₁F₁.trans (Finset.filter_subset _ _))
        have hRcard : R.card = min J.k (a + b) := by
          rw [Finset.card_union_of_disjoint hdisjR, hF2, hR₁card]
          omega
        have hRmem : R ∈ E_AB.powerset.filter (fun R => R.card ≤ J.k) :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRE, by rw [hRcard]; exact Nat.min_le_left _ _⟩
        have hRfilt : R.filter (fun i => c i = 2) = F₂ := by
          ext i
          simp only [R, Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hi | hi, hci⟩
            · exact hi
            · have := (Finset.mem_filter.mp (hR₁F₁ hi)).2; omega
          · intro hi
            exact ⟨Or.inl hi, (Finset.mem_filter.mp hi).2⟩
        have hRsum : ∑ i ∈ R, c i = min J.k (a + b) + min J.k b := by
          rw [sum_filter_one_two R c (fun i _ => hc' i), hRcard, hRfilt, hF2]
          omega
        rw [← hRsum]
        exact Finset.le_sup (f := fun R => ∑ i ∈ R, c i) hRmem
  dsimp only [CutInput.costExp]
  change (∑ i ∈ E_AB, c i) -
      (E_AB.powerset.filter (fun R => R.card ≤ J.k)).sup (fun R => ∑ i ∈ R, c i) =
    (a + b - J.k) + (b - J.k)
  rw [hsum, hsup]
  omega

lemma card_filter_fin_get {α : Type*} (L : List α) (p : α → Bool) :
    (Finset.univ.filter (fun i : Fin L.length => p (L.get i) = true)).card = L.countP p := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ← ih]
    rw [Finset.card_filter, Finset.card_filter, Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Function.Embedding.coeFn_mk, Fin.val_succ, List.getElem_cons_succ]
    exact Nat.add_comm _ _

lemma edgeCrossesBool_eq_xor {n s t : ℕ} {A B : Finset (Fin n)} (hcut : IsSTCut n s t A B)
    {u v : ℕ} (hu : u < n) (hv : v < n) :
    edgeCrossesBool n A B (u, v) =
      (decide ((⟨u, hu⟩ : Fin n) ∈ A) != decide ((⟨v, hv⟩ : Fin n) ∈ A)) := by
  have hmemB : ∀ w : Fin n, w ∈ B ↔ w ∉ A := by
    intro w
    constructor
    · intro hwB hwA
      exact Finset.disjoint_left.mp hcut.2.1 hwA hwB
    · intro hwA
      have hU : w ∈ A ∪ B := by rw [hcut.1]; exact Finset.mem_univ w
      exact (Finset.mem_union.mp hU).resolve_left hwA
  simp only [edgeCrossesBool, hu, hv, ↓reduceDIte, hmemB]
  by_cases h1 : (⟨u, hu⟩ : Fin n) ∈ A <;> by_cases h2 : (⟨v, hv⟩ : Fin n) ∈ A <;> simp [h1, h2]

lemma countP_vtxTermEdgesAux (inA : ℕ → Bool) (h1 : inA 1 = false) (cur cnt : ℕ) :
    (vtxTermEdgesAux cur cnt).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) =
      (Finset.univ.filter (fun u : Fin cnt => inA (cur + u.val) = true)).card ∧
    (vtxTermEdgesAux cur cnt).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) = 0 := by
  induction cnt generalizing cur with
  | zero => simp [vtxTermEdgesAux]
  | succ c ih =>
    have hrec := ih (cur + 1)
    constructor
    · simp only [vtxTermEdgesAux, List.countP_cons, h1, Bool.bne_false, beq_self_eq_true,
        Bool.and_true, hrec.1]
      rw [Finset.card_filter, Finset.card_filter, Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
      simp only [Fin.val_zero, add_zero, Function.Embedding.coeFn_mk, Fin.val_succ]
      have hcongr : ∀ x : Fin c, (cur + (x.val + 1)) = (cur + 1 + x.val) := fun x => by omega
      simp only [hcongr]
      cases inA cur <;> simp [Nat.add_comm]
    · simp [vtxTermEdgesAux, hrec.2]

lemma countP_basePathEdgesAux (inA : ℕ → Bool) (h0 : inA 0 = true) (h1 : inA 1 = false)
    (cur cnt : ℕ) :
    (basePathEdgesAux cur cnt).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) = cnt ∧
    (basePathEdgesAux cur cnt).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) = 0 := by
  induction cnt generalizing cur with
  | zero => simp [basePathEdgesAux]
  | succ c ih =>
    have hrec := ih (cur + 1)
    constructor
    · simp only [basePathEdgesAux, List.countP_cons, h0, h1, hrec.1]
      cases inA cur <;> simp
    · simp [basePathEdgesAux, hrec.2]

lemma path2_ge (p q w : Bool) : (p != q).toNat ≤ (p != w).toNat + (w != q).toNat := by
  cases p <;> cases q <;> cases w <;> decide

lemma chain_eq (bu bx : Bool) :
    (true != bu).toNat + (bu != bx).toNat + (bx != false).toNat =
      1 + 2 * (bx && !bu).toNat := by
  cases bu <;> cases bx <;> decide

lemma singleEdgeGadget_bounds (inA : ℕ → Bool) (h0 : inA 0 = true) (h1 : inA 1 = false)
    (cur u v : ℕ) :
    let x := inA cur
    let bu := inA (2 + u)
    let bv := inA (2 + v)
    (singleEdgeGadget cur u v).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) =
      x.toNat ∧
    4 + 2 * ((x && !bu).toNat + (x && !bv).toNat) ≤
      (singleEdgeGadget cur u v).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) +
        2 * x.toNat := by
  dsimp only
  have h12eq : ((1 : ℕ) == 2) = false := by decide
  have h21eq : ((2 : ℕ) == 1) = false := by decide
  constructor
  · simp only [singleEdgeGadget, List.countP_cons, List.countP_nil, h1, h12eq, beq_self_eq_true,
      Bool.and_false, Bool.and_true, Bool.bne_false]
    cases inA cur <;> rfl
  · simp only [singleEdgeGadget, List.countP_cons, List.countP_nil, h0, h1, h21eq,
      beq_self_eq_true, Bool.and_false, Bool.and_true]
    have h12 := path2_ge true (inA cur) (inA (cur + 1))
    have h22 := path2_ge true (inA cur) (inA (cur + 2))
    have h3u := path2_ge true (inA (2 + u)) (inA (cur + 3))
    have h4u := path2_ge (inA cur) false (inA (cur + 4))
    have h5v := path2_ge true (inA (2 + v)) (inA (cur + 5))
    have h6v := path2_ge (inA cur) false (inA (cur + 6))
    have hcu := chain_eq (inA (2 + u)) (inA cur)
    have hcv := chain_eq (inA (2 + v)) (inA cur)
    have hx : (true != inA cur).toNat + (inA cur).toNat = 1 := by cases inA cur <;> decide
    have hcond : ∀ b : Bool, (if b = true then 1 else 0) = b.toNat := by
      intro b; cases b <;> rfl
    simp only [hcond]
    omega

lemma singleEdgeGadget_exact (inA : ℕ → Bool) (h0 : inA 0 = true) (h1 : inA 1 = false)
    (cur u v : ℕ)
    (hw1 : inA (cur + 1) = true) (hw2 : inA (cur + 2) = true)
    (hw3 : inA (cur + 3) = true) (hw4 : inA (cur + 4) = inA cur)
    (hw5 : inA (cur + 5) = true) (hw6 : inA (cur + 6) = inA cur) :
    let x := inA cur
    let bu := inA (2 + u)
    let bv := inA (2 + v)
    (singleEdgeGadget cur u v).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) +
      2 * x.toNat =
      4 + 2 * ((x && !bu).toNat + (x && !bv).toNat) := by
  dsimp only
  have h21eq : ((2 : ℕ) == 1) = false := by decide
  simp only [singleEdgeGadget, List.countP_cons, List.countP_nil, h0, h1, h21eq,
    beq_self_eq_true, Bool.and_false, Bool.and_true, hw1, hw2, hw3, hw4, hw5, hw6]
  cases inA cur <;> cases inA (2 + u) <;> cases inA (2 + v) <;> rfl

def gadgetTcnt (inA : ℕ → Bool) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | cur, _ :: rest => (inA cur).toNat + gadgetTcnt inA (cur + 7) rest

def gadgetViol (inA : ℕ → Bool) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | cur, (u, v) :: rest =>
      ((inA cur && !inA (2 + u)).toNat + (inA cur && !inA (2 + v)).toNat) +
        gadgetViol inA (cur + 7) rest

def gadgetT0 (inA : ℕ → Bool) : ℕ → List (ℕ × ℕ) → ℕ
  | _, [] => 0
  | cur, (u, v) :: rest =>
      (inA cur && inA (2 + u) && inA (2 + v)).toNat + gadgetT0 inA (cur + 7) rest

lemma gadgetTcnt_le_T0_add_viol (inA : ℕ → Bool) (cur : ℕ) (es : List (ℕ × ℕ)) :
    gadgetTcnt inA cur es ≤ gadgetT0 inA cur es + gadgetViol inA cur es := by
  induction es generalizing cur with
  | nil => simp [gadgetTcnt, gadgetT0, gadgetViol]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    simp only [gadgetTcnt, gadgetT0, gadgetViol]
    have h1 : (inA cur).toNat ≤
        (inA cur && inA (2 + u) && inA (2 + v)).toNat +
        ((inA cur && !inA (2 + u)).toNat + (inA cur && !inA (2 + v)).toNat) := by
      cases inA cur <;> cases inA (2 + u) <;> cases inA (2 + v) <;> decide
    have h2 := ih (cur + 7)
    omega

lemma countP_gadgetEdgesAux_bounds (inA : ℕ → Bool) (h0 : inA 0 = true) (h1 : inA 1 = false)
    (cur : ℕ) (es : List (ℕ × ℕ)) :
    (gadgetEdgesAux cur es).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) =
      gadgetTcnt inA cur es ∧
    4 * es.length + 2 * gadgetViol inA cur es ≤
      (gadgetEdgesAux cur es).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) +
        2 * gadgetTcnt inA cur es := by
  induction es generalizing cur with
  | nil => simp [gadgetEdgesAux, gadgetTcnt, gadgetViol]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have hseg := singleEdgeGadget_bounds inA h0 h1 cur u v
    have hrec := ih (cur + 7)
    simp only [gadgetEdgesAux, List.countP_append, gadgetTcnt, gadgetViol, List.length_cons]
    constructor
    · rw [hseg.1, hrec.1]
    · omega

lemma countP_gadgetEdgesAux_exact (inA : ℕ → Bool) (h0 : inA 0 = true) (h1 : inA 1 = false)
    (cur : ℕ) (es : List (ℕ × ℕ))
    (hcanon : ∀ idx : Fin es.length,
      inA (cur + 7 * idx.val + 1) = true ∧
      inA (cur + 7 * idx.val + 2) = true ∧
      inA (cur + 7 * idx.val + 3) = true ∧
      inA (cur + 7 * idx.val + 4) = inA (cur + 7 * idx.val) ∧
      inA (cur + 7 * idx.val + 5) = true ∧
      inA (cur + 7 * idx.val + 6) = inA (cur + 7 * idx.val)) :
    (gadgetEdgesAux cur es).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) +
      2 * gadgetTcnt inA cur es =
      4 * es.length + 2 * gadgetViol inA cur es := by
  induction es generalizing cur with
  | nil => simp [gadgetEdgesAux, gadgetTcnt, gadgetViol]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    have h0' := hcanon ⟨0, by simp⟩
    simp only [Nat.mul_zero, add_zero] at h0'
    have hseg := singleEdgeGadget_exact inA h0 h1 cur u v
      h0'.1 h0'.2.1 h0'.2.2.1 h0'.2.2.2.1 h0'.2.2.2.2.1 h0'.2.2.2.2.2
    have hcanon' : ∀ idx : Fin rest.length,
        inA (cur + 7 + 7 * idx.val + 1) = true ∧
        inA (cur + 7 + 7 * idx.val + 2) = true ∧
        inA (cur + 7 + 7 * idx.val + 3) = true ∧
        inA (cur + 7 + 7 * idx.val + 4) = inA (cur + 7 + 7 * idx.val) ∧
        inA (cur + 7 + 7 * idx.val + 5) = true ∧
        inA (cur + 7 + 7 * idx.val + 6) = inA (cur + 7 + 7 * idx.val) := by
      intro idx
      have hc := hcanon ⟨idx.val + 1, by simp [idx.isLt]⟩
      have heq : cur + 7 * (idx.val + 1) = cur + 7 + 7 * idx.val := by omega
      simpa only [heq] using hc
    have hrec := ih (cur + 7) hcanon'
    simp only [gadgetEdgesAux, List.countP_append, gadgetTcnt, gadgetViol, List.length_cons]
    omega

lemma gadgetT0_eq_card (inA : ℕ → Bool) (cur : ℕ) (es : List (ℕ × ℕ)) :
    gadgetT0 inA cur es =
      (Finset.univ.filter (fun idx : Fin es.length =>
        inA (cur + 7 * idx.val) = true ∧
        inA (2 + (es.get idx).1) = true ∧
        inA (2 + (es.get idx).2) = true)).card := by
  induction es generalizing cur with
  | nil => simp [gadgetT0]
  | cons uv rest ih =>
    rcases uv with ⟨u, v⟩
    simp only [gadgetT0, ih (cur + 7)]
    rw [Finset.card_filter, Finset.card_filter, Fin.univ_succ, Finset.sum_cons, Finset.sum_map]
    simp only [Fin.val_zero, Nat.mul_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero,
      Function.Embedding.coeFn_mk, Fin.val_succ, List.getElem_cons_succ]
    have hcongr : ∀ x : Fin rest.length, cur + 7 * (x.val + 1) = cur + 7 + 7 * x.val :=
      fun x => by omega
    simp only [hcongr]
    cases inA cur <;> cases inA (2 + u) <;> cases inA (2 + v) <;> simp

lemma choose_two_succ (m : ℕ) : Nat.choose (m + 1) 2 = Nat.choose m 2 + m := by
  have h := Nat.choose_succ_succ m 1
  rw [Nat.choose_one_right] at h
  change Nat.choose (m + 1) 2 = m + Nat.choose m 2 at h
  omega

lemma choose_two_gap {k₀' s₀ : ℕ} (hk : 4 ≤ k₀') (hs : s₀ < k₀') :
    Nat.choose s₀ 2 + k₀' < s₀ + Nat.choose k₀' 2 := by
  by_cases hs0 : s₀ = 0
  · subst hs0
    simp only [zero_add, Nat.choose_two_right]
    have h1 : 2 * k₀' + 2 ≤ k₀' * (k₀' - 1) := by
      have : 3 ≤ k₀' - 1 := by omega
      have h2 : k₀' * 3 ≤ k₀' * (k₀' - 1) := Nat.mul_le_mul_left k₀' this
      omega
    omega
  · have hstep : ∀ m, s₀ ≤ m → Nat.choose s₀ 2 + m ≤ Nat.choose m 2 + s₀ := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => omega
      | succ m hm ih =>
        have hch := choose_two_succ m
        omega
    have h1 := hstep (k₀' - 1) (by omega)
    have hch : Nat.choose k₀' 2 = Nat.choose (k₀' - 1) 2 + (k₀' - 1) := by
      have hsucc : k₀' = (k₀' - 1) + 1 := by omega
      conv_lhs => rw [hsucc]
      exact choose_two_succ (k₀' - 1)
    omega

lemma hasClique_iff_buildCut {I' : CliqueInput} (hI' : I'.Valid)
    (hk4 : 4 ≤ I'.k₀) :
    I'.HasClique ↔ (buildCut I').HasDiscountedSTCut := by
  let J := buildCut I'
  let n' := I'.numVerts
  let m' := I'.edgeList.length
  let k := Nat.choose I'.k₀ 2
  let base0 := 2 + n' + 2 * k
  have hcJ : ∀ e ∈ J.edges, e.2 = 1 ∨ e.2 = 2 := buildCut_edge_costs hI'
  have hvalidEdges : ∀ e ∈ J.edges, e.1.1 < J.numVerts ∧ e.1.2 < J.numVerts := by
    intro e he
    dsimp [J, buildCut] at he ⊢
    rw [List.mem_append, List.mem_append] at he
    rcases he with (he | he) | he
    · have h := mem_vtxTermEdgesAux (by omega) he; omega
    · have h := mem_basePathEdgesAux (by omega) he; omega
    · have h := mem_gadgetEdgesAux (by omega) hI'.1 he; omega
  have hcount_ab : ∀ (A B : Finset (Fin J.numVerts)), IsSTCut J.numVerts 0 1 A B →
      let inA : ℕ → Bool := fun x =>
        if hx : x < J.numVerts then decide ((⟨x, hx⟩ : Fin J.numVerts) ∈ A) else false
      ((J.crossingEdges A B).filter (fun i => (J.edges.get i).2 = 1)).card =
        J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) ∧
      ((J.crossingEdges A B).filter (fun i => (J.edges.get i).2 = 2)).card =
        J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) := by
    intro A B hcut inA
    constructor
    · rw [← card_filter_fin_get]
      congr 1; ext i
      have hlt := hvalidEdges (J.edges.get i) (List.get_mem _ _)
      have hlt1 : (J.edges.get i).1.1 < J.numVerts := hlt.1
      have hlt2 : (J.edges.get i).1.2 < J.numVerts := hlt.2
      simp only [CutInput.crossingEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, beq_iff_eq]
      rw [edgeCrossesBool_eq_xor hcut hlt1 hlt2]
      have ha1 : inA (J.edges.get i).1.1 = decide ((⟨(J.edges.get i).1.1, hlt1⟩ : Fin J.numVerts) ∈ A) :=
        dif_pos hlt1
      have ha2 : inA (J.edges.get i).1.2 = decide ((⟨(J.edges.get i).1.2, hlt2⟩ : Fin J.numVerts) ∈ A) :=
        dif_pos hlt2
      rw [ha1, ha2]
    · rw [← card_filter_fin_get]
      congr 1; ext i
      have hlt := hvalidEdges (J.edges.get i) (List.get_mem _ _)
      have hlt1 : (J.edges.get i).1.1 < J.numVerts := hlt.1
      have hlt2 : (J.edges.get i).1.2 < J.numVerts := hlt.2
      simp only [CutInput.crossingEdges, Finset.mem_filter, Finset.mem_univ, true_and,
        Bool.and_eq_true, beq_iff_eq]
      rw [edgeCrossesBool_eq_xor hcut hlt1 hlt2]
      have ha1 : inA (J.edges.get i).1.1 = decide ((⟨(J.edges.get i).1.1, hlt1⟩ : Fin J.numVerts) ∈ A) :=
        dif_pos hlt1
      have ha2 : inA (J.edges.get i).1.2 = decide ((⟨(J.edges.get i).1.2, hlt2⟩ : Fin J.numVerts) ∈ A) :=
        dif_pos hlt2
      rw [ha1, ha2]
  have hedge_inj : ∀ i j : Fin m',
      s((I'.edgeList.get i).1, (I'.edgeList.get i).2) =
      s((I'.edgeList.get j).1, (I'.edgeList.get j).2) → i = j := by
    intro i j hpair
    have hnd := hI'.2
    rw [List.nodup_iff_injective_getElem] at hnd
    have hi_lt : i.val < (I'.edgeList.map (fun e => s(e.1, e.2))).length := by
      rw [List.length_map]; exact i.isLt
    have hj_lt : j.val < (I'.edgeList.map (fun e => s(e.1, e.2))).length := by
      rw [List.length_map]; exact j.isLt
    have hget : (fun k : Fin (I'.edgeList.map (fun e => s(e.1, e.2))).length =>
        (I'.edgeList.map (fun e => s(e.1, e.2)))[k.val]) ⟨i.val, hi_lt⟩ =
        (fun k : Fin (I'.edgeList.map (fun e => s(e.1, e.2))).length =>
        (I'.edgeList.map (fun e => s(e.1, e.2)))[k.val]) ⟨j.val, hj_lt⟩ := by
      simpa only [List.getElem_map, List.get_eq_getElem] using hpair
    have heq := hnd hget
    exact Fin.ext (by simpa [Fin.ext_iff] using heq)
  constructor
  · -- Forward: k₀'-clique → discounted s-t cut of cost 4*m' + k₀'
    rintro ⟨S, hS_clq, hS_card⟩
    let inA : ℕ → Bool := fun x =>
      if h0 : x = 0 then true
      else if h1 : x = 1 then false
      else if h2 : x < 2 + n' then decide ((⟨x - 2, by omega⟩ : Fin n') ∈ S)
      else if x < base0 then true
      else
        let idx := (x - base0) / 7
        let r := (x - base0) % 7
        if r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 then true
        else if hidx : idx < m' then
          let uv := I'.edgeList.get ⟨idx, hidx⟩
          have huv := hI'.1 uv (List.get_mem _ _)
          decide ((⟨uv.1, huv.1⟩ : Fin n') ∈ S) && decide ((⟨uv.2, huv.2.1⟩ : Fin n') ∈ S)
        else false
    let A : Finset (Fin J.numVerts) := Finset.univ.filter (fun v => inA v.val = true)
    let B : Finset (Fin J.numVerts) := Finset.univ \ A
    have h0lt : 0 < J.numVerts := by dsimp [J, buildCut]; omega
    have h1lt : 1 < J.numVerts := by dsimp [J, buildCut]; omega
    have h0A : inA 0 = true := by simp [inA]
    have h1A : inA 1 = false := by simp [inA]
    have hcut : IsSTCut J.numVerts 0 1 A B := by
      refine ⟨?_, Finset.disjoint_sdiff, ⟨h0lt, ?_⟩, ⟨h1lt, ?_⟩⟩
      · exact Finset.union_sdiff_of_subset (Finset.subset_univ A)
      · simp [A, h0A]
      · simp [B, A, h1A]
    refine ⟨A, B, hcut, ?_⟩
    have hinA_eq : ∀ x < J.numVerts,
        (if hx : x < J.numVerts then decide ((⟨x, hx⟩ : Fin J.numVerts) ∈ A) else false) =
          inA x := by
      intro x hx
      simp [hx, A]
    have hab := hcount_ab A B hcut
    dsimp only at hab
    have hcp1 : J.edges.countP (fun e =>
        ((if hx : e.1.1 < J.numVerts then decide ((⟨e.1.1, hx⟩ : Fin J.numVerts) ∈ A) else false) !=
         (if hy : e.1.2 < J.numVerts then decide ((⟨e.1.2, hy⟩ : Fin J.numVerts) ∈ A) else false)) &&
        (e.2 == 1)) =
        J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) := by
      apply List.countP_congr
      intro e he
      have hlt := hvalidEdges e he
      rw [hinA_eq _ hlt.1, hinA_eq _ hlt.2]
    have hcp2 : J.edges.countP (fun e =>
        ((if hx : e.1.1 < J.numVerts then decide ((⟨e.1.1, hx⟩ : Fin J.numVerts) ∈ A) else false) !=
         (if hy : e.1.2 < J.numVerts then decide ((⟨e.1.2, hy⟩ : Fin J.numVerts) ∈ A) else false)) &&
        (e.2 == 2)) =
        J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) := by
      apply List.countP_congr
      intro e he
      have hlt := hvalidEdges e he
      rw [hinA_eq _ hlt.1, hinA_eq _ hlt.2]
    have ha_eq : ((J.crossingEdges A B).filter (fun i => (J.edges.get i).2 = 1)).card =
        J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) :=
      hab.1.trans hcp1
    have hb_eq : ((J.crossingEdges A B).filter (fun i => (J.edges.get i).2 = 2)).card =
        J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) :=
      hab.2.trans hcp2
    have hcost := costExp_eq_of_one_two hcJ A B
    dsimp only at hcost
    rw [hcost, ha_eq, hb_eq]
    have hvtx := countP_vtxTermEdgesAux inA h1A 2 n'
    have hbase := countP_basePathEdgesAux inA h0A h1A (2 + n') (2 * k)
    have hgad_b := (countP_gadgetEdgesAux_bounds inA h0A h1A base0 I'.edgeList).1
    have hinA_gad_true : ∀ (idx : Fin m') (r : ℕ), r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5 →
        inA (base0 + 7 * idx.val + r) = true := by
      intro idx r hr
      have hne0 : ¬ (base0 + 7 * idx.val + r = 0) := by dsimp [base0]; omega
      have hne1 : ¬ (base0 + 7 * idx.val + r = 1) := by dsimp [base0]; omega
      have hlt1 : ¬ (base0 + 7 * idx.val + r < 2 + n') := by dsimp [base0]; omega
      have hlt2 : ¬ (base0 + 7 * idx.val + r < base0) := by omega
      have hmod : (base0 + 7 * idx.val + r - base0) % 7 = r := by omega
      simp only [inA, hne0, hne1, hlt1, hlt2, ↓reduceDIte, ↓reduceIte, hmod, hr]
    have hinA_gad_eq0 : ∀ (idx : Fin m') (r : ℕ), r = 4 ∨ r = 6 →
        inA (base0 + 7 * idx.val + r) = inA (base0 + 7 * idx.val) := by
      intro idx r hr
      have hne0a : ¬ (base0 + 7 * idx.val + r = 0) := by dsimp [base0]; omega
      have hne1a : ¬ (base0 + 7 * idx.val + r = 1) := by dsimp [base0]; omega
      have hlt1a : ¬ (base0 + 7 * idx.val + r < 2 + n') := by dsimp [base0]; omega
      have hlt2a : ¬ (base0 + 7 * idx.val + r < base0) := by omega
      have hne0b : ¬ (base0 + 7 * idx.val = 0) := by dsimp [base0]; omega
      have hne1b : ¬ (base0 + 7 * idx.val = 1) := by dsimp [base0]; omega
      have hlt1b : ¬ (base0 + 7 * idx.val < 2 + n') := by dsimp [base0]; omega
      have hlt2b : ¬ (base0 + 7 * idx.val < base0) := by omega
      have hdiv_a : (base0 + 7 * idx.val + r - base0) / 7 = idx.val := by omega
      have hmod_a : (base0 + 7 * idx.val + r - base0) % 7 = r := by omega
      have hdiv_b : (base0 + 7 * idx.val - base0) / 7 = idx.val := by omega
      have hmod_b : (base0 + 7 * idx.val - base0) % 7 = 0 := by omega
      have hnr_a : ¬ (r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 5) := by omega
      have hnr_b : ¬ (0 = 1 ∨ 0 = 2 ∨ 0 = 3 ∨ 0 = 5) := by omega
      simp only [inA, hne0a, hne1a, hlt1a, hlt2a, hne0b, hne1b, hlt1b, hlt2b,
        ↓reduceDIte, ↓reduceIte, hdiv_a, hmod_a, hdiv_b, hmod_b, hnr_a, hnr_b]
    have hcanon : ∀ idx : Fin m',
        inA (base0 + 7 * idx.val + 1) = true ∧
        inA (base0 + 7 * idx.val + 2) = true ∧
        inA (base0 + 7 * idx.val + 3) = true ∧
        inA (base0 + 7 * idx.val + 4) = inA (base0 + 7 * idx.val) ∧
        inA (base0 + 7 * idx.val + 5) = true ∧
        inA (base0 + 7 * idx.val + 6) = inA (base0 + 7 * idx.val) := fun idx =>
      ⟨hinA_gad_true idx 1 (by omega),
       hinA_gad_true idx 2 (by omega),
       hinA_gad_true idx 3 (by omega),
       hinA_gad_eq0 idx 4 (by omega),
       hinA_gad_true idx 5 (by omega),
       hinA_gad_eq0 idx 6 (by omega)⟩
    have hgad_exact := countP_gadgetEdgesAux_exact inA h0A h1A base0 I'.edgeList hcanon
    have hinA_vtx : ∀ u : Fin n', inA (2 + u.val) = decide (u ∈ S) := by
      intro u
      have hne0 : ¬ (2 + u.val = 0) := by omega
      have hne1 : ¬ (2 + u.val = 1) := by omega
      have hlt : 2 + u.val < 2 + n' := by omega
      simp only [inA, hne0, hne1, hlt, ↓reduceDIte]
      have hsub : (⟨2 + u.val - 2, by omega⟩ : Fin n') = u := Fin.ext (by dsimp only; omega)
      rw [hsub]
    have hvtx_card : (Finset.univ.filter (fun u : Fin n' => inA (2 + u.val) = true)).card =
        I'.k₀ := by
      have : Finset.univ.filter (fun u : Fin n' => inA (2 + u.val) = true) = S := by
        ext u; simp [hinA_vtx]
      rw [this, hS_card]
    have hinA_edge : ∀ idx : Fin m',
        inA (base0 + 7 * idx.val) =
          (inA (2 + (I'.edgeList.get idx).1) && inA (2 + (I'.edgeList.get idx).2)) := by
      intro idx
      have hne0 : ¬ (base0 + 7 * idx.val = 0) := by dsimp [base0]; omega
      have hne1 : ¬ (base0 + 7 * idx.val = 1) := by dsimp [base0]; omega
      have hlt1 : ¬ (base0 + 7 * idx.val < 2 + n') := by dsimp [base0]; omega
      have hlt2 : ¬ (base0 + 7 * idx.val < base0) := by omega
      have hdiv0 : (base0 + 7 * idx.val - base0) / 7 = idx.val := by omega
      have hmod0 : (base0 + 7 * idx.val - base0) % 7 = 0 := by omega
      have hnr0 : ¬ (0 = 1 ∨ 0 = 2 ∨ 0 = 3 ∨ 0 = 5) := by omega
      have huv := hI'.1 (I'.edgeList.get idx) (List.get_mem _ _)
      have h1' : inA (2 + (I'.edgeList.get idx).1) =
          decide ((⟨(I'.edgeList.get idx).1, huv.1⟩ : Fin n') ∈ S) :=
        hinA_vtx ⟨(I'.edgeList.get idx).1, huv.1⟩
      have h2' : inA (2 + (I'.edgeList.get idx).2) =
          decide ((⟨(I'.edgeList.get idx).2, huv.2.1⟩ : Fin n') ∈ S) :=
        hinA_vtx ⟨(I'.edgeList.get idx).2, huv.2.1⟩
      rw [h1', h2']
      simp only [inA, hne0, hne1, hlt1, hlt2, ↓reduceDIte, ↓reduceIte, hdiv0, hmod0, hnr0,
        idx.isLt]
      rfl
    have hviol0 : gadgetViol inA base0 I'.edgeList = 0 := by
      have haux : ∀ (j : ℕ) (es' : List (ℕ × ℕ)),
          (∀ idx : Fin es'.length,
            inA (base0 + 7 * (j + idx.val)) =
              (inA (2 + (es'.get idx).1) && inA (2 + (es'.get idx).2))) →
          gadgetViol inA (base0 + 7 * j) es' = 0 := by
        intro j es'
        induction es' generalizing j with
        | nil => intro _; rfl
        | cons uv rest ih =>
          intro h
          rcases uv with ⟨u, v⟩
          have h0' := h ⟨0, by simp⟩
          simp only [add_zero, List.get_eq_getElem, List.getElem_cons_zero] at h0'
          have hrest : ∀ idx : Fin rest.length,
              inA (base0 + 7 * (j + 1 + idx.val)) =
                (inA (2 + (rest.get idx).1) && inA (2 + (rest.get idx).2)) := by
            intro idx
            have hi := h ⟨idx.val + 1, by simp [idx.isLt]⟩
            have heq : j + (idx.val + 1) = j + 1 + idx.val := by omega
            simpa only [heq, List.get_eq_getElem, List.getElem_cons_succ] using hi
          have hih := ih (j + 1) hrest
          have heq7 : base0 + 7 * j + 7 = base0 + 7 * (j + 1) := by omega
          simp only [gadgetViol, heq7, hih, h0', add_zero]
          cases inA (2 + u) <;> cases inA (2 + v) <;> rfl
      simpa using haux 0 I'.edgeList (by simpa using hinA_edge)
    have hTcnt_eq_T0 : gadgetTcnt inA base0 I'.edgeList = gadgetT0 inA base0 I'.edgeList := by
      have haux : ∀ (j : ℕ) (es' : List (ℕ × ℕ)),
          (∀ idx : Fin es'.length,
            inA (base0 + 7 * (j + idx.val)) =
              (inA (2 + (es'.get idx).1) && inA (2 + (es'.get idx).2))) →
          gadgetTcnt inA (base0 + 7 * j) es' = gadgetT0 inA (base0 + 7 * j) es' := by
        intro j es'
        induction es' generalizing j with
        | nil => intro _; rfl
        | cons uv rest ih =>
          intro h
          rcases uv with ⟨u, v⟩
          have h0' := h ⟨0, by simp⟩
          simp only [add_zero, List.get_eq_getElem, List.getElem_cons_zero] at h0'
          have hrest : ∀ idx : Fin rest.length,
              inA (base0 + 7 * (j + 1 + idx.val)) =
                (inA (2 + (rest.get idx).1) && inA (2 + (rest.get idx).2)) := by
            intro idx
            have hi := h ⟨idx.val + 1, by simp [idx.isLt]⟩
            have heq : j + (idx.val + 1) = j + 1 + idx.val := by omega
            simpa only [heq, List.get_eq_getElem, List.getElem_cons_succ] using hi
          have hih := ih (j + 1) hrest
          have heq7 : base0 + 7 * j + 7 = base0 + 7 * (j + 1) := by omega
          simp only [gadgetTcnt, gadgetT0, heq7, hih, h0']
          cases inA (2 + u) <;> cases inA (2 + v) <;> rfl
      simpa using haux 0 I'.edgeList (by simpa using hinA_edge)
    have hT0_eq_k : gadgetT0 inA base0 I'.edgeList = k := by
      rw [gadgetT0_eq_card]
      let T0 := Finset.univ.filter (fun idx : Fin m' =>
        inA (base0 + 7 * idx.val) = true ∧
        inA (2 + (I'.edgeList.get idx).1) = true ∧
        inA (2 + (I'.edgeList.get idx).2) = true)
      let f : Fin m' → Finset (Fin n') := fun idx =>
        have huv := hI'.1 (I'.edgeList.get idx) (List.get_mem _ _)
        {⟨(I'.edgeList.get idx).1, huv.1⟩, ⟨(I'.edgeList.get idx).2, huv.2.1⟩}
      have hf_bij : Set.BijOn f (T0 : Set (Fin m')) (S.powersetCard 2 : Set (Finset (Fin n'))) := by
        refine ⟨?_, ?_, ?_⟩
        · intro idx hidx
          have hmem := (Finset.mem_filter.mp hidx).2
          have huv := hI'.1 (I'.edgeList.get idx) (List.get_mem _ _)
          have huS : (⟨(I'.edgeList.get idx).1, huv.1⟩ : Fin n') ∈ S := by
            have := hinA_vtx ⟨(I'.edgeList.get idx).1, huv.1⟩
            rw [this, decide_eq_true_eq] at hmem
            exact hmem.2.1
          have hvS : (⟨(I'.edgeList.get idx).2, huv.2.1⟩ : Fin n') ∈ S := by
            have := hinA_vtx ⟨(I'.edgeList.get idx).2, huv.2.1⟩
            rw [this, decide_eq_true_eq] at hmem
            exact hmem.2.2
          rw [Finset.mem_coe, Finset.mem_powersetCard]
          refine ⟨?_, ?_⟩
          · intro w hw
            simp only [f, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          · exact Finset.card_pair (fun h => huv.2.2 (by simpa [Fin.ext_iff] using h))
        · intro i _ j _ hij
          have hpair : s((I'.edgeList.get i).1, (I'.edgeList.get i).2) =
              s((I'.edgeList.get j).1, (I'.edgeList.get j).2) := by
            have hi := hI'.1 (I'.edgeList.get i) (List.get_mem _ _)
            have h1 : (⟨(I'.edgeList.get i).1, hi.1⟩ : Fin n') ∈ f j := by
              rw [← hij]; simp [f]
            have h2 : (⟨(I'.edgeList.get i).2, hi.2.1⟩ : Fin n') ∈ f j := by
              rw [← hij]; simp [f]
            simp only [f, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
            rw [Sym2.eq_iff]
            rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exfalso; exact hi.2.2 (by omega)
            · exact Or.inl ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exfalso; exact hi.2.2 (by omega)
          exact hedge_inj i j hpair
        · intro P hP
          rw [Finset.mem_coe, Finset.mem_powersetCard] at hP
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hP.2
          have huS : u ∈ S := hP.1 (by simp)
          have hvS : v ∈ S := hP.1 (by simp)
          have hadj := hS_clq huS hvS huv
          simp only [CliqueInput.toSimpleGraph, SimpleGraph.fromRel_adj] at hadj
          have hex : ∃ idx : Fin m',
              I'.edgeList.get idx = (u.val, v.val) ∨ I'.edgeList.get idx = (v.val, u.val) := by
            rcases hadj.2 with h | h
            · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp h
              exact ⟨idx, Or.inl hidx⟩
            · obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp h
              exact ⟨idx, Or.inr hidx⟩
          obtain ⟨idx, hidx⟩ := hex
          refine ⟨idx, ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            have hu1 : inA (2 + u.val) = true := by rw [hinA_vtx]; simp [huS]
            have hv1 : inA (2 + v.val) = true := by rw [hinA_vtx]; simp [hvS]
            rcases hidx with hidx | hidx
            · rw [hinA_edge, hidx]; simp [hu1, hv1]
            · rw [hinA_edge, hidx]; simp [hu1, hv1]
          · ext w
            simp only [f, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
            rcases hidx with hidx | hidx
            · rw [hidx]
            · rw [hidx]; exact or_comm
      have hcard_eq := Finset.card_bij (fun idx _ => f idx)
        (fun idx hidx => hf_bij.1 hidx)
        (fun i hi j hj hij => hf_bij.2.1 hi hj hij)
        (fun P hP => by
          rcases hf_bij.2.2 hP with ⟨idx, hidx, hfi⟩
          exact ⟨idx, hidx, hfi⟩)
      rw [hcard_eq, Finset.card_powersetCard, hS_card]
    have hsplit1 : J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) =
        (vtxTermEdgesAux 2 n').countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) +
        (basePathEdgesAux (2 + n') (2 * k)).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) +
        (gadgetEdgesAux base0 I'.edgeList).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) := by
      dsimp [J, buildCut, base0, n', k]
      rw [List.countP_append, List.countP_append]
    have hsplit2 : J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) =
        (vtxTermEdgesAux 2 n').countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) +
        (basePathEdgesAux (2 + n') (2 * k)).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) +
        (gadgetEdgesAux base0 I'.edgeList).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) := by
      dsimp [J, buildCut, base0, n', k]
      rw [List.countP_append, List.countP_append]
    rw [hsplit1, hsplit2, hvtx.1, hvtx.2, hbase.1, hbase.2, hgad_b, hvtx_card]
    change _ ≤ 4 * m' + I'.k₀
    have hJk : J.k = k := rfl
    rw [hJk]
    omega
  · -- Backward: discounted s-t cut of cost ≤ 4*m' + k₀' → k₀'-clique
    rintro ⟨A, B, hcut, hcost_le⟩
    let inA : ℕ → Bool := fun x =>
      if hx : x < J.numVerts then decide ((⟨x, hx⟩ : Fin J.numVerts) ∈ A) else false
    have h0A : inA 0 = true := by
      rcases hcut.2.2.1 with ⟨h0, h0mem⟩
      have h0' : 0 < J.numVerts := h0
      have h0mem' : (⟨0, h0'⟩ : Fin J.numVerts) ∈ A := h0mem
      dsimp [inA]; rw [dif_pos h0']; exact decide_eq_true h0mem'
    have h1A : inA 1 = false := by
      rcases hcut.2.2.2 with ⟨h1, h1mem⟩
      have h1' : 1 < J.numVerts := h1
      have h1mem' : (⟨1, h1'⟩ : Fin J.numVerts) ∈ B := h1mem
      have h1notA : (⟨1, h1'⟩ : Fin J.numVerts) ∉ A :=
        fun h => Finset.disjoint_left.mp hcut.2.1 h h1mem'
      dsimp [inA]; rw [dif_pos h1']; exact decide_eq_false h1notA
    have hab := hcount_ab A B hcut
    dsimp only at hab
    have hcost := costExp_eq_of_one_two hcJ A B
    dsimp only at hcost
    rw [hcost, hab.1, hab.2] at hcost_le
    have hsplit1 : J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) =
        (vtxTermEdgesAux 2 n').countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) +
        (basePathEdgesAux (2 + n') (2 * k)).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) +
        (gadgetEdgesAux base0 I'.edgeList).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 1)) := by
      dsimp [J, buildCut, base0, n', k]
      rw [List.countP_append, List.countP_append]
    have hsplit2 : J.edges.countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) =
        (vtxTermEdgesAux 2 n').countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) +
        (basePathEdgesAux (2 + n') (2 * k)).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) +
        (gadgetEdgesAux base0 I'.edgeList).countP (fun e => (inA e.1.1 != inA e.1.2) && (e.2 == 2)) := by
      dsimp [J, buildCut, base0, n', k]
      rw [List.countP_append, List.countP_append]
    have hvtx := countP_vtxTermEdgesAux inA h1A 2 n'
    have hbase := countP_basePathEdgesAux inA h0A h1A (2 + n') (2 * k)
    have hgad := countP_gadgetEdgesAux_bounds inA h0A h1A base0 I'.edgeList
    have hTle := gadgetTcnt_le_T0_add_viol inA base0 I'.edgeList
    let S : Finset (Fin n') := Finset.univ.filter (fun u : Fin n' => inA (2 + u.val) = true)
    let T0 : Finset (Fin m') := Finset.univ.filter (fun idx : Fin m' =>
      inA (base0 + 7 * idx.val) = true ∧
      inA (2 + (I'.edgeList.get idx).1) = true ∧
      inA (2 + (I'.edgeList.get idx).2) = true)
    have hT0_card : gadgetT0 inA base0 I'.edgeList = T0.card := gadgetT0_eq_card inA base0 I'.edgeList
    have hmain_ineq : S.card + gadgetViol inA base0 I'.edgeList + (k - T0.card) ≤ I'.k₀ := by
      rw [hsplit1, hsplit2, hvtx.1, hvtx.2, hbase.1, hbase.2, hgad.1] at hcost_le
      have hJk : J.k = k := rfl
      have hJbud : J.budget = 4 * m' + I'.k₀ := rfl
      rw [hJk, hJbud] at hcost_le
      have hgad2 := hgad.2
      change 4 * m' + 2 * gadgetViol inA base0 I'.edgeList ≤ _ at hgad2
      have hScard : (Finset.univ.filter (fun u : Fin n' => inA (2 + u.val) = true)).card = S.card := rfl
      rw [hScard] at hcost_le
      omega
    let f : Fin m' → Finset (Fin n') := fun idx =>
      have huv := hI'.1 (I'.edgeList.get idx) (List.get_mem _ _)
      {⟨(I'.edgeList.get idx).1, huv.1⟩, ⟨(I'.edgeList.get idx).2, huv.2.1⟩}
    have hf_maps : ∀ idx ∈ T0, f idx ∈ S.powersetCard 2 := by
      intro idx hidx
      have hmem := (Finset.mem_filter.mp hidx).2
      have huv := hI'.1 (I'.edgeList.get idx) (List.get_mem _ _)
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro w hw
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem.2.2⟩
      · exact Finset.card_pair (fun h => huv.2.2 (by simpa [Fin.ext_iff] using h))
    have hf_inj : Set.InjOn f (T0 : Set (Fin m')) := by
      intro i _ j _ hij
      have hpair : s((I'.edgeList.get i).1, (I'.edgeList.get i).2) =
          s((I'.edgeList.get j).1, (I'.edgeList.get j).2) := by
        have hi := hI'.1 (I'.edgeList.get i) (List.get_mem _ _)
        have h1 : (⟨(I'.edgeList.get i).1, hi.1⟩ : Fin n') ∈ f j := by
          rw [← hij]; simp [f]
        have h2 : (⟨(I'.edgeList.get i).2, hi.2.1⟩ : Fin n') ∈ f j := by
          rw [← hij]; simp [f]
        simp only [f, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
        rw [Sym2.eq_iff]
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exfalso; exact hi.2.2 (by omega)
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exfalso; exact hi.2.2 (by omega)
      exact hedge_inj i j hpair
    have hT0_le_choose : T0.card ≤ Nat.choose S.card 2 := by
      have hsub : T0.image f ⊆ S.powersetCard 2 := by
        intro P hP
        rcases Finset.mem_image.mp hP with ⟨idx, hidx, rfl⟩
        exact hf_maps idx hidx
      have hcard_img : (T0.image f).card = T0.card := Finset.card_image_of_injOn hf_inj
      rw [← hcard_img]
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_powersetCard 2 S)
    have hS_card : S.card = I'.k₀ := by
      by_contra hne
      have hlt : S.card < I'.k₀ := by omega
      have hgap := choose_two_gap hk4 hlt
      omega
    have hT0_ge_k : k ≤ T0.card := by omega
    have himg_eq : T0.image f = S.powersetCard 2 := by
      apply Finset.eq_of_subset_of_card_le
      · intro P hP
        rcases Finset.mem_image.mp hP with ⟨idx, hidx, rfl⟩
        exact hf_maps idx hidx
      · rw [Finset.card_powersetCard, hS_card, Finset.card_image_of_injOn hf_inj]
        exact hT0_ge_k
    refine ⟨S, ?_, hS_card⟩
    intro u hu v hv huv
    have hpair_mem : ({u, v} : Finset (Fin n')) ∈ T0.image f := by
      rw [himg_eq, Finset.mem_powersetCard]
      refine ⟨?_, Finset.card_pair huv⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    rcases Finset.mem_image.mp hpair_mem with ⟨idx, _, hfi⟩
    have hi := hI'.1 (I'.edgeList.get idx) (List.get_mem _ _)
    have h1 : (⟨(I'.edgeList.get idx).1, hi.1⟩ : Fin n') ∈ ({u, v} : Finset (Fin n')) := by
      rw [← hfi]; simp [f]
    have h2 : (⟨(I'.edgeList.get idx).2, hi.2.1⟩ : Fin n') ∈ ({u, v} : Finset (Fin n')) := by
      rw [← hfi]; simp [f]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2
    simp only [CliqueInput.toSimpleGraph, SimpleGraph.fromRel_adj]
    refine ⟨huv, ?_⟩
    have hmem_idx : I'.edgeList.get idx ∈ I'.edgeList := List.get_mem _ _
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso; exact hi.2.2 (by omega)
    · left
      have heq : I'.edgeList.get idx = (u.val, v.val) := Prod.ext h1 h2
      rwa [← heq]
    · right
      have heq : I'.edgeList.get idx = (v.val, u.val) := Prod.ext h1 h2
      rwa [← heq]
    · exfalso; exact hi.2.2 (by omega)

lemma phi_properties {I : CliqueInput} (hI : I.Valid) :
    (Φ I).Valid ∧
    (Φ I).k ≤ (I.k₀ + 4) * (I.k₀ + 3) / 2 ∧
    (Φ I).maxCost ≤ 2 ∧
    (I.HasClique ↔ (Φ I).HasDiscountedSTCut) := by
  have hpadV : (padClique I).Valid := padClique_valid hI
  have hk4 : 4 ≤ (padClique I).k₀ := by dsimp [padClique]; omega
  have hm1 : 1 ≤ (padClique I).edgeList.length := by
    dsimp [padClique]; rw [length_paddedEdges]; omega
  refine ⟨buildCut_valid hpadV hk4 hm1, ?_, ?_, ?_⟩
  · dsimp [Φ, buildCut, padClique]
    rw [Nat.choose_two_right]
    have : I.k₀ + 4 - 1 = I.k₀ + 3 := by omega
    rw [this]
  · have hne : (padClique I).edgeList ≠ [] := by
      intro h; rw [h] at hm1; simp at hm1
    exact le_of_eq (buildCut_maxCost_eq_two hpadV hne)
  · exact hasClique_padClique_iff.trans (hasClique_iff_buildCut hpadV hk4)


/-! ### Step 4: Finite-Alphabet Multi-Stack Turing Machine (`FinTM2`) -/

def evals_mono {α : Type*} {f : α → Option α} {a : α} {b : Option α} {m₁ m₂ : ℕ}
    (h : StateTransition.EvalsToInTime f a b m₁) (hle : m₁ ≤ m₂) :
    StateTransition.EvalsToInTime f a b m₂ :=
  ⟨h.toEvalsTo, h.steps_le_m.trans hle⟩

def evals_step {α : Type*} {f : α → Option α} {a b : α} (h : f a = some b) :
    StateTransition.EvalsToInTime f a (some b) 1 :=
  ⟨⟨1, by simpa [flip] using h⟩, le_refl 1⟩

def evals_trans {α : Type*} {f : α → Option α} {a b : α} {c : Option α} {m₁ m₂ : ℕ}
    (h₁ : StateTransition.EvalsToInTime f a (some b) m₁)
    (h₂ : StateTransition.EvalsToInTime f b c m₂) :
    StateTransition.EvalsToInTime f a c (m₁ + m₂) :=
  evals_mono (StateTransition.EvalsToInTime.trans f m₁ m₂ a b c h₁ h₂)
    (Nat.le_of_eq (Nat.add_comm m₂ m₁))

abbrev TokId := Fin 5
def tokIn : TokId := ⟨0, by decide⟩
def tokOut : TokId := ⟨1, by decide⟩
def tokOutRev : TokId := ⟨2, by decide⟩
def tokEdges : TokId := ⟨3, by decide⟩
def tokEdgesTmp : TokId := ⟨4, by decide⟩

abbrev CntId := Fin 10
def cntN : CntId := ⟨0, by decide⟩
def cntK0 : CntId := ⟨1, by decide⟩
def cntM : CntId := ⟨2, by decide⟩
def cntK : CntId := ⟨3, by decide⟩
def cntCur : CntId := ⟨4, by decide⟩
def cntU : CntId := ⟨5, by decide⟩
def cntV : CntId := ⟨6, by decide⟩
def cntCnt : CntId := ⟨7, by decide⟩
def cntTmp1 : CntId := ⟨8, by decide⟩
def cntTmp2 : CntId := ⟨9, by decide⟩

abbrev TMK := TokId ⊕ CntId

abbrev tmΓ : TMK → Type
  | Sum.inl _ => Computability.Γ'
  | Sum.inr _ => Unit

lemma tmΓ_finite (i : TMK) : Finite (tmΓ i) := by
  cases i
  · dsimp [tmΓ]; infer_instance
  · dsimp [tmΓ]; infer_instance

inductive Label
  | parseN | parseK0 | parseEdges | revEdges
  | k4Done | crossLoop | crossIncM | padFinish
  | chooseLoop
  | hdrStart
  | vtxLoop | vtxIncCur | baseLoop | baseIncCur
  | gadgetReadBra | gadgetReadU | gadgetReadV | gadgetIncCur
  | flushOut
  | prepEdge (idx : Fin 10) (stage : Fin 5)
  | hdrEmit (idx : Fin 3) (stage : Fin 2)
  | addOp (idx : Fin 10) (stage : Fin 2)
  | emitEdge (idx : Fin 18) (stage : Fin 5)
  | clearOp (idx : Fin 7)
  deriving DecidableEq

abbrev LabelRep :=
  Fin 19 ⊕ (Fin 10 × Fin 5) ⊕ (Fin 3 × Fin 2) ⊕ (Fin 10 × Fin 2) ⊕ (Fin 18 × Fin 5) ⊕ Fin 7

def labelToRep : Label → LabelRep
  | .parseN => Sum.inl 0
  | .parseK0 => Sum.inl 1
  | .parseEdges => Sum.inl 2
  | .revEdges => Sum.inl 3
  | .k4Done => Sum.inl 4
  | .crossLoop => Sum.inl 5
  | .crossIncM => Sum.inl 6
  | .padFinish => Sum.inl 7
  | .chooseLoop => Sum.inl 8
  | .hdrStart => Sum.inl 9
  | .vtxLoop => Sum.inl 10
  | .vtxIncCur => Sum.inl 11
  | .baseLoop => Sum.inl 12
  | .baseIncCur => Sum.inl 13
  | .gadgetReadBra => Sum.inl 14
  | .gadgetReadU => Sum.inl 15
  | .gadgetReadV => Sum.inl 16
  | .gadgetIncCur => Sum.inl 17
  | .flushOut => Sum.inl 18
  | .prepEdge i s => Sum.inr (Sum.inl (i, s))
  | .hdrEmit i s => Sum.inr (Sum.inr (Sum.inl (i, s)))
  | .addOp i s => Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s))))
  | .emitEdge i s => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s)))))
  | .clearOp i => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))

def repToLabel : LabelRep → Label
  | Sum.inl ⟨0, _⟩ => .parseN
  | Sum.inl ⟨1, _⟩ => .parseK0
  | Sum.inl ⟨2, _⟩ => .parseEdges
  | Sum.inl ⟨3, _⟩ => .revEdges
  | Sum.inl ⟨4, _⟩ => .k4Done
  | Sum.inl ⟨5, _⟩ => .crossLoop
  | Sum.inl ⟨6, _⟩ => .crossIncM
  | Sum.inl ⟨7, _⟩ => .padFinish
  | Sum.inl ⟨8, _⟩ => .chooseLoop
  | Sum.inl ⟨9, _⟩ => .hdrStart
  | Sum.inl ⟨10, _⟩ => .vtxLoop
  | Sum.inl ⟨11, _⟩ => .vtxIncCur
  | Sum.inl ⟨12, _⟩ => .baseLoop
  | Sum.inl ⟨13, _⟩ => .baseIncCur
  | Sum.inl ⟨14, _⟩ => .gadgetReadBra
  | Sum.inl ⟨15, _⟩ => .gadgetReadU
  | Sum.inl ⟨16, _⟩ => .gadgetReadV
  | Sum.inl ⟨17, _⟩ => .gadgetIncCur
  | Sum.inl ⟨_, _⟩ => .flushOut
  | Sum.inr (Sum.inl (i, s)) => .prepEdge i s
  | Sum.inr (Sum.inr (Sum.inl (i, s))) => .hdrEmit i s
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s)))) => .addOp i s
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, s))))) => .emitEdge i s
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => .clearOp i

def labelEquiv : Label ≃ LabelRep where
  toFun := labelToRep
  invFun := repToLabel
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with a | (⟨i, s⟩ | ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, s⟩ | i)
    · fin_cases a <;> rfl
    all_goals rfl

abbrev TMReg := Option Computability.Γ'
abbrev TMStmt := Turing.TM2.Stmt tmΓ Label TMReg
abbrev TMCfg := Turing.TM2.Cfg tmΓ Label TMReg

def mkStk (t : TokId → List Computability.Γ') (c : CntId → ℕ) : (i : TMK) → List (tmΓ i)
  | Sum.inl ti => t ti
  | Sum.inr ci => List.replicate (c ci) ()

def mkCfg (l : Option Label) (t : TokId → List Computability.Γ') (c : CntId → ℕ) : TMCfg :=
  ⟨l, none, mkStk t c⟩

def mkTok (tIn tOut tOutRev tEdges tEdgesTmp : List Computability.Γ') :
    TokId → List Computability.Γ'
  | ⟨0, _⟩ => tIn
  | ⟨1, _⟩ => tOut
  | ⟨2, _⟩ => tOutRev
  | ⟨3, _⟩ => tEdges
  | ⟨_, _⟩ => tEdgesTmp

def mkCnt (vn vk0 vm vk vcur vu vv vcnt vtmp1 vtmp2 : ℕ) : CntId → ℕ
  | ⟨0, _⟩ => vn
  | ⟨1, _⟩ => vk0
  | ⟨2, _⟩ => vm
  | ⟨3, _⟩ => vk
  | ⟨4, _⟩ => vcur
  | ⟨5, _⟩ => vu
  | ⟨6, _⟩ => vv
  | ⟨7, _⟩ => vcnt
  | ⟨8, _⟩ => vtmp1
  | ⟨_, _⟩ => vtmp2

@[simp] lemma mkTok_in a b c d e : mkTok a b c d e tokIn = a := rfl
@[simp] lemma mkTok_out a b c d e : mkTok a b c d e tokOut = b := rfl
@[simp] lemma mkTok_outRev a b c d e : mkTok a b c d e tokOutRev = c := rfl
@[simp] lemma mkTok_edges a b c d e : mkTok a b c d e tokEdges = d := rfl
@[simp] lemma mkTok_edgesTmp a b c d e : mkTok a b c d e tokEdgesTmp = e := rfl

@[simp] lemma update_mkTok_in a b c d e x :
    Function.update (mkTok a b c d e) tokIn x = mkTok x b c d e := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkTok_out a b c d e x :
    Function.update (mkTok a b c d e) tokOut x = mkTok a x c d e := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkTok_outRev a b c d e x :
    Function.update (mkTok a b c d e) tokOutRev x = mkTok a b x d e := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkTok_edges a b c d e x :
    Function.update (mkTok a b c d e) tokEdges x = mkTok a b c x e := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkTok_edgesTmp a b c d e x :
    Function.update (mkTok a b c d e) tokEdgesTmp x = mkTok a b c d x := by
  funext i; fin_cases i <;> rfl

@[simp] lemma mkCnt_n v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntN = v0 := rfl
@[simp] lemma mkCnt_k0 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntK0 = v1 := rfl
@[simp] lemma mkCnt_m v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntM = v2 := rfl
@[simp] lemma mkCnt_k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntK = v3 := rfl
@[simp] lemma mkCnt_cur v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntCur = v4 := rfl
@[simp] lemma mkCnt_u v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntU = v5 := rfl
@[simp] lemma mkCnt_v v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntV = v6 := rfl
@[simp] lemma mkCnt_cnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntCnt = v7 := rfl
@[simp] lemma mkCnt_tmp1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntTmp1 = v8 := rfl
@[simp] lemma mkCnt_tmp2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 cntTmp2 = v9 := rfl

@[simp] lemma update_mkCnt_n v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x :
    Function.update (mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) cntN x = mkCnt x v1 v2 v3 v4 v5 v6 v7 v8 v9 := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkCnt_k0 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x :
    Function.update (mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) cntK0 x = mkCnt v0 x v2 v3 v4 v5 v6 v7 v8 v9 := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkCnt_m v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x :
    Function.update (mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) cntM x = mkCnt v0 v1 x v3 v4 v5 v6 v7 v8 v9 := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkCnt_k v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x :
    Function.update (mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) cntK x = mkCnt v0 v1 v2 x v4 v5 v6 v7 v8 v9 := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkCnt_cur v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x :
    Function.update (mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) cntCur x = mkCnt v0 v1 v2 v3 x v5 v6 v7 v8 v9 := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkCnt_cnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x :
    Function.update (mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) cntCnt x = mkCnt v0 v1 v2 v3 v4 v5 v6 x v8 v9 := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkCnt_tmp1 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x :
    Function.update (mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) cntTmp1 x = mkCnt v0 v1 v2 v3 v4 v5 v6 v7 x v9 := by
  funext i; fin_cases i <;> rfl
@[simp] lemma update_mkCnt_tmp2 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 x :
    Function.update (mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9) cntTmp2 x = mkCnt v0 v1 v2 v3 v4 v5 v6 v7 v8 x := by
  funext i; fin_cases i <;> rfl

lemma mkStk_update_tok (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (ti : TokId) (xs : List Computability.Γ') :
    Function.update (mkStk t c) (Sum.inl ti) xs = mkStk (Function.update t ti xs) c := by
  funext i; cases i with
  | inl tj =>
    by_cases h : tj = ti
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]
  | inr cj => simp [Function.update, mkStk]

lemma mkStk_update_cnt (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (ci : CntId) (v : ℕ) :
    Function.update (mkStk t c) (Sum.inr ci) (List.replicate v ()) =
      mkStk t (Function.update c ci v) := by
  funext i; cases i with
  | inl tj => simp [Function.update, mkStk]
  | inr cj =>
    by_cases h : cj = ci
    · subst h; simp [Function.update, mkStk]
    · simp [Function.update, mkStk, h]

lemma mkStk_push_cnt (t : TokId → List Computability.Γ') (c : CntId → ℕ) (ci : CntId) :
    Function.update (mkStk t c) (Sum.inr ci) (() :: mkStk t c (Sum.inr ci)) =
      mkStk t (Function.update c ci (c ci + 1)) := by
  have h : (() :: mkStk t c (Sum.inr ci)) = List.replicate (c ci + 1) () := by
    simp [mkStk, List.replicate_succ]
  rw [h, mkStk_update_cnt]

def gotoStmt (l : Label) : TMStmt :=
  Turing.TM2.Stmt.load (fun _ => none) (Turing.TM2.Stmt.goto (fun _ => l))

def pushUnitN (ci : CntId) : ℕ → TMStmt → TMStmt
  | 0, q => q
  | k + 1, q => Turing.TM2.Stmt.push (Sum.inr ci) (fun _ => ()) (pushUnitN ci k q)

def pushTokList (ti : TokId) : List Computability.Γ' → TMStmt → TMStmt
  | [], q => q
  | g :: gs, q => Turing.TM2.Stmt.push (Sum.inl ti) (fun _ => g) (pushTokList ti gs q)

def popCnt (ci : CntId) (qSome qNone : TMStmt) : TMStmt :=
  Turing.TM2.Stmt.pop (Sum.inr ci)
    (fun _ o => if o.isSome then some (Computability.Γ'.bit true) else none)
    (Turing.TM2.Stmt.branch (fun v => v.isSome)
      (Turing.TM2.Stmt.load (fun _ => none) qSome)
      (Turing.TM2.Stmt.load (fun _ => none) qNone))

lemma stepAux_gotoStmt (l : Label) (v : TMReg)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    Turing.TM2.stepAux (gotoStmt l) v (mkStk t c) = mkCfg (some l) t c := rfl

lemma stepAux_pushUnitN (ci : CntId) (k : ℕ) (q : TMStmt) (v : TMReg)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    Turing.TM2.stepAux (pushUnitN ci k q) v (mkStk t c) =
      Turing.TM2.stepAux q v (mkStk t (Function.update c ci (c ci + k))) := by
  induction k generalizing c with
  | zero => simp [pushUnitN, Function.update_eq_self]
  | succ k ih =>
    change Turing.TM2.stepAux (pushUnitN ci k q) v
      (Function.update (mkStk t c) (Sum.inr ci) (() :: mkStk t c (Sum.inr ci))) = _
    rw [mkStk_push_cnt, ih, Function.update_self, Function.update_idem]
    have h : c ci + 1 + k = c ci + (k + 1) := by omega
    rw [h]

lemma stepAux_pushTokList (ti : TokId) (xs : List Computability.Γ') (q : TMStmt) (v : TMReg)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    Turing.TM2.stepAux (pushTokList ti xs q) v (mkStk t c) =
      Turing.TM2.stepAux q v (mkStk (Function.update t ti (xs.reverse ++ t ti)) c) := by
  induction xs generalizing t with
  | nil => simp [pushTokList, Function.update_eq_self]
  | cons g gs ih =>
    change Turing.TM2.stepAux (pushTokList ti gs q) v
      (Function.update (mkStk t c) (Sum.inl ti) (g :: t ti)) = _
    rw [mkStk_update_tok, ih, Function.update_self, Function.update_idem]
    simp [List.reverse_cons, List.append_assoc]

lemma stepAux_popCnt_succ (ci : CntId) (qSome qNone : TMStmt) (v : TMReg)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) {r : ℕ} (hr : c ci = r + 1) :
    Turing.TM2.stepAux (popCnt ci qSome qNone) v (mkStk t c) =
      Turing.TM2.stepAux qSome none (mkStk t (Function.update c ci r)) := by
  dsimp only [popCnt]
  change Turing.TM2.stepAux _
    (if (List.replicate (c ci) ()).head?.isSome then some (Computability.Γ'.bit true) else none)
    (Function.update (mkStk t c) (Sum.inr ci) (List.replicate (c ci) ()).tail) = _
  rw [hr]
  change Turing.TM2.stepAux qSome none
    (Function.update (mkStk t c) (Sum.inr ci) (List.replicate r ())) = _
  rw [mkStk_update_cnt]

lemma stepAux_popCnt_zero (ci : CntId) (qSome qNone : TMStmt) (v : TMReg)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) (h0 : c ci = 0) :
    Turing.TM2.stepAux (popCnt ci qSome qNone) v (mkStk t c) =
      Turing.TM2.stepAux qNone none (mkStk t c) := by
  dsimp only [popCnt]
  change Turing.TM2.stepAux _
    (if (List.replicate (c ci) ()).head?.isSome then some (Computability.Γ'.bit true) else none)
    (Function.update (mkStk t c) (Sum.inr ci) (List.replicate (c ci) ()).tail) = _
  rw [h0]
  change Turing.TM2.stepAux qNone none
    (Function.update (mkStk t c) (Sum.inr ci) (List.replicate 0 ())) = _
  rw [mkStk_update_cnt, ← h0, Function.update_eq_self]

/-! ### Transition tables -/

structure PrepSpec where
  uSrc : CntId
  uOff : ℕ
  vSrc : CntId
  vOff : ℕ
  next : Label

def prepSpec : Fin 10 → PrepSpec
  | ⟨0, _⟩ => ⟨cntN, 2, cntN, 3, .prepEdge 1 0⟩
  | ⟨1, _⟩ => ⟨cntN, 1, cntN, 3, .prepEdge 2 0⟩
  | ⟨2, _⟩ => ⟨cntN, 1, cntN, 2, .prepEdge 3 0⟩
  | ⟨3, _⟩ => ⟨cntN, 0, cntN, 3, .prepEdge 4 0⟩
  | ⟨4, _⟩ => ⟨cntN, 0, cntN, 2, .prepEdge 5 0⟩
  | ⟨5, _⟩ => ⟨cntN, 0, cntN, 1, .k4Done⟩
  | ⟨6, _⟩ => ⟨cntCnt, 0, cntN, 3, .prepEdge 7 0⟩
  | ⟨7, _⟩ => ⟨cntCnt, 0, cntN, 2, .prepEdge 8 0⟩
  | ⟨8, _⟩ => ⟨cntCnt, 0, cntN, 1, .prepEdge 9 0⟩
  | ⟨_, _⟩ => ⟨cntCnt, 0, cntN, 0, .crossIncM⟩

structure AddSpec where
  src : CntId
  dst : CntId
  mult : ℕ
  next : Label

def addSpec : Fin 10 → AddSpec
  | ⟨0, _⟩ => ⟨cntN, cntCnt, 1, .crossLoop⟩
  | ⟨1, _⟩ => ⟨cntK0, cntCnt, 1, .chooseLoop⟩
  | ⟨2, _⟩ => ⟨cntCnt, cntK, 1, .chooseLoop⟩
  | ⟨3, _⟩ => ⟨cntN, cntTmp2, 1, .addOp 4 0⟩
  | ⟨4, _⟩ => ⟨cntK, cntTmp2, 2, .addOp 5 0⟩
  | ⟨5, _⟩ => ⟨cntM, cntTmp2, 7, .hdrEmit 0 0⟩
  | ⟨6, _⟩ => ⟨cntM, cntTmp2, 4, .addOp 7 0⟩
  | ⟨7, _⟩ => ⟨cntK0, cntTmp2, 1, .hdrEmit 2 0⟩
  | ⟨8, _⟩ => ⟨cntN, cntCnt, 1, .vtxLoop⟩
  | ⟨_, _⟩ => ⟨cntK, cntCnt, 2, .baseLoop⟩

structure EdgeSpec where
  xSrc : Option CntId
  xOff : ℕ
  ySrc : Option CntId
  yOff : ℕ
  cost : ℕ
  next : Label

def edgeSpec : Fin 18 → EdgeSpec
  | ⟨0, _⟩ => ⟨some cntCur, 0, none, 1, 1, .vtxIncCur⟩
  | ⟨1, _⟩ => ⟨none, 0, some cntCur, 0, 1, .emitEdge 2 0⟩
  | ⟨2, _⟩ => ⟨some cntCur, 0, none, 1, 1, .baseIncCur⟩
  | ⟨3, _⟩ => ⟨some cntCur, 0, none, 1, 2, .emitEdge 4 0⟩
  | ⟨4, _⟩ => ⟨none, 0, some cntCur, 1, 1, .emitEdge 5 0⟩
  | ⟨5, _⟩ => ⟨some cntCur, 1, some cntCur, 0, 1, .emitEdge 6 0⟩
  | ⟨6, _⟩ => ⟨none, 0, some cntCur, 2, 1, .emitEdge 7 0⟩
  | ⟨7, _⟩ => ⟨some cntCur, 2, some cntCur, 0, 1, .emitEdge 8 0⟩
  | ⟨8, _⟩ => ⟨none, 0, some cntCur, 3, 1, .emitEdge 9 0⟩
  | ⟨9, _⟩ => ⟨some cntCur, 3, some cntU, 2, 1, .emitEdge 10 0⟩
  | ⟨10, _⟩ => ⟨some cntU, 2, some cntCur, 0, 1, .emitEdge 11 0⟩
  | ⟨11, _⟩ => ⟨some cntCur, 0, some cntCur, 4, 1, .emitEdge 12 0⟩
  | ⟨12, _⟩ => ⟨some cntCur, 4, none, 1, 1, .emitEdge 13 0⟩
  | ⟨13, _⟩ => ⟨none, 0, some cntCur, 5, 1, .emitEdge 14 0⟩
  | ⟨14, _⟩ => ⟨some cntCur, 5, some cntV, 2, 1, .emitEdge 15 0⟩
  | ⟨15, _⟩ => ⟨some cntV, 2, some cntCur, 0, 1, .emitEdge 16 0⟩
  | ⟨16, _⟩ => ⟨some cntCur, 0, some cntCur, 6, 1, .emitEdge 17 0⟩
  | ⟨_, _⟩ => ⟨some cntCur, 6, none, 1, 1, .clearOp 0⟩

def clearSpec : Fin 7 → CntId × Label
  | ⟨0, _⟩ => (cntU, .clearOp 1)
  | ⟨1, _⟩ => (cntV, .gadgetIncCur)
  | ⟨2, _⟩ => (cntN, .clearOp 3)
  | ⟨3, _⟩ => (cntK0, .clearOp 4)
  | ⟨4, _⟩ => (cntM, .clearOp 5)
  | ⟨5, _⟩ => (cntK, .clearOp 6)
  | ⟨_, _⟩ => (cntCur, .flushOut)

def optCntVal (c : CntId → ℕ) : Option CntId → ℕ
  | none => 0
  | some ci => c ci

def tmProg : Label → TMStmt
  | .parseN =>
      Turing.TM2.Stmt.pop (Sum.inl tokIn) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v == some (Computability.Γ'.bit true))
          (pushUnitN cntN 1 (gotoStmt .parseN))
          (gotoStmt .parseK0))
  | .parseK0 =>
      Turing.TM2.Stmt.pop (Sum.inl tokIn) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v == some (Computability.Γ'.bit true))
          (pushUnitN cntK0 1 (gotoStmt .parseK0))
          (gotoStmt .parseEdges))
  | .parseEdges =>
      Turing.TM2.Stmt.pop (Sum.inl tokIn) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v.isSome)
          (Turing.TM2.Stmt.push (Sum.inl tokEdgesTmp) (fun v => v.getD Computability.Γ'.blank)
            (Turing.TM2.Stmt.branch (fun v => v == some Computability.Γ'.bra)
              (pushUnitN cntM 1 (gotoStmt .parseEdges))
              (gotoStmt .parseEdges)))
          (gotoStmt .revEdges))
  | .revEdges =>
      Turing.TM2.Stmt.pop (Sum.inl tokEdgesTmp) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v.isSome)
          (Turing.TM2.Stmt.push (Sum.inl tokEdges) (fun v => v.getD Computability.Γ'.blank)
            (gotoStmt .revEdges))
          (gotoStmt (.prepEdge 0 0)))
  | .prepEdge idx stage =>
      let sp := prepSpec idx
      match stage with
      | ⟨0, _⟩ =>
          pushTokList tokEdges ([Computability.Γ'.ket] ++ encUnary sp.vOff)
            (gotoStmt (.prepEdge idx 1))
      | ⟨1, _⟩ =>
          popCnt sp.vSrc
            (pushUnitN cntTmp1 1
              (pushTokList tokEdges [Computability.Γ'.bit true] (gotoStmt (.prepEdge idx 1))))
            (gotoStmt (.prepEdge idx 2))
      | ⟨2, _⟩ =>
          popCnt cntTmp1
            (pushUnitN sp.vSrc 1 (gotoStmt (.prepEdge idx 2)))
            (pushTokList tokEdges ([Computability.Γ'.comma] ++ encUnary sp.uOff)
              (gotoStmt (.prepEdge idx 3)))
      | ⟨3, _⟩ =>
          popCnt sp.uSrc
            (pushUnitN cntTmp1 1
              (pushTokList tokEdges [Computability.Γ'.bit true] (gotoStmt (.prepEdge idx 3))))
            (gotoStmt (.prepEdge idx 4))
      | ⟨_, _⟩ =>
          popCnt cntTmp1
            (pushUnitN sp.uSrc 1 (gotoStmt (.prepEdge idx 4)))
            (pushTokList tokEdges [Computability.Γ'.bra] (gotoStmt sp.next))
  | .k4Done =>
      pushUnitN cntM 6 (gotoStmt (.addOp 0 0))
  | .crossLoop =>
      popCnt cntCnt
        (gotoStmt (.prepEdge 6 0))
        (gotoStmt .padFinish)
  | .crossIncM =>
      pushUnitN cntM 4 (gotoStmt .crossLoop)
  | .padFinish =>
      pushUnitN cntN 4 (pushUnitN cntK0 4 (gotoStmt (.addOp 1 0)))
  | .chooseLoop =>
      popCnt cntCnt
        (gotoStmt (.addOp 2 0))
        (gotoStmt .hdrStart)
  | .hdrStart =>
      pushUnitN cntTmp2 2 (gotoStmt (.addOp 3 0))
  | .hdrEmit idx stage =>
      match idx, stage with
      | ⟨0, _⟩, ⟨0, _⟩ =>
          popCnt cntTmp2
            (pushTokList tokOutRev [Computability.Γ'.bit true] (gotoStmt (.hdrEmit 0 0)))
            (pushTokList tokOutRev
              [Computability.Γ'.comma, Computability.Γ'.comma,
               Computability.Γ'.bit true, Computability.Γ'.comma]
              (gotoStmt (.hdrEmit 1 0)))
      | ⟨1, _⟩, ⟨0, _⟩ =>
          popCnt cntK
            (pushUnitN cntTmp1 1
              (pushTokList tokOutRev [Computability.Γ'.bit true] (gotoStmt (.hdrEmit 1 0))))
            (gotoStmt (.hdrEmit 1 1))
      | ⟨1, _⟩, ⟨1, _⟩ =>
          popCnt cntTmp1
            (pushUnitN cntK 1 (gotoStmt (.hdrEmit 1 1)))
            (pushTokList tokOutRev [Computability.Γ'.comma] (gotoStmt (.addOp 6 0)))
      | ⟨2, _⟩, ⟨0, _⟩ =>
          popCnt cntTmp2
            (pushTokList tokOutRev [Computability.Γ'.bit true] (gotoStmt (.hdrEmit 2 0)))
            (pushTokList tokOutRev [Computability.Γ'.comma]
              (pushUnitN cntCur 2 (gotoStmt (.addOp 8 0))))
      | _, _ => Turing.TM2.Stmt.load (fun _ => none) Turing.TM2.Stmt.halt
  | .addOp idx stage =>
      let sp := addSpec idx
      match stage with
      | ⟨0, _⟩ =>
          popCnt sp.src
            (pushUnitN cntTmp1 1 (pushUnitN sp.dst sp.mult (gotoStmt (.addOp idx 0))))
            (gotoStmt (.addOp idx 1))
      | ⟨_, _⟩ =>
          popCnt cntTmp1
            (pushUnitN sp.src 1 (gotoStmt (.addOp idx 1)))
            (gotoStmt sp.next)
  | .vtxLoop =>
      popCnt cntCnt
        (gotoStmt (.emitEdge 0 0))
        (gotoStmt (.addOp 9 0))
  | .vtxIncCur =>
      pushUnitN cntCur 1 (gotoStmt .vtxLoop)
  | .baseLoop =>
      popCnt cntCnt
        (gotoStmt (.emitEdge 1 0))
        (gotoStmt .gadgetReadBra)
  | .baseIncCur =>
      pushUnitN cntCur 1 (gotoStmt .baseLoop)
  | .gadgetReadBra =>
      Turing.TM2.Stmt.pop (Sum.inl tokEdges) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v.isSome)
          (gotoStmt .gadgetReadU)
          (gotoStmt (.clearOp 2)))
  | .gadgetReadU =>
      Turing.TM2.Stmt.pop (Sum.inl tokEdges) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v == some (Computability.Γ'.bit true))
          (pushUnitN cntU 1 (gotoStmt .gadgetReadU))
          (gotoStmt .gadgetReadV))
  | .gadgetReadV =>
      Turing.TM2.Stmt.pop (Sum.inl tokEdges) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v == some (Computability.Γ'.bit true))
          (pushUnitN cntV 1 (gotoStmt .gadgetReadV))
          (gotoStmt (.emitEdge 3 0)))
  | .gadgetIncCur =>
      pushUnitN cntCur 7 (gotoStmt .gadgetReadBra)
  | .emitEdge idx stage =>
      let sp := edgeSpec idx
      match stage with
      | ⟨0, _⟩ =>
          pushTokList tokOutRev ([Computability.Γ'.bra] ++ encUnary sp.xOff)
            (gotoStmt (.emitEdge idx 1))
      | ⟨1, _⟩ =>
          match sp.xSrc with
          | some cx =>
              popCnt cx
                (pushUnitN cntTmp1 1
                  (pushTokList tokOutRev [Computability.Γ'.bit true]
                    (gotoStmt (.emitEdge idx 1))))
                (gotoStmt (.emitEdge idx 2))
          | none => gotoStmt (.emitEdge idx 2)
      | ⟨2, _⟩ =>
          match sp.xSrc with
          | some cx =>
              popCnt cntTmp1
                (pushUnitN cx 1 (gotoStmt (.emitEdge idx 2)))
                (pushTokList tokOutRev ([Computability.Γ'.comma] ++ encUnary sp.yOff)
                  (gotoStmt (.emitEdge idx 3)))
          | none =>
              pushTokList tokOutRev ([Computability.Γ'.comma] ++ encUnary sp.yOff)
                (gotoStmt (.emitEdge idx 3))
      | ⟨3, _⟩ =>
          match sp.ySrc with
          | some cy =>
              popCnt cy
                (pushUnitN cntTmp1 1
                  (pushTokList tokOutRev [Computability.Γ'.bit true]
                    (gotoStmt (.emitEdge idx 3))))
                (gotoStmt (.emitEdge idx 4))
          | none => gotoStmt (.emitEdge idx 4)
      | ⟨_, _⟩ =>
          match sp.ySrc with
          | some cy =>
              popCnt cntTmp1
                (pushUnitN cy 1 (gotoStmt (.emitEdge idx 4)))
                (pushTokList tokOutRev
                  ([Computability.Γ'.comma] ++ encUnary sp.cost ++ [Computability.Γ'.ket])
                  (gotoStmt sp.next))
          | none =>
              pushTokList tokOutRev
                ([Computability.Γ'.comma] ++ encUnary sp.cost ++ [Computability.Γ'.ket])
                (gotoStmt sp.next)
  | .clearOp idx =>
      let (ci, nxt) := clearSpec idx
      popCnt ci (gotoStmt (.clearOp idx)) (gotoStmt nxt)
  | .flushOut =>
      Turing.TM2.Stmt.pop (Sum.inl tokOutRev) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v.isSome)
          (Turing.TM2.Stmt.push (Sum.inl tokOut) (fun v => v.getD Computability.Γ'.blank)
            (gotoStmt .flushOut))
          (Turing.TM2.Stmt.load (fun _ => none) Turing.TM2.Stmt.halt))

abbrev tmStep : TMCfg → Option TMCfg := Turing.TM2.step tmProg

def reductionTM : Turing.FinTM2 where
  K := TMK
  kDecidableEq := inferInstance
  kFin := inferInstance
  k₀ := Sum.inl tokIn
  k₁ := Sum.inl tokOut
  Γ := tmΓ
  Λ := Label
  main := .parseN
  ΛFin := Fintype.ofEquiv LabelRep labelEquiv.symm
  σ := TMReg
  initialState := none
  σFin := inferInstance
  Γk₀Fin := inferInstance
  m := tmProg

def reductionAux : Turing.TM2ComputableAux Computability.Γ' Computability.Γ' where
  tm := reductionTM
  inputAlphabet := Equiv.refl Computability.Γ'
  outputAlphabet := Equiv.refl Computability.Γ'

/-! ### Subroutine Evaluation Specifications -/

lemma tmStep_mkCfg (l : Label) (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    tmStep (mkCfg (some l) t c) =
      some (Turing.TM2.stepAux (tmProg l) none (mkStk t c)) := rfl

lemma evals_drain_loop (l : Label) (ci : CntId) (qDone : TMStmt)
    (hprog : tmProg l = popCnt ci (gotoStmt l) qDone)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some l) t c)
      (some (Turing.TM2.stepAux qDone none (mkStk t (Function.update c ci 0))))
      (c ci + 1)) := by
  generalize hval : c ci = k
  induction k generalizing c with
  | zero =>
    refine ⟨evals_step ?_⟩
    rw [tmStep_mkCfg, hprog, stepAux_popCnt_zero _ _ _ _ _ _ hval, ← hval, Function.update_eq_self]
  | succ r ih =>
    have h1 : tmStep (mkCfg (some l) t c) =
        some (mkCfg (some l) t (Function.update c ci r)) := by
      rw [tmStep_mkCfg, hprog, stepAux_popCnt_succ _ _ _ _ _ _ hval, stepAux_gotoStmt]
    obtain ⟨hrest⟩ := ih (Function.update c ci r) (Function.update_self ci r c)
    rw [Function.update_idem] at hrest
    exact ⟨evals_mono (evals_trans (evals_step h1) hrest) (by omega)⟩

lemma evals_clearOp (idx : Fin 7) (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    let (ci, nxt) := clearSpec idx
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.clearOp idx)) t c)
      (some (mkCfg (some nxt) t (Function.update c ci 0)))
      (c ci + 1)) := by
  dsimp only
  have hprog : tmProg (.clearOp idx) =
      popCnt (clearSpec idx).1 (gotoStmt (.clearOp idx)) (gotoStmt (clearSpec idx).2) := rfl
  simpa only [stepAux_gotoStmt] using
    evals_drain_loop (.clearOp idx) (clearSpec idx).1 (gotoStmt (clearSpec idx).2) hprog t c

lemma evals_restore_tmp1 (l : Label) (ci : CntId) (qDone : TMStmt) (hne : ci ≠ cntTmp1)
    (hprog : tmProg l = popCnt cntTmp1 (pushUnitN ci 1 (gotoStmt l)) qDone)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some l) t c)
      (some (Turing.TM2.stepAux qDone none
        (mkStk t (Function.update (Function.update c ci (c ci + c cntTmp1)) cntTmp1 0))))
      (c cntTmp1 + 1)) := by
  generalize hval : c cntTmp1 = k
  induction k generalizing c with
  | zero =>
    refine ⟨evals_step ?_⟩
    rw [tmStep_mkCfg, hprog, stepAux_popCnt_zero _ _ _ _ _ _ hval]
    have hupd : Function.update (Function.update c ci (c ci + 0)) cntTmp1 0 = c := by
      rw [Nat.add_zero, Function.update_eq_self, ← hval, Function.update_eq_self]
    rw [hupd]
  | succ r ih =>
    have h1 : tmStep (mkCfg (some l) t c) =
        some (mkCfg (some l) t (Function.update (Function.update c cntTmp1 r) ci (c ci + 1))) := by
      rw [tmStep_mkCfg, hprog, stepAux_popCnt_succ _ _ _ _ _ _ hval, stepAux_pushUnitN,
        stepAux_gotoStmt, Function.update_of_ne hne]
    let c' := Function.update (Function.update c cntTmp1 r) ci (c ci + 1)
    have hc'_tmp : c' cntTmp1 = r := by
      dsimp [c']; rw [Function.update_of_ne hne.symm, Function.update_self]
    obtain ⟨hrest⟩ := ih c' hc'_tmp
    have hceq : Function.update (Function.update c' ci (c' ci + r)) cntTmp1 0 =
        Function.update (Function.update c ci (c ci + (r + 1))) cntTmp1 0 := by
      dsimp [c']
      rw [Function.update_self, Function.update_idem, Function.update_comm hne.symm,
        Function.update_idem]
      have ha : c ci + 1 + r = c ci + (r + 1) := by omega
      rw [ha]
    rw [hceq] at hrest
    exact ⟨evals_mono (evals_trans (evals_step h1) hrest) (by omega)⟩

lemma addSpec_ne (idx : Fin 10) :
    (addSpec idx).src ≠ (addSpec idx).dst ∧
    (addSpec idx).src ≠ cntTmp1 ∧
    (addSpec idx).dst ≠ cntTmp1 := by
  fin_cases idx <;> decide

lemma evals_addOp_stage0 (idx : Fin 10) (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    let sp := addSpec idx
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.addOp idx 0)) t c)
      (some (mkCfg (some (.addOp idx 1)) t
        (Function.update
          (Function.update (Function.update c sp.src 0) cntTmp1 (c cntTmp1 + c sp.src))
          sp.dst (c sp.dst + sp.mult * c sp.src))))
      (c sp.src + 1)) := by
  dsimp only
  have ⟨hnd, hst, hdt⟩ := addSpec_ne idx
  set sp := addSpec idx
  generalize hval : c sp.src = k
  induction k generalizing c with
  | zero =>
    refine ⟨evals_step ?_⟩
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux
      (popCnt sp.src (pushUnitN cntTmp1 1 (pushUnitN sp.dst sp.mult (gotoStmt (.addOp idx 0))))
        (gotoStmt (.addOp idx 1))) none (mkStk t c)) = _
    rw [stepAux_popCnt_zero _ _ _ _ _ _ hval, stepAux_gotoStmt]
    have hupd : Function.update (Function.update (Function.update c sp.src 0) cntTmp1 (c cntTmp1 + 0))
        sp.dst (c sp.dst + sp.mult * 0) = c := by
      rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero, ← hval, Function.update_eq_self,
        Function.update_eq_self, Function.update_eq_self]
    rw [hupd]
  | succ r ih =>
    let c' := Function.update
      (Function.update (Function.update c sp.src r) cntTmp1 (c cntTmp1 + 1))
      sp.dst (c sp.dst + sp.mult)
    have h1 : tmStep (mkCfg (some (.addOp idx 0)) t c) =
        some (mkCfg (some (.addOp idx 0)) t c') := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux
        (popCnt sp.src (pushUnitN cntTmp1 1 (pushUnitN sp.dst sp.mult (gotoStmt (.addOp idx 0))))
          (gotoStmt (.addOp idx 1))) none (mkStk t c)) = _
      rw [stepAux_popCnt_succ _ _ _ _ _ _ hval, stepAux_pushUnitN, stepAux_pushUnitN,
        stepAux_gotoStmt]
      simp [c', Function.update_of_ne hst.symm, Function.update_of_ne hdt,
        Function.update_of_ne hnd.symm]
    have hc'_src : c' sp.src = r := by
      dsimp [c']
      rw [Function.update_of_ne hnd, Function.update_of_ne hst, Function.update_self]
    obtain ⟨hrest⟩ := ih c' hc'_src
    have hceq : Function.update
        (Function.update (Function.update c' sp.src 0) cntTmp1 (c' cntTmp1 + r))
        sp.dst (c' sp.dst + sp.mult * r) =
      Function.update
        (Function.update (Function.update c sp.src 0) cntTmp1 (c cntTmp1 + (r + 1)))
        sp.dst (c sp.dst + sp.mult * (r + 1)) := by
      have hc'_tmp : c' cntTmp1 = c cntTmp1 + 1 := by
        dsimp [c']; rw [Function.update_of_ne hdt.symm, Function.update_self]
      have hc'_dst : c' sp.dst = c sp.dst + sp.mult := by
        dsimp [c']; rw [Function.update_self]
      rw [hc'_tmp, hc'_dst]
      funext ci
      by_cases h1' : ci = sp.dst
      · subst h1'; simp [Nat.mul_add, Nat.add_assoc]; omega
      · by_cases h2' : ci = cntTmp1
        · subst h2'; simp [h1', Nat.add_assoc]; omega
        · by_cases h3' : ci = sp.src
          · subst h3'; simp [h1', h2']
          · simp [c', h1', h2', h3']
    rw [hceq] at hrest
    exact ⟨evals_mono (evals_trans (evals_step h1) hrest) (by omega)⟩

lemma evals_addOp (idx : Fin 10) (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (htmp : c cntTmp1 = 0) :
    let sp := addSpec idx
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.addOp idx 0)) t c)
      (some (mkCfg (some sp.next) t (Function.update c sp.dst (c sp.dst + sp.mult * c sp.src))))
      (2 * c sp.src + 2)) := by
  dsimp only
  have ⟨hnd, hst, hdt⟩ := addSpec_ne idx
  set sp := addSpec idx
  obtain ⟨h0⟩ := evals_addOp_stage0 idx t c
  let c1 := Function.update
    (Function.update (Function.update c sp.src 0) cntTmp1 (c cntTmp1 + c sp.src))
    sp.dst (c sp.dst + sp.mult * c sp.src)
  have hprog1 : tmProg (.addOp idx 1) =
      popCnt cntTmp1 (pushUnitN sp.src 1 (gotoStmt (.addOp idx 1))) (gotoStmt sp.next) := rfl
  obtain ⟨h1⟩ := evals_restore_tmp1 (.addOp idx 1) sp.src (gotoStmt sp.next) hst hprog1 t c1
  rw [stepAux_gotoStmt] at h1
  have hc1_tmp : c1 cntTmp1 = c sp.src := by
    dsimp [c1]; rw [Function.update_of_ne hdt.symm, Function.update_self, htmp, Nat.zero_add]
  have hc1_end : Function.update (Function.update c1 sp.src (c1 sp.src + c1 cntTmp1)) cntTmp1 0 =
      Function.update c sp.dst (c sp.dst + sp.mult * c sp.src) := by
    have hc1_src : c1 sp.src = 0 := by
      dsimp [c1]; rw [Function.update_of_ne hnd, Function.update_of_ne hst, Function.update_self]
    rw [hc1_src, hc1_tmp, Nat.zero_add]
    funext ci
    by_cases hci : ci = cntTmp1
    · subst hci; simp [hdt.symm, htmp]
    · by_cases hci2 : ci = sp.src
      · subst hci2; simp [hci, hnd]
      · by_cases hci3 : ci = sp.dst
        · subst hci3; simp [c1, hci, hci2]
        · simp [c1, hci, hci2, hci3]
  rw [hc1_end, hc1_tmp] at h1
  exact ⟨evals_mono (evals_trans h0 h1) (by dsimp only [sp]; omega)⟩

lemma evals_addOp_eq (idx : Fin 10) (sp : AddSpec) (hsp : addSpec idx = sp)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) (htmp : c cntTmp1 = 0) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.addOp idx 0)) t c)
      (some (mkCfg (some sp.next) t (Function.update c sp.dst (c sp.dst + sp.mult * c sp.src))))
      (2 * c sp.src + 2)) := by
  subst hsp; exact evals_addOp idx t c htmp

lemma evals_emit_to_tok_loop (l lNext : Label) (ti : TokId) (ci : CntId) (hne : ci ≠ cntTmp1)
    (hprog : tmProg l = popCnt ci
      (pushUnitN cntTmp1 1 (pushTokList ti [Computability.Γ'.bit true] (gotoStmt l)))
      (gotoStmt lNext))
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some l) t c)
      (some (mkCfg (some lNext)
        (Function.update t ti (encUnary (c ci) ++ t ti))
        (Function.update (Function.update c ci 0) cntTmp1 (c cntTmp1 + c ci))))
      (c ci + 1)) := by
  generalize hval : c ci = k
  induction k generalizing t c with
  | zero =>
    refine ⟨evals_step ?_⟩
    rw [tmStep_mkCfg, hprog, stepAux_popCnt_zero _ _ _ _ _ _ hval, stepAux_gotoStmt]
    have ht : Function.update t ti (encUnary 0 ++ t ti) = t := by
      simp [encUnary, Function.update_eq_self]
    have hc : Function.update (Function.update c ci 0) cntTmp1 (c cntTmp1 + 0) = c := by
      rw [Nat.add_zero, ← hval, Function.update_eq_self, Function.update_eq_self]
    rw [ht, hc]
  | succ r ih =>
    let t' := Function.update t ti (Computability.Γ'.bit true :: t ti)
    let c' := Function.update (Function.update c ci r) cntTmp1 (c cntTmp1 + 1)
    have h1 : tmStep (mkCfg (some l) t c) = some (mkCfg (some l) t' c') := by
      rw [tmStep_mkCfg, hprog, stepAux_popCnt_succ _ _ _ _ _ _ hval, stepAux_pushUnitN,
        stepAux_pushTokList, stepAux_gotoStmt, Function.update_of_ne hne.symm]
      rfl
    have hc'_ci : c' ci = r := by
      dsimp [c']; rw [Function.update_of_ne hne, Function.update_self]
    obtain ⟨hrest⟩ := ih t' c' hc'_ci
    have hteq : Function.update t' ti (encUnary r ++ t' ti) =
        Function.update t ti (encUnary (r + 1) ++ t ti) := by
      dsimp [t']
      rw [Function.update_self, Function.update_idem]
      have hrep : encUnary r ++ Computability.Γ'.bit true :: t ti = encUnary (r + 1) ++ t ti := by
        simp [encUnary, List.replicate_succ']
      rw [hrep]
    have hceq : Function.update (Function.update c' ci 0) cntTmp1 (c' cntTmp1 + r) =
        Function.update (Function.update c ci 0) cntTmp1 (c cntTmp1 + (r + 1)) := by
      have hc'_tmp : c' cntTmp1 = c cntTmp1 + 1 := by dsimp [c']; rw [Function.update_self]
      rw [hc'_tmp]
      funext x
      by_cases hx : x = cntTmp1
      · subst hx; simp; omega
      · by_cases hx2 : x = ci
        · subst hx2; simp [hx]
        · simp [c', hx, hx2]
    rw [hteq, hceq] at hrest
    exact ⟨evals_mono (evals_trans (evals_step h1) hrest) (by omega)⟩

lemma evals_drain_to_tok_loop (l : Label) (ti : TokId) (ci : CntId) (qDone : TMStmt)
    (hprog : tmProg l = popCnt ci
      (pushTokList ti [Computability.Γ'.bit true] (gotoStmt l)) qDone)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some l) t c)
      (some (Turing.TM2.stepAux qDone none
        (mkStk (Function.update t ti (encUnary (c ci) ++ t ti)) (Function.update c ci 0))))
      (c ci + 1)) := by
  generalize hval : c ci = k
  induction k generalizing t c with
  | zero =>
    refine ⟨evals_step ?_⟩
    rw [tmStep_mkCfg, hprog, stepAux_popCnt_zero _ _ _ _ _ _ hval]
    have ht : Function.update t ti (encUnary 0 ++ t ti) = t := by
      simp [encUnary, Function.update_eq_self]
    have hc : Function.update c ci 0 = c := by rw [← hval, Function.update_eq_self]
    rw [ht, hc]
  | succ r ih =>
    let t' := Function.update t ti (Computability.Γ'.bit true :: t ti)
    let c' := Function.update c ci r
    have h1 : tmStep (mkCfg (some l) t c) = some (mkCfg (some l) t' c') := by
      rw [tmStep_mkCfg, hprog, stepAux_popCnt_succ _ _ _ _ _ _ hval, stepAux_pushTokList,
        stepAux_gotoStmt]
      rfl
    obtain ⟨hrest⟩ := ih t' c' (Function.update_self ci r c)
    have hteq : Function.update t' ti (encUnary r ++ t' ti) =
        Function.update t ti (encUnary (r + 1) ++ t ti) := by
      dsimp [t']
      rw [Function.update_self, Function.update_idem]
      have hrep : encUnary r ++ Computability.Γ'.bit true :: t ti = encUnary (r + 1) ++ t ti := by
        simp [encUnary, List.replicate_succ']
      rw [hrep]
    have hceq : Function.update c' ci 0 = Function.update c ci 0 := by
      dsimp [c']; rw [Function.update_idem]
    rw [hteq, hceq] at hrest
    exact ⟨evals_mono (evals_trans (evals_step h1) hrest) (by omega)⟩

lemma encUnary_reverse (k : ℕ) : (encUnary k).reverse = encUnary k := by
  simp [encUnary]

lemma encUnary_add (a b : ℕ) : encUnary a ++ encUnary b = encUnary (a + b) :=
  (List.replicate_add ..).symm

lemma prepSpec_ne (idx : Fin 10) :
    (prepSpec idx).uSrc ≠ cntTmp1 ∧ (prepSpec idx).vSrc ≠ cntTmp1 := by
  fin_cases idx <;> decide

lemma evals_prepEdge (idx : Fin 10) (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (htmp : c cntTmp1 = 0) :
    let sp := prepSpec idx
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.prepEdge idx 0)) t c)
      (some (mkCfg (some sp.next)
        (Function.update t tokEdges
          (encodeCliqueEdge (c sp.uSrc + sp.uOff, c sp.vSrc + sp.vOff) ++ t tokEdges))
        c))
      (2 * c sp.vSrc + 2 * c sp.uSrc + 5)) := by
  dsimp only
  have ⟨hun, hvn⟩ := prepSpec_ne idx
  set sp := prepSpec idx
  let t0 := Function.update t tokEdges (encUnary sp.vOff ++ [Computability.Γ'.ket] ++ t tokEdges)
  have hs0 : tmStep (mkCfg (some (.prepEdge idx 0)) t c) =
      some (mkCfg (some (.prepEdge idx 1)) t0 c) := by
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux
      (pushTokList tokEdges ([Computability.Γ'.ket] ++ encUnary sp.vOff)
        (gotoStmt (.prepEdge idx 1))) none (mkStk t c)) = _
    rw [stepAux_pushTokList, stepAux_gotoStmt]
    simp [t0, encUnary_reverse, List.append_assoc]
  have hp1 : tmProg (.prepEdge idx 1) = popCnt sp.vSrc
      (pushUnitN cntTmp1 1 (pushTokList tokEdges [Computability.Γ'.bit true]
        (gotoStmt (.prepEdge idx 1))))
      (gotoStmt (.prepEdge idx 2)) := rfl
  obtain ⟨hs1⟩ := evals_emit_to_tok_loop (.prepEdge idx 1) (.prepEdge idx 2)
    tokEdges sp.vSrc hvn hp1 t0 c
  let t1 := Function.update t tokEdges
    (encUnary (c sp.vSrc + sp.vOff) ++ [Computability.Γ'.ket] ++ t tokEdges)
  let c1 := Function.update (Function.update c sp.vSrc 0) cntTmp1 (c sp.vSrc)
  have ht1 : Function.update t0 tokEdges (encUnary (c sp.vSrc) ++ t0 tokEdges) = t1 := by
    dsimp [t0, t1]; rw [Function.update_self, Function.update_idem]
    simp [← List.append_assoc, encUnary_add]
  have hc1 : Function.update (Function.update c sp.vSrc 0) cntTmp1 (c cntTmp1 + c sp.vSrc) = c1 := by
    rw [htmp, Nat.zero_add]
  rw [ht1, hc1] at hs1
  have hp2 : tmProg (.prepEdge idx 2) = popCnt cntTmp1
      (pushUnitN sp.vSrc 1 (gotoStmt (.prepEdge idx 2)))
      (pushTokList tokEdges ([Computability.Γ'.comma] ++ encUnary sp.uOff)
        (gotoStmt (.prepEdge idx 3))) := rfl
  obtain ⟨hs2⟩ := evals_restore_tmp1 (.prepEdge idx 2) sp.vSrc _ hvn hp2 t1 c1
  rw [stepAux_pushTokList, stepAux_gotoStmt] at hs2
  let t2 := Function.update t tokEdges
    (encUnary sp.uOff ++ [Computability.Γ'.comma] ++
      encUnary (c sp.vSrc + sp.vOff) ++ [Computability.Γ'.ket] ++ t tokEdges)
  have hc1_tmp : c1 cntTmp1 = c sp.vSrc := by dsimp [c1]; rw [Function.update_self]
  have hc2 : Function.update (Function.update c1 sp.vSrc (c1 sp.vSrc + c1 cntTmp1)) cntTmp1 0 = c := by
    have hv0 : c1 sp.vSrc = 0 := by dsimp [c1]; rw [Function.update_of_ne hvn, Function.update_self]
    rw [hv0, hc1_tmp, Nat.zero_add]
    funext x
    by_cases hx : x = cntTmp1
    · subst hx; simp [htmp]
    · by_cases hx2 : x = sp.vSrc
      · subst hx2; simp [hx]
      · simp [c1, hx, hx2]
  have ht2 : Function.update t1 tokEdges
      (([Computability.Γ'.comma] ++ encUnary sp.uOff).reverse ++ t1 tokEdges) = t2 := by
    dsimp [t1, t2]; rw [Function.update_self, Function.update_idem]
    simp [encUnary_reverse, List.append_assoc]
  rw [hc2, hc1_tmp, ht2] at hs2
  have hp3 : tmProg (.prepEdge idx 3) = popCnt sp.uSrc
      (pushUnitN cntTmp1 1 (pushTokList tokEdges [Computability.Γ'.bit true]
        (gotoStmt (.prepEdge idx 3))))
      (gotoStmt (.prepEdge idx 4)) := rfl
  obtain ⟨hs3⟩ := evals_emit_to_tok_loop (.prepEdge idx 3) (.prepEdge idx 4)
    tokEdges sp.uSrc hun hp3 t2 c
  let t3 := Function.update t tokEdges
    (encUnary (c sp.uSrc + sp.uOff) ++ [Computability.Γ'.comma] ++
      encUnary (c sp.vSrc + sp.vOff) ++ [Computability.Γ'.ket] ++ t tokEdges)
  let c3 := Function.update (Function.update c sp.uSrc 0) cntTmp1 (c sp.uSrc)
  have ht3 : Function.update t2 tokEdges (encUnary (c sp.uSrc) ++ t2 tokEdges) = t3 := by
    dsimp [t2, t3]; rw [Function.update_self, Function.update_idem]
    simp only [← List.append_assoc, encUnary_add]
  have hc3 : Function.update (Function.update c sp.uSrc 0) cntTmp1 (c cntTmp1 + c sp.uSrc) = c3 := by
    rw [htmp, Nat.zero_add]
  rw [ht3, hc3] at hs3
  have hp4 : tmProg (.prepEdge idx 4) = popCnt cntTmp1
      (pushUnitN sp.uSrc 1 (gotoStmt (.prepEdge idx 4)))
      (pushTokList tokEdges [Computability.Γ'.bra] (gotoStmt sp.next)) := rfl
  obtain ⟨hs4⟩ := evals_restore_tmp1 (.prepEdge idx 4) sp.uSrc _ hun hp4 t3 c3
  rw [stepAux_pushTokList, stepAux_gotoStmt] at hs4
  have hc3_tmp : c3 cntTmp1 = c sp.uSrc := by dsimp [c3]; rw [Function.update_self]
  have hc4 : Function.update (Function.update c3 sp.uSrc (c3 sp.uSrc + c3 cntTmp1)) cntTmp1 0 = c := by
    have hu0 : c3 sp.uSrc = 0 := by dsimp [c3]; rw [Function.update_of_ne hun, Function.update_self]
    rw [hu0, hc3_tmp, Nat.zero_add]
    funext x
    by_cases hx : x = cntTmp1
    · subst hx; simp [htmp]
    · by_cases hx2 : x = sp.uSrc
      · subst hx2; simp [hx]
      · simp [c3, hx, hx2]
  have ht4 : Function.update t3 tokEdges ([Computability.Γ'.bra].reverse ++ t3 tokEdges) =
      Function.update t tokEdges
        (encodeCliqueEdge (c sp.uSrc + sp.uOff, c sp.vSrc + sp.vOff) ++ t tokEdges) := by
    dsimp [t3]; rw [Function.update_self, Function.update_idem]
    simp [encodeCliqueEdge, List.append_assoc]
  rw [hc4, hc3_tmp, ht4] at hs4
  exact ⟨evals_mono
    (evals_trans (evals_step hs0) (evals_trans hs1 (evals_trans hs2 (evals_trans hs3 hs4))))
    (by omega)⟩

lemma evals_prepEdge_eq (idx : Fin 10) (sp : PrepSpec) (hsp : prepSpec idx = sp)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) (htmp : c cntTmp1 = 0) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.prepEdge idx 0)) t c)
      (some (mkCfg (some sp.next)
        (Function.update t tokEdges
          (encodeCliqueEdge (c sp.uSrc + sp.uOff, c sp.vSrc + sp.vOff) ++ t tokEdges))
        c))
      (2 * c sp.vSrc + 2 * c sp.uSrc + 5)) := by
  subst hsp; exact evals_prepEdge idx t c htmp

lemma edgeSpec_ne (idx : Fin 18) :
    (edgeSpec idx).xSrc ≠ some cntTmp1 ∧ (edgeSpec idx).ySrc ≠ some cntTmp1 := by
  fin_cases idx <;> decide

lemma evals_emitEdge (idx : Fin 18) (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (htmp : c cntTmp1 = 0) (pref : List Computability.Γ') (hrev : t tokOutRev = pref.reverse) :
    let sp := edgeSpec idx
    let xv := optCntVal c sp.xSrc + sp.xOff
    let yv := optCntVal c sp.ySrc + sp.yOff
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.emitEdge idx 0)) t c)
      (some (mkCfg (some sp.next)
        (Function.update t tokOutRev (pref ++ encodeCutEdge ((xv, yv), sp.cost)).reverse)
        c))
      (2 * optCntVal c sp.xSrc + 2 * optCntVal c sp.ySrc + 5)) := by
  dsimp only
  have ⟨hxn, hyn⟩ := edgeSpec_ne idx
  set sp := edgeSpec idx
  let p0 := pref ++ [Computability.Γ'.bra] ++ encUnary sp.xOff
  let t0 := Function.update t tokOutRev p0.reverse
  have hs0 : tmStep (mkCfg (some (.emitEdge idx 0)) t c) =
      some (mkCfg (some (.emitEdge idx 1)) t0 c) := by
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux
      (pushTokList tokOutRev ([Computability.Γ'.bra] ++ encUnary sp.xOff)
        (gotoStmt (.emitEdge idx 1))) none (mkStk t c)) = _
    rw [stepAux_pushTokList, stepAux_gotoStmt]
    simp [t0, p0, hrev, List.append_assoc]
  let p2 := pref ++ [Computability.Γ'.bra] ++ encUnary (optCntVal c sp.xSrc + sp.xOff) ++
    [Computability.Γ'.comma] ++ encUnary sp.yOff
  let t2 := Function.update t tokOutRev p2.reverse
  have h12 : Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.emitEdge idx 1)) t0 c)
      (some (mkCfg (some (.emitEdge idx 3)) t2 c))
      (2 * optCntVal c sp.xSrc + 2)) := by
    cases hx : sp.xSrc with
    | none =>
      have hs1 : tmStep (mkCfg (some (.emitEdge idx 1)) t0 c) =
          some (mkCfg (some (.emitEdge idx 2)) t0 c) := by
        rw [tmStep_mkCfg]
        change some (Turing.TM2.stepAux (match sp.xSrc with
          | some cx => popCnt cx (pushUnitN cntTmp1 1 (pushTokList tokOutRev [Computability.Γ'.bit true]
              (gotoStmt (.emitEdge idx 1)))) (gotoStmt (.emitEdge idx 2))
          | none => gotoStmt (.emitEdge idx 2)) none (mkStk t0 c)) = _
        rw [hx]; rfl
      have hs2 : tmStep (mkCfg (some (.emitEdge idx 2)) t0 c) =
          some (mkCfg (some (.emitEdge idx 3)) t2 c) := by
        rw [tmStep_mkCfg]
        change some (Turing.TM2.stepAux (match sp.xSrc with
          | some cx => popCnt cntTmp1 (pushUnitN cx 1 (gotoStmt (.emitEdge idx 2)))
              (pushTokList tokOutRev ([Computability.Γ'.comma] ++ encUnary sp.yOff)
                (gotoStmt (.emitEdge idx 3)))
          | none => pushTokList tokOutRev ([Computability.Γ'.comma] ++ encUnary sp.yOff)
              (gotoStmt (.emitEdge idx 3))) none (mkStk t0 c)) = _
        rw [hx, stepAux_pushTokList, stepAux_gotoStmt]
        congr 1; congr 1
        dsimp [t0, t2, p0, p2, optCntVal]
        rw [Function.update_self, Function.update_idem]
        simp [hx, List.append_assoc]
      exact ⟨evals_mono (evals_trans (evals_step hs1) (evals_step hs2)) (by simp [optCntVal])⟩
    | some cx =>
      have hcx : cx ≠ cntTmp1 := fun h => hxn (by rw [hx, h])
      have hp1 : tmProg (.emitEdge idx 1) = popCnt cx
          (pushUnitN cntTmp1 1 (pushTokList tokOutRev [Computability.Γ'.bit true]
            (gotoStmt (.emitEdge idx 1))))
          (gotoStmt (.emitEdge idx 2)) := by
        change (match sp.xSrc with
          | some cx => popCnt cx (pushUnitN cntTmp1 1 (pushTokList tokOutRev [Computability.Γ'.bit true]
              (gotoStmt (.emitEdge idx 1)))) (gotoStmt (.emitEdge idx 2))
          | none => gotoStmt (.emitEdge idx 2)) = _
        rw [hx]
      obtain ⟨hs1⟩ := evals_emit_to_tok_loop (.emitEdge idx 1) (.emitEdge idx 2)
        tokOutRev cx hcx hp1 t0 c
      let p1 := pref ++ [Computability.Γ'.bra] ++ encUnary (c cx + sp.xOff)
      let t1 := Function.update t tokOutRev p1.reverse
      let c1 := Function.update (Function.update c cx 0) cntTmp1 (c cx)
      have ht1 : Function.update t0 tokOutRev (encUnary (c cx) ++ t0 tokOutRev) = t1 := by
        dsimp [t0, t1, p0, p1]; rw [Function.update_self, Function.update_idem]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, encUnary_reverse]
        rw [← List.append_assoc, encUnary_add, Nat.add_comm]
      have hc1 : Function.update (Function.update c cx 0) cntTmp1 (c cntTmp1 + c cx) = c1 := by
        rw [htmp, Nat.zero_add]
      rw [ht1, hc1] at hs1
      have hp2 : tmProg (.emitEdge idx 2) = popCnt cntTmp1
          (pushUnitN cx 1 (gotoStmt (.emitEdge idx 2)))
          (pushTokList tokOutRev ([Computability.Γ'.comma] ++ encUnary sp.yOff)
            (gotoStmt (.emitEdge idx 3))) := by
        change (match sp.xSrc with
          | some cx => popCnt cntTmp1 (pushUnitN cx 1 (gotoStmt (.emitEdge idx 2)))
              (pushTokList tokOutRev ([Computability.Γ'.comma] ++ encUnary sp.yOff)
                (gotoStmt (.emitEdge idx 3)))
          | none => pushTokList tokOutRev ([Computability.Γ'.comma] ++ encUnary sp.yOff)
              (gotoStmt (.emitEdge idx 3))) = _
        rw [hx]
      obtain ⟨hs2⟩ := evals_restore_tmp1 (.emitEdge idx 2) cx _ hcx hp2 t1 c1
      rw [stepAux_pushTokList, stepAux_gotoStmt] at hs2
      have hc1_tmp : c1 cntTmp1 = c cx := by dsimp [c1]; rw [Function.update_self]
      have hc2 : Function.update (Function.update c1 cx (c1 cx + c1 cntTmp1)) cntTmp1 0 = c := by
        have hcx0 : c1 cx = 0 := by dsimp [c1]; rw [Function.update_of_ne hcx, Function.update_self]
        rw [hcx0, hc1_tmp, Nat.zero_add]
        funext x
        by_cases h1' : x = cntTmp1
        · subst h1'; simp [htmp]
        · by_cases h2' : x = cx
          · subst h2'; simp [h1']
          · simp [c1, h1', h2']
      have ht2 : Function.update t1 tokOutRev
          (([Computability.Γ'.comma] ++ encUnary sp.yOff).reverse ++ t1 tokOutRev) = t2 := by
        dsimp [t1, t2, p1, p2]; rw [Function.update_self, Function.update_idem]
        simp [optCntVal, hx, List.append_assoc]
      rw [hc2, hc1_tmp, ht2] at hs2
      exact ⟨evals_mono (evals_trans hs1 hs2) (by simp [optCntVal]; omega)⟩
  let p4 := pref ++ encodeCutEdge ((optCntVal c sp.xSrc + sp.xOff,
    optCntVal c sp.ySrc + sp.yOff), sp.cost)
  let t4 := Function.update t tokOutRev p4.reverse
  have h34 : Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.emitEdge idx 3)) t2 c)
      (some (mkCfg (some sp.next) t4 c))
      (2 * optCntVal c sp.ySrc + 2)) := by
    cases hy : sp.ySrc with
    | none =>
      have hs3 : tmStep (mkCfg (some (.emitEdge idx 3)) t2 c) =
          some (mkCfg (some (.emitEdge idx 4)) t2 c) := by
        rw [tmStep_mkCfg]
        change some (Turing.TM2.stepAux (match sp.ySrc with
          | some cy => popCnt cy (pushUnitN cntTmp1 1 (pushTokList tokOutRev [Computability.Γ'.bit true]
              (gotoStmt (.emitEdge idx 3)))) (gotoStmt (.emitEdge idx 4))
          | none => gotoStmt (.emitEdge idx 4)) none (mkStk t2 c)) = _
        rw [hy]; rfl
      have hs4 : tmStep (mkCfg (some (.emitEdge idx 4)) t2 c) =
          some (mkCfg (some sp.next) t4 c) := by
        rw [tmStep_mkCfg]
        change some (Turing.TM2.stepAux (match sp.ySrc with
          | some cy => popCnt cntTmp1 (pushUnitN cy 1 (gotoStmt (.emitEdge idx 4)))
              (pushTokList tokOutRev
                ([Computability.Γ'.comma] ++ encUnary sp.cost ++ [Computability.Γ'.ket])
                (gotoStmt sp.next))
          | none => pushTokList tokOutRev
              ([Computability.Γ'.comma] ++ encUnary sp.cost ++ [Computability.Γ'.ket])
              (gotoStmt sp.next)) none (mkStk t2 c)) = _
        rw [hy, stepAux_pushTokList, stepAux_gotoStmt]
        congr 1; congr 1
        dsimp [t2, t4, p2, p4, encodeCutEdge, optCntVal]
        rw [Function.update_self, Function.update_idem]
        simp [hy, List.append_assoc]
      exact ⟨evals_mono (evals_trans (evals_step hs3) (evals_step hs4)) (by simp [optCntVal])⟩
    | some cy =>
      have hcy : cy ≠ cntTmp1 := fun h => hyn (by rw [hy, h])
      have hp3 : tmProg (.emitEdge idx 3) = popCnt cy
          (pushUnitN cntTmp1 1 (pushTokList tokOutRev [Computability.Γ'.bit true]
            (gotoStmt (.emitEdge idx 3))))
          (gotoStmt (.emitEdge idx 4)) := by
        change (match sp.ySrc with
          | some cy => popCnt cy (pushUnitN cntTmp1 1 (pushTokList tokOutRev [Computability.Γ'.bit true]
              (gotoStmt (.emitEdge idx 3)))) (gotoStmt (.emitEdge idx 4))
          | none => gotoStmt (.emitEdge idx 4)) = _
        rw [hy]
      obtain ⟨hs3⟩ := evals_emit_to_tok_loop (.emitEdge idx 3) (.emitEdge idx 4)
        tokOutRev cy hcy hp3 t2 c
      let p3 := pref ++ [Computability.Γ'.bra] ++ encUnary (optCntVal c sp.xSrc + sp.xOff) ++
        [Computability.Γ'.comma] ++ encUnary (c cy + sp.yOff)
      let t3 := Function.update t tokOutRev p3.reverse
      let c3 := Function.update (Function.update c cy 0) cntTmp1 (c cy)
      have ht3 : Function.update t2 tokOutRev (encUnary (c cy) ++ t2 tokOutRev) = t3 := by
        dsimp [t2, t3, p2, p3]; rw [Function.update_self, Function.update_idem]
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, encUnary_reverse]
        rw [← List.append_assoc, encUnary_add, Nat.add_comm]
      have hc3 : Function.update (Function.update c cy 0) cntTmp1 (c cntTmp1 + c cy) = c3 := by
        rw [htmp, Nat.zero_add]
      rw [ht3, hc3] at hs3
      have hp4 : tmProg (.emitEdge idx 4) = popCnt cntTmp1
          (pushUnitN cy 1 (gotoStmt (.emitEdge idx 4)))
          (pushTokList tokOutRev
            ([Computability.Γ'.comma] ++ encUnary sp.cost ++ [Computability.Γ'.ket])
            (gotoStmt sp.next)) := by
        change (match sp.ySrc with
          | some cy => popCnt cntTmp1 (pushUnitN cy 1 (gotoStmt (.emitEdge idx 4)))
              (pushTokList tokOutRev
                ([Computability.Γ'.comma] ++ encUnary sp.cost ++ [Computability.Γ'.ket])
                (gotoStmt sp.next))
          | none => pushTokList tokOutRev
              ([Computability.Γ'.comma] ++ encUnary sp.cost ++ [Computability.Γ'.ket])
              (gotoStmt sp.next)) = _
        rw [hy]
      obtain ⟨hs4⟩ := evals_restore_tmp1 (.emitEdge idx 4) cy _ hcy hp4 t3 c3
      rw [stepAux_pushTokList, stepAux_gotoStmt] at hs4
      have hc3_tmp : c3 cntTmp1 = c cy := by dsimp [c3]; rw [Function.update_self]
      have hc4 : Function.update (Function.update c3 cy (c3 cy + c3 cntTmp1)) cntTmp1 0 = c := by
        have hcy0 : c3 cy = 0 := by dsimp [c3]; rw [Function.update_of_ne hcy, Function.update_self]
        rw [hcy0, hc3_tmp, Nat.zero_add]
        funext x
        by_cases h1' : x = cntTmp1
        · subst h1'; simp [htmp]
        · by_cases h2' : x = cy
          · subst h2'; simp [h1']
          · simp [c3, h1', h2']
      have ht4 : Function.update t3 tokOutRev
          (([Computability.Γ'.comma] ++ encUnary sp.cost ++ [Computability.Γ'.ket]).reverse ++
            t3 tokOutRev) = t4 := by
        dsimp [t3, t4, p3, p4, encodeCutEdge]; rw [Function.update_self, Function.update_idem]
        simp [optCntVal, hy, List.append_assoc]
      rw [hc4, hc3_tmp, ht4] at hs4
      exact ⟨evals_mono (evals_trans hs3 hs4) (by simp [optCntVal]; omega)⟩
  obtain ⟨h12'⟩ := h12
  obtain ⟨h34'⟩ := h34
  exact ⟨evals_mono (evals_trans (evals_step hs0) (evals_trans h12' h34')) (by omega)⟩

lemma evals_emitEdge_eq (idx : Fin 18) (sp : EdgeSpec) (hsp : edgeSpec idx = sp)
    (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (htmp : c cntTmp1 = 0) (pref : List Computability.Γ') (hrev : t tokOutRev = pref.reverse) :
    let xv := optCntVal c sp.xSrc + sp.xOff
    let yv := optCntVal c sp.ySrc + sp.yOff
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.emitEdge idx 0)) t c)
      (some (mkCfg (some sp.next)
        (Function.update t tokOutRev (pref ++ encodeCutEdge ((xv, yv), sp.cost)).reverse)
        c))
      (2 * optCntVal c sp.xSrc + 2 * optCntVal c sp.ySrc + 5)) := by
  subst hsp; exact evals_emitEdge idx t c htmp pref hrev

lemma evals_clearOp_eq (idx : Fin 7) (ci : CntId) (nxt : Label) (hsp : clearSpec idx = (ci, nxt))
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.clearOp idx)) t c)
      (some (mkCfg (some nxt) t (Function.update c ci 0)))
      (c ci + 1)) := by
  have h := evals_clearOp idx t c
  rw [hsp] at h
  exact h

/-! ### Phase A: Parsing `encodeClique I` -/

lemma evals_read_unary (l lNext : Label) (ti : TokId) (ci : CntId)
    (sep : Computability.Γ') (hsep : sep ≠ Computability.Γ'.bit true)
    (hprog : tmProg l = Turing.TM2.Stmt.pop (Sum.inl ti) (fun _ o => o)
      (Turing.TM2.Stmt.branch (fun v => v == some (Computability.Γ'.bit true))
        (pushUnitN ci 1 (gotoStmt l)) (gotoStmt lNext)))
    (a : ℕ) (rest : List Computability.Γ')
    (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (htin : t ti = encUnary a ++ [sep] ++ rest) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some l) t c)
      (some (mkCfg (some lNext) (Function.update t ti rest)
        (Function.update c ci (c ci + a))))
      (a + 1)) := by
  induction a generalizing t c with
  | zero =>
    refine ⟨evals_step ?_⟩
    rw [tmStep_mkCfg, hprog]
    change some (Turing.TM2.stepAux _ (t ti).head?
      (Function.update (mkStk t c) (Sum.inl ti) (t ti).tail)) = _
    rw [htin]
    have hneq : (some sep == some (Computability.Γ'.bit true)) = false := by
      simp [hsep]
    simp only [encUnary, List.replicate_zero, List.nil_append, List.cons_append,
      List.head?_cons, List.tail_cons, mkStk_update_tok]
    change some (cond (some sep == some (Computability.Γ'.bit true)) _ _) = _
    rw [hneq]
    simp [stepAux_gotoStmt, Function.update_eq_self]
  | succ k ih =>
    let t' := Function.update t ti (encUnary k ++ [sep] ++ rest)
    let c' := Function.update c ci (c ci + 1)
    have h1 : tmStep (mkCfg (some l) t c) = some (mkCfg (some l) t' c') := by
      rw [tmStep_mkCfg, hprog]
      change some (Turing.TM2.stepAux _ (t ti).head?
        (Function.update (mkStk t c) (Sum.inl ti) (t ti).tail)) = _
      rw [htin]
      simp only [encUnary, List.replicate_succ, List.cons_append, List.head?_cons, List.tail_cons,
        mkStk_update_tok]
      change some (cond true (Turing.TM2.stepAux (pushUnitN ci 1 (gotoStmt l)) _ _) _) = _
      rw [cond_true, stepAux_pushUnitN, stepAux_gotoStmt]
      rfl
    obtain ⟨hrest⟩ := ih t' c' (Function.update_self _ _ _)
    have hteq : Function.update t' ti rest = Function.update t ti rest := by
      dsimp [t']; rw [Function.update_idem]
    have hceq : Function.update c' ci (c' ci + k) = Function.update c ci (c ci + (k + 1)) := by
      dsimp [c']; rw [Function.update_self, Function.update_idem]
      have ha : c ci + 1 + k = c ci + (k + 1) := by omega
      rw [ha]
    rw [hteq, hceq] at hrest
    exact ⟨evals_mono (evals_trans (evals_step h1) hrest) (by omega)⟩

lemma evals_parseEdges (xs : List Computability.Γ')
    (t : TokId → List Computability.Γ') (c : CntId → ℕ) (htin : t tokIn = xs) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some .parseEdges) t c)
      (some (mkCfg (some .revEdges)
        (Function.update (Function.update t tokIn []) tokEdgesTmp (xs.reverse ++ t tokEdgesTmp))
        (Function.update c cntM (c cntM + xs.countP (· == Computability.Γ'.bra)))))
      (xs.length + 1)) := by
  induction xs generalizing t c with
  | nil =>
    refine ⟨evals_step ?_⟩
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux _ (t tokIn).head?
      (Function.update (mkStk t c) (Sum.inl tokIn) (t tokIn).tail)) = _
    rw [htin]
    simp only [List.head?_nil, List.tail_nil, mkStk_update_tok]
    change some (Turing.TM2.stepAux (gotoStmt .revEdges) none _) = _
    rw [stepAux_gotoStmt]
    have ht1 : Function.update t tokIn [] = t := by rw [← htin, Function.update_eq_self]
    have ht2 : Function.update t tokEdgesTmp ([].reverse ++ t tokEdgesTmp) = t := by
      simp [Function.update_eq_self]
    rw [ht1, ht2, List.countP_nil, Nat.add_zero, Function.update_eq_self]
  | cons g gs ih =>
    let t' := Function.update (Function.update t tokIn gs) tokEdgesTmp (g :: t tokEdgesTmp)
    let c' := Function.update c cntM (c cntM + if g == Computability.Γ'.bra then 1 else 0)
    have h1 : tmStep (mkCfg (some .parseEdges) t c) =
        some (mkCfg (some .parseEdges) t' c') := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux _ (t tokIn).head?
        (Function.update (mkStk t c) (Sum.inl tokIn) (t tokIn).tail)) = _
      rw [htin]
      simp only [List.head?_cons, List.tail_cons, mkStk_update_tok]
      have hne : tokEdgesTmp ≠ tokIn := by decide
      change some (Turing.TM2.stepAux
        (Turing.TM2.Stmt.branch (fun v => v == some Computability.Γ'.bra)
          (pushUnitN cntM 1 (gotoStmt .parseEdges)) (gotoStmt .parseEdges))
        (some g)
        (Function.update (mkStk (Function.update t tokIn gs) c) (Sum.inl tokEdgesTmp)
          (g :: Function.update t tokIn gs tokEdgesTmp))) = _
      rw [mkStk_update_tok, Function.update_of_ne hne]
      cases hg : (g == Computability.Γ'.bra) with
      | true =>
        have hbg : (some g == some Computability.Γ'.bra) = true := by simpa using hg
        change some (cond (some g == some Computability.Γ'.bra)
          (Turing.TM2.stepAux (pushUnitN cntM 1 (gotoStmt .parseEdges)) _ _) _) = _
        rw [hbg, cond_true, stepAux_pushUnitN, stepAux_gotoStmt]
        simp [t', c', hg]
      | false =>
        have hbg : (some g == some Computability.Γ'.bra) = false := by simpa using hg
        change some (cond (some g == some Computability.Γ'.bra) _
          (Turing.TM2.stepAux (gotoStmt .parseEdges) _ _)) = _
        rw [hbg, cond_false, stepAux_gotoStmt]
        simp [t', c', hg, Function.update_eq_self]
    have ht'_in : t' tokIn = gs := by
      dsimp [t']; rw [Function.update_of_ne (by decide), Function.update_self]
    obtain ⟨hrest⟩ := ih t' c' ht'_in
    have hteq : Function.update (Function.update t' tokIn []) tokEdgesTmp
          (gs.reverse ++ t' tokEdgesTmp) =
        Function.update (Function.update t tokIn []) tokEdgesTmp
          ((g :: gs).reverse ++ t tokEdgesTmp) := by
      have ht'_et : t' tokEdgesTmp = g :: t tokEdgesTmp := by dsimp [t']; rw [Function.update_self]
      rw [ht'_et]
      funext ti
      by_cases h1' : ti = tokEdgesTmp
      · subst h1'; simp [List.reverse_cons, List.append_assoc]
      · by_cases h2' : ti = tokIn
        · subst h2'; simp [h1']
        · simp [t', h1', h2']
    have hceq : Function.update c' cntM (c' cntM + gs.countP (· == Computability.Γ'.bra)) =
        Function.update c cntM (c cntM + (g :: gs).countP (· == Computability.Γ'.bra)) := by
      dsimp [c']; rw [Function.update_self, Function.update_idem, List.countP_cons]
      cases hg : (g == Computability.Γ'.bra)
      · simp
      · simp only [↓reduceIte]; congr 1; omega
    rw [hteq, hceq] at hrest
    exact ⟨evals_mono (evals_trans (evals_step h1) hrest) (by simp; omega)⟩

lemma evals_rev_tok (l : Label) (src dst : TokId) (hne : dst ≠ src) (qDone : TMStmt)
    (hprog : tmProg l = Turing.TM2.Stmt.pop (Sum.inl src) (fun _ o => o)
      (Turing.TM2.Stmt.branch (fun v => v.isSome)
        (Turing.TM2.Stmt.push (Sum.inl dst) (fun v => v.getD Computability.Γ'.blank) (gotoStmt l))
        qDone))
    (xs : List Computability.Γ') (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (hsrc : t src = xs) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some l) t c)
      (some (Turing.TM2.stepAux qDone none
        (mkStk (Function.update (Function.update t src []) dst (xs.reverse ++ t dst)) c)))
      (xs.length + 1)) := by
  induction xs generalizing t with
  | nil =>
    refine ⟨evals_step ?_⟩
    rw [tmStep_mkCfg, hprog]
    change some (Turing.TM2.stepAux _ (t src).head?
      (Function.update (mkStk t c) (Sum.inl src) (t src).tail)) = _
    rw [hsrc]
    simp only [List.head?_nil, List.tail_nil, mkStk_update_tok]
    have ht1 : Function.update t src [] = t := by rw [← hsrc, Function.update_eq_self]
    have ht2 : Function.update t dst ([].reverse ++ t dst) = t := by simp [Function.update_eq_self]
    change some (Turing.TM2.stepAux qDone none (mkStk (Function.update t src []) c)) = _
    rw [ht1, ht2]
  | cons g gs ih =>
    let t' := Function.update (Function.update t src gs) dst (g :: t dst)
    have h1 : tmStep (mkCfg (some l) t c) = some (mkCfg (some l) t' c) := by
      rw [tmStep_mkCfg, hprog]
      change some (Turing.TM2.stepAux _ (t src).head?
        (Function.update (mkStk t c) (Sum.inl src) (t src).tail)) = _
      rw [hsrc]
      simp only [List.head?_cons, List.tail_cons, mkStk_update_tok]
      change some (Turing.TM2.stepAux (gotoStmt l) (some g)
        (Function.update (mkStk (Function.update t src gs) c) (Sum.inl dst)
          (g :: Function.update t src gs dst))) = _
      rw [mkStk_update_tok, stepAux_gotoStmt, Function.update_of_ne hne]
    have ht'_src : t' src = gs := by
      dsimp [t']; rw [Function.update_of_ne hne.symm, Function.update_self]
    obtain ⟨hrest⟩ := ih t' ht'_src
    have hteq : Function.update (Function.update t' src []) dst (gs.reverse ++ t' dst) =
        Function.update (Function.update t src []) dst ((g :: gs).reverse ++ t dst) := by
      have ht'_dst : t' dst = g :: t dst := by dsimp [t']; rw [Function.update_self]
      rw [ht'_dst]
      funext ti
      by_cases h1' : ti = dst
      · subst h1'; simp [List.reverse_cons, List.append_assoc]
      · by_cases h2' : ti = src
        · subst h2'; simp [h1']
        · simp [t', h1', h2']
    rw [hteq] at hrest
    exact ⟨evals_mono (evals_trans (evals_step h1) hrest) (by simp; omega)⟩

lemma countP_bra_encUnary (k : ℕ) : (encUnary k).countP (· == Computability.Γ'.bra) = 0 := by
  induction k with
  | zero => rfl
  | succ k _ => simp [encUnary]

lemma countP_bra_encodeCliqueEdges (es : List (ℕ × ℕ)) :
    (es.flatMap encodeCliqueEdge).countP (· == Computability.Γ'.bra) = es.length := by
  induction es with
  | nil => rfl
  | cons uv rest ih =>
    simp [encodeCliqueEdge, List.countP_append, countP_bra_encUnary, ih]

/-! ### Phase B, C, D, E, F Loops -/

lemma evals_crossLoop (n : ℕ) :
    ∀ (rem : ℕ), rem ≤ n → ∀ (acc : List (ℕ × ℕ))
      (t : TokId → List Computability.Γ') (c : CntId → ℕ),
      t tokEdges = acc.flatMap encodeCliqueEdge →
      c cntN = n → c cntCnt = rem → c cntTmp1 = 0 →
      Nonempty (StateTransition.EvalsToInTime tmStep
        (mkCfg (some .crossLoop) t c)
        (some (mkCfg (some .padFinish)
          (Function.update t tokEdges ((pushCrossLoop n rem acc).flatMap encodeCliqueEdge))
          (Function.update (Function.update c cntCnt 0) cntM (c cntM + 4 * rem))))
        (rem * (16 * n + 26) + 1)) := by
  intro rem
  induction rem with
  | zero =>
    intro _ acc t c hte hcn hcc htmp
    refine ⟨evals_mono (evals_step ?_) (by omega)⟩
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux
      (popCnt cntCnt (gotoStmt (.prepEdge 6 0)) (gotoStmt .padFinish)) none (mkStk t c)) = _
    rw [stepAux_popCnt_zero _ _ _ _ _ _ hcc, stepAux_gotoStmt]
    have ht : Function.update t tokEdges ((pushCrossLoop n 0 acc).flatMap encodeCliqueEdge) = t := by
      simp [pushCrossLoop, ← hte, Function.update_eq_self]
    have hc : Function.update (Function.update c cntCnt 0) cntM (c cntM + 4 * 0) = c := by
      rw [Nat.mul_zero, Nat.add_zero, ← hcc, Function.update_eq_self, Function.update_eq_self]
    rw [ht, hc]
  | succ r ih =>
    intro hrem acc t c hte hcn hcc htmp
    let c1 := Function.update c cntCnt r
    have hs_pop : tmStep (mkCfg (some .crossLoop) t c) =
        some (mkCfg (some (.prepEdge 6 0)) t c1) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux
        (popCnt cntCnt (gotoStmt (.prepEdge 6 0)) (gotoStmt .padFinish)) none (mkStk t c)) = _
      rw [stepAux_popCnt_succ _ _ _ _ _ _ hcc, stepAux_gotoStmt]
    have hc1_tmp : c1 cntTmp1 = 0 := by dsimp [c1]; rw [Function.update_of_ne (by decide), htmp]
    have hc1_n : c1 cntN = n := by dsimp [c1]; rw [Function.update_of_ne (by decide), hcn]
    have hc1_cnt : c1 cntCnt = r := by dsimp [c1]; rw [Function.update_self]
    obtain ⟨hp6⟩ := evals_prepEdge_eq 6 ⟨cntCnt, 0, cntN, 3, .prepEdge 7 0⟩ rfl t c1 hc1_tmp
    obtain ⟨hp7⟩ := evals_prepEdge_eq 7 ⟨cntCnt, 0, cntN, 2, .prepEdge 8 0⟩ rfl _ c1 hc1_tmp
    obtain ⟨hp8⟩ := evals_prepEdge_eq 8 ⟨cntCnt, 0, cntN, 1, .prepEdge 9 0⟩ rfl _ c1 hc1_tmp
    obtain ⟨hp9⟩ := evals_prepEdge_eq 9 ⟨cntCnt, 0, cntN, 0, .crossIncM⟩ rfl _ c1 hc1_tmp
    let acc' := [(r, n), (r, n + 1), (r, n + 2), (r, n + 3)] ++ acc
    let t' := Function.update t tokEdges (acc'.flatMap encodeCliqueEdge)
    have h4edges_raw := evals_trans hp6 (evals_trans hp7 (evals_trans hp8 hp9))
    have hte_eq : Function.update
        (Function.update
          (Function.update
            (Function.update t tokEdges
              (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 3) ++ t tokEdges))
            tokEdges (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 2) ++
              Function.update t tokEdges
                (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 3) ++ t tokEdges) tokEdges))
          tokEdges (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 1) ++
            Function.update
              (Function.update t tokEdges
                (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 3) ++ t tokEdges))
              tokEdges (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 2) ++
                Function.update t tokEdges
                  (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 3) ++ t tokEdges) tokEdges) tokEdges))
        tokEdges (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 0) ++
          Function.update
            (Function.update
              (Function.update t tokEdges
                (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 3) ++ t tokEdges))
              tokEdges (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 2) ++
                Function.update t tokEdges
                  (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 3) ++ t tokEdges) tokEdges))
            tokEdges (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 1) ++
              Function.update
                (Function.update t tokEdges
                  (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 3) ++ t tokEdges))
                tokEdges (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 2) ++
                  Function.update t tokEdges
                    (encodeCliqueEdge (c1 cntCnt + 0, c1 cntN + 3) ++ t tokEdges) tokEdges) tokEdges) tokEdges) = t' := by
      simp only [Function.update_self, Function.update_idem, hc1_cnt, hc1_n, add_zero, hte, t', acc']
      simp
    have h4edges : StateTransition.EvalsToInTime tmStep
        (mkCfg (some (.prepEdge 6 0)) t c1)
        (some (mkCfg (some .crossIncM) t' c1))
        (8 * n + 8 * r + 20) := by
      have h := h4edges_raw
      rw [hte_eq] at h
      exact evals_mono h (by rw [hc1_n, hc1_cnt]; omega)
    have hs_incM : tmStep (mkCfg (some .crossIncM) t' c1) =
        some (mkCfg (some .crossLoop) t' (Function.update c1 cntM (c1 cntM + 4))) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux (pushUnitN cntM 4 (gotoStmt .crossLoop)) none (mkStk t' c1)) = _
      rw [stepAux_pushUnitN, stepAux_gotoStmt]
    let c2 := Function.update c1 cntM (c1 cntM + 4)
    have hc2_n : c2 cntN = n := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_n]
    have hc2_cnt : c2 cntCnt = r := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_cnt]
    have hc2_tmp : c2 cntTmp1 = 0 := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_tmp]
    obtain ⟨hrest⟩ := ih (by omega) acc' t' c2 (Function.update_self _ _ _) hc2_n hc2_cnt hc2_tmp
    have hfull := evals_trans (evals_step hs_pop) (evals_trans h4edges (evals_trans (evals_step hs_incM) hrest))
    have hte_final : Function.update t' tokEdges ((pushCrossLoop n r acc').flatMap encodeCliqueEdge) =
        Function.update t tokEdges ((pushCrossLoop n (r + 1) acc).flatMap encodeCliqueEdge) := by
      dsimp [t', acc']; rw [Function.update_idem]; rfl
    have hc_final : Function.update (Function.update c2 cntCnt 0) cntM (c2 cntM + 4 * r) =
        Function.update (Function.update c cntCnt 0) cntM (c cntM + 4 * (r + 1)) := by
      have hm1 : c1 cntM = c cntM := by dsimp [c1]; rw [Function.update_of_ne (by decide)]
      have hm2 : c2 cntM = c cntM + 4 := by dsimp [c2]; rw [Function.update_self, hm1]
      rw [hm2]
      funext x
      by_cases h1' : x = cntM
      · subst h1'; simp; omega
      · by_cases h2' : x = cntCnt
        · subst h2'; simp [h1']
        · simp [c2, c1, h1', h2']
    rw [hte_final, hc_final] at hfull
    exact ⟨evals_mono hfull (by nlinarith)⟩

lemma evals_chooseLoop :
    ∀ (rem : ℕ) (t : TokId → List Computability.Γ') (c : CntId → ℕ),
      c cntCnt = rem → c cntTmp1 = 0 →
      Nonempty (StateTransition.EvalsToInTime tmStep
        (mkCfg (some .chooseLoop) t c)
        (some (mkCfg (some .hdrStart) t
          (Function.update (Function.update c cntCnt 0) cntK (c cntK + Nat.choose rem 2))))
        (rem * (2 * rem + 3) + 1)) := by
  intro rem
  induction rem with
  | zero =>
    intro t c hcc _
    refine ⟨evals_mono (evals_step ?_) (by omega)⟩
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux
      (popCnt cntCnt (gotoStmt (.addOp 2 0)) (gotoStmt .hdrStart)) none (mkStk t c)) = _
    rw [stepAux_popCnt_zero _ _ _ _ _ _ hcc, stepAux_gotoStmt]
    have hc : Function.update (Function.update c cntCnt 0) cntK (c cntK + Nat.choose 0 2) = c := by
      rw [Nat.choose_zero_succ, Nat.add_zero, ← hcc, Function.update_eq_self, Function.update_eq_self]
    rw [hc]
  | succ r ih =>
    intro t c hcc htmp
    let c1 := Function.update c cntCnt r
    have hs_pop : tmStep (mkCfg (some .chooseLoop) t c) =
        some (mkCfg (some (.addOp 2 0)) t c1) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux
        (popCnt cntCnt (gotoStmt (.addOp 2 0)) (gotoStmt .hdrStart)) none (mkStk t c)) = _
      rw [stepAux_popCnt_succ _ _ _ _ _ _ hcc, stepAux_gotoStmt]
    have hc1_tmp : c1 cntTmp1 = 0 := by dsimp [c1]; rw [Function.update_of_ne (by decide), htmp]
    have hc1_cnt : c1 cntCnt = r := by dsimp [c1]; rw [Function.update_self]
    obtain ⟨hadd⟩ := evals_addOp_eq 2 ⟨cntCnt, cntK, 1, .chooseLoop⟩ rfl t c1 hc1_tmp
    let c2 := Function.update c1 cntK (c1 cntK + 1 * c1 cntCnt)
    have hc2_cnt : c2 cntCnt = r := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_cnt]
    have hc2_tmp : c2 cntTmp1 = 0 := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_tmp]
    obtain ⟨hrest⟩ := ih t c2 hc2_cnt hc2_tmp
    have hfull := evals_trans (evals_step hs_pop) (evals_trans hadd hrest)
    have hc_final : Function.update (Function.update c2 cntCnt 0) cntK (c2 cntK + Nat.choose r 2) =
        Function.update (Function.update c cntCnt 0) cntK (c cntK + Nat.choose (r + 1) 2) := by
      have hk1 : c1 cntK = c cntK := by dsimp [c1]; rw [Function.update_of_ne (by decide)]
      have hk2 : c2 cntK = c cntK + r := by dsimp [c2]; rw [Function.update_self, hk1, hc1_cnt, one_mul]
      rw [hk2, choose_two_succ]
      funext x
      by_cases h1' : x = cntK
      · subst h1'; simp; omega
      · by_cases h2' : x = cntCnt
        · subst h2'; simp [h1']
        · simp [c2, c1, h1', h2']
    rw [hc_final] at hfull
    exact ⟨evals_mono hfull (by rw [hc1_cnt]; nlinarith)⟩

lemma evals_vtxLoop :
    ∀ (cnt0 cur0 : ℕ) (pref : List Computability.Γ')
      (t : TokId → List Computability.Γ') (c : CntId → ℕ),
      t tokOutRev = pref.reverse →
      c cntCur = cur0 → c cntCnt = cnt0 → c cntTmp1 = 0 →
      Nonempty (StateTransition.EvalsToInTime tmStep
        (mkCfg (some .vtxLoop) t c)
        (some (mkCfg (some (.addOp 9 0))
          (Function.update t tokOutRev (pref ++ (vtxTermEdgesAux cur0 cnt0).flatMap encodeCutEdge).reverse)
          (Function.update (Function.update c cntCnt 0) cntCur (cur0 + cnt0))))
        (cnt0 * (2 * (cur0 + cnt0) + 7) + 1)) := by
  intro cnt0
  induction cnt0 with
  | zero =>
    intro cur0 pref t c hrev hcur hcc _
    refine ⟨evals_mono (evals_step ?_) (by omega)⟩
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux
      (popCnt cntCnt (gotoStmt (.emitEdge 0 0)) (gotoStmt (.addOp 9 0))) none (mkStk t c)) = _
    rw [stepAux_popCnt_zero _ _ _ _ _ _ hcc, stepAux_gotoStmt]
    have ht : Function.update t tokOutRev (pref ++ (vtxTermEdgesAux cur0 0).flatMap encodeCutEdge).reverse = t := by
      simp [vtxTermEdgesAux, ← hrev, Function.update_eq_self]
    have hc : Function.update (Function.update c cntCnt 0) cntCur (cur0 + 0) = c := by
      rw [Nat.add_zero, ← hcc, Function.update_eq_self, ← hcur, Function.update_eq_self]
    rw [ht, hc]
  | succ r ih =>
    intro cur0 pref t c hrev hcur hcc htmp
    let c1 := Function.update c cntCnt r
    have hs_pop : tmStep (mkCfg (some .vtxLoop) t c) =
        some (mkCfg (some (.emitEdge 0 0)) t c1) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux
        (popCnt cntCnt (gotoStmt (.emitEdge 0 0)) (gotoStmt (.addOp 9 0))) none (mkStk t c)) = _
      rw [stepAux_popCnt_succ _ _ _ _ _ _ hcc, stepAux_gotoStmt]
    have hc1_tmp : c1 cntTmp1 = 0 := by dsimp [c1]; rw [Function.update_of_ne (by decide), htmp]
    have hc1_cur : c1 cntCur = cur0 := by dsimp [c1]; rw [Function.update_of_ne (by decide), hcur]
    have hc1_cnt : c1 cntCnt = r := by dsimp [c1]; rw [Function.update_self]
    obtain ⟨he0⟩ := evals_emitEdge_eq 0 ⟨some cntCur, 0, none, 1, 1, .vtxIncCur⟩ rfl t c1 hc1_tmp pref hrev
    dsimp only [optCntVal] at he0
    rw [hc1_cur, add_zero, zero_add] at he0
    let pref' := pref ++ encodeCutEdge ((cur0, 1), 1)
    let t1 := Function.update t tokOutRev pref'.reverse
    let c2 := Function.update c1 cntCur (cur0 + 1)
    have hs_inc : tmStep (mkCfg (some .vtxIncCur) t1 c1) =
        some (mkCfg (some .vtxLoop) t1 c2) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux (pushUnitN cntCur 1 (gotoStmt .vtxLoop)) none (mkStk t1 c1)) = _
      rw [stepAux_pushUnitN, stepAux_gotoStmt, hc1_cur]
    have hc2_cur : c2 cntCur = cur0 + 1 := by dsimp [c2]; rw [Function.update_self]
    have hc2_cnt : c2 cntCnt = r := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_cnt]
    have hc2_tmp : c2 cntTmp1 = 0 := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_tmp]
    obtain ⟨hrest⟩ := ih (cur0 + 1) pref' t1 c2 (Function.update_self _ _ _) hc2_cur hc2_cnt hc2_tmp
    have hfull := evals_trans (evals_step hs_pop) (evals_trans he0 (evals_trans (evals_step hs_inc) hrest))
    have ht_final : Function.update t1 tokOutRev
          (pref' ++ (vtxTermEdgesAux (cur0 + 1) r).flatMap encodeCutEdge).reverse =
        Function.update t tokOutRev
          (pref ++ (vtxTermEdgesAux cur0 (r + 1)).flatMap encodeCutEdge).reverse := by
      dsimp [t1, pref']; rw [Function.update_idem]
      simp [vtxTermEdgesAux, List.append_assoc]
    have hc_final : Function.update (Function.update c2 cntCnt 0) cntCur (cur0 + 1 + r) =
        Function.update (Function.update c cntCnt 0) cntCur (cur0 + (r + 1)) := by
      funext x
      by_cases h1' : x = cntCur
      · subst h1'; simp; omega
      · by_cases h2' : x = cntCnt
        · subst h2'; simp [h1']
        · simp [c2, c1, h1', h2']
    rw [ht_final, hc_final] at hfull
    exact ⟨evals_mono hfull (by nlinarith)⟩

lemma evals_baseLoop :
    ∀ (cnt0 cur0 : ℕ) (pref : List Computability.Γ')
      (t : TokId → List Computability.Γ') (c : CntId → ℕ),
      t tokOutRev = pref.reverse →
      c cntCur = cur0 → c cntCnt = cnt0 → c cntTmp1 = 0 →
      Nonempty (StateTransition.EvalsToInTime tmStep
        (mkCfg (some .baseLoop) t c)
        (some (mkCfg (some .gadgetReadBra)
          (Function.update t tokOutRev (pref ++ (basePathEdgesAux cur0 cnt0).flatMap encodeCutEdge).reverse)
          (Function.update (Function.update c cntCnt 0) cntCur (cur0 + cnt0))))
        (cnt0 * (4 * (cur0 + cnt0) + 12) + 1)) := by
  intro cnt0
  induction cnt0 with
  | zero =>
    intro cur0 pref t c hrev hcur hcc _
    refine ⟨evals_mono (evals_step ?_) (by omega)⟩
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux
      (popCnt cntCnt (gotoStmt (.emitEdge 1 0)) (gotoStmt .gadgetReadBra)) none (mkStk t c)) = _
    rw [stepAux_popCnt_zero _ _ _ _ _ _ hcc, stepAux_gotoStmt]
    have ht : Function.update t tokOutRev (pref ++ (basePathEdgesAux cur0 0).flatMap encodeCutEdge).reverse = t := by
      simp [basePathEdgesAux, ← hrev, Function.update_eq_self]
    have hc : Function.update (Function.update c cntCnt 0) cntCur (cur0 + 0) = c := by
      rw [Nat.add_zero, ← hcc, Function.update_eq_self, ← hcur, Function.update_eq_self]
    rw [ht, hc]
  | succ r ih =>
    intro cur0 pref t c hrev hcur hcc htmp
    let c1 := Function.update c cntCnt r
    have hs_pop : tmStep (mkCfg (some .baseLoop) t c) =
        some (mkCfg (some (.emitEdge 1 0)) t c1) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux
        (popCnt cntCnt (gotoStmt (.emitEdge 1 0)) (gotoStmt .gadgetReadBra)) none (mkStk t c)) = _
      rw [stepAux_popCnt_succ _ _ _ _ _ _ hcc, stepAux_gotoStmt]
    have hc1_tmp : c1 cntTmp1 = 0 := by dsimp [c1]; rw [Function.update_of_ne (by decide), htmp]
    have hc1_cur : c1 cntCur = cur0 := by dsimp [c1]; rw [Function.update_of_ne (by decide), hcur]
    have hc1_cnt : c1 cntCnt = r := by dsimp [c1]; rw [Function.update_self]
    obtain ⟨he1⟩ := evals_emitEdge_eq 1 ⟨none, 0, some cntCur, 0, 1, .emitEdge 2 0⟩ rfl t c1 hc1_tmp pref hrev
    dsimp only [optCntVal] at he1
    rw [hc1_cur, add_zero] at he1
    let pref1 := pref ++ encodeCutEdge ((0, cur0), 1)
    let t1 := Function.update t tokOutRev pref1.reverse
    obtain ⟨he2⟩ := evals_emitEdge_eq 2 ⟨some cntCur, 0, none, 1, 1, .baseIncCur⟩ rfl t1 c1 hc1_tmp pref1 (Function.update_self _ _ _)
    dsimp only [optCntVal] at he2
    rw [hc1_cur, add_zero, zero_add] at he2
    let pref2 := pref1 ++ encodeCutEdge ((cur0, 1), 1)
    let t2 := Function.update t tokOutRev pref2.reverse
    have ht2eq : Function.update t1 tokOutRev pref2.reverse = t2 := by
      dsimp [t1, t2]; rw [Function.update_idem]
    rw [ht2eq] at he2
    let c2 := Function.update c1 cntCur (cur0 + 1)
    have hs_inc : tmStep (mkCfg (some .baseIncCur) t2 c1) =
        some (mkCfg (some .baseLoop) t2 c2) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux (pushUnitN cntCur 1 (gotoStmt .baseLoop)) none (mkStk t2 c1)) = _
      rw [stepAux_pushUnitN, stepAux_gotoStmt, hc1_cur]
    have hc2_cur : c2 cntCur = cur0 + 1 := by dsimp [c2]; rw [Function.update_self]
    have hc2_cnt : c2 cntCnt = r := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_cnt]
    have hc2_tmp : c2 cntTmp1 = 0 := by dsimp [c2]; rw [Function.update_of_ne (by decide), hc1_tmp]
    obtain ⟨hrest⟩ := ih (cur0 + 1) pref2 t2 c2 (Function.update_self _ _ _) hc2_cur hc2_cnt hc2_tmp
    have hfull := evals_trans (evals_step hs_pop)
      (evals_trans he1 (evals_trans he2 (evals_trans (evals_step hs_inc) hrest)))
    have ht_final : Function.update t2 tokOutRev
          (pref2 ++ (basePathEdgesAux (cur0 + 1) r).flatMap encodeCutEdge).reverse =
        Function.update t tokOutRev
          (pref ++ (basePathEdgesAux cur0 (r + 1)).flatMap encodeCutEdge).reverse := by
      dsimp [t2, pref2, pref1]; rw [Function.update_idem]
      simp [basePathEdgesAux, List.append_assoc]
    have hc_final : Function.update (Function.update c2 cntCnt 0) cntCur (cur0 + 1 + r) =
        Function.update (Function.update c cntCnt 0) cntCur (cur0 + (r + 1)) := by
      funext x
      by_cases h1' : x = cntCur
      · subst h1'; simp; omega
      · by_cases h2' : x = cntCnt
        · subst h2'; simp [h1']
        · simp [c2, c1, h1', h2']
    rw [ht_final, hc_final] at hfull
    exact ⟨evals_mono hfull (by nlinarith)⟩

lemma evals_singleGadget (cur0 u0 v0 : ℕ) (pref : List Computability.Γ')
    (t : TokId → List Computability.Γ') (c : CntId → ℕ)
    (hrev : t tokOutRev = pref.reverse)
    (hcur : c cntCur = cur0) (hu : c cntU = u0) (hv : c cntV = v0) (htmp : c cntTmp1 = 0) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.emitEdge 3 0)) t c)
      (some (mkCfg (some (.clearOp 0))
        (Function.update t tokOutRev (pref ++ (singleEdgeGadget cur0 u0 v0).flatMap encodeCutEdge).reverse)
        c))
      (38 * cur0 + 4 * u0 + 4 * v0 + 75)) := by
  have stepE : ∀ (idx : Fin 18) (sp : EdgeSpec), edgeSpec idx = sp → ∀ (p : List Computability.Γ'),
      let xv := optCntVal c sp.xSrc + sp.xOff
      let yv := optCntVal c sp.ySrc + sp.yOff
      Nonempty (StateTransition.EvalsToInTime tmStep
        (mkCfg (some (.emitEdge idx 0)) (Function.update t tokOutRev p.reverse) c)
        (some (mkCfg (some sp.next)
          (Function.update t tokOutRev (p ++ encodeCutEdge ((xv, yv), sp.cost)).reverse) c))
        (2 * optCntVal c sp.xSrc + 2 * optCntVal c sp.ySrc + 5)) := by
    intro idx sp hsp p
    obtain ⟨h⟩ := evals_emitEdge_eq idx sp hsp (Function.update t tokOutRev p.reverse) c htmp p (Function.update_self _ _ _)
    rw [Function.update_idem] at h
    exact ⟨h⟩
  have htu : t = Function.update t tokOutRev pref.reverse := by
    rw [← hrev, Function.update_eq_self]
  obtain ⟨e3⟩ := stepE 3 ⟨some cntCur, 0, none, 1, 2, .emitEdge 4 0⟩ rfl pref
  obtain ⟨e4⟩ := stepE 4 ⟨none, 0, some cntCur, 1, 1, .emitEdge 5 0⟩ rfl _
  obtain ⟨e5⟩ := stepE 5 ⟨some cntCur, 1, some cntCur, 0, 1, .emitEdge 6 0⟩ rfl _
  obtain ⟨e6⟩ := stepE 6 ⟨none, 0, some cntCur, 2, 1, .emitEdge 7 0⟩ rfl _
  obtain ⟨e7⟩ := stepE 7 ⟨some cntCur, 2, some cntCur, 0, 1, .emitEdge 8 0⟩ rfl _
  obtain ⟨e8⟩ := stepE 8 ⟨none, 0, some cntCur, 3, 1, .emitEdge 9 0⟩ rfl _
  obtain ⟨e9⟩ := stepE 9 ⟨some cntCur, 3, some cntU, 2, 1, .emitEdge 10 0⟩ rfl _
  obtain ⟨e10⟩ := stepE 10 ⟨some cntU, 2, some cntCur, 0, 1, .emitEdge 11 0⟩ rfl _
  obtain ⟨e11⟩ := stepE 11 ⟨some cntCur, 0, some cntCur, 4, 1, .emitEdge 12 0⟩ rfl _
  obtain ⟨e12⟩ := stepE 12 ⟨some cntCur, 4, none, 1, 1, .emitEdge 13 0⟩ rfl _
  obtain ⟨e13⟩ := stepE 13 ⟨none, 0, some cntCur, 5, 1, .emitEdge 14 0⟩ rfl _
  obtain ⟨e14⟩ := stepE 14 ⟨some cntCur, 5, some cntV, 2, 1, .emitEdge 15 0⟩ rfl _
  obtain ⟨e15⟩ := stepE 15 ⟨some cntV, 2, some cntCur, 0, 1, .emitEdge 16 0⟩ rfl _
  obtain ⟨e16⟩ := stepE 16 ⟨some cntCur, 0, some cntCur, 6, 1, .emitEdge 17 0⟩ rfl _
  obtain ⟨e17⟩ := stepE 17 ⟨some cntCur, 6, none, 1, 1, .clearOp 0⟩ rfl _
  dsimp only [optCntVal] at e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17
  have hall := evals_trans e3 (evals_trans e4 (evals_trans e5 (evals_trans e6
    (evals_trans e7 (evals_trans e8 (evals_trans e9 (evals_trans e10
    (evals_trans e11 (evals_trans e12 (evals_trans e13 (evals_trans e14
    (evals_trans e15 (evals_trans e16 e17)))))))))))))
  rw [← htu] at hall
  have hu2 : u0 + 2 = 2 + u0 := Nat.add_comm _ _
  have hv2 : v0 + 2 = 2 + v0 := Nat.add_comm _ _
  rw [hcur, hu, hv, hu2, hv2] at hall
  have hpeq :
      pref ++ encodeCutEdge ((cur0 + 0, 0 + 1), 2) ++
        encodeCutEdge ((0 + 0, cur0 + 1), 1) ++
        encodeCutEdge ((cur0 + 1, cur0 + 0), 1) ++
        encodeCutEdge ((0 + 0, cur0 + 2), 1) ++
        encodeCutEdge ((cur0 + 2, cur0 + 0), 1) ++
        encodeCutEdge ((0 + 0, cur0 + 3), 1) ++
        encodeCutEdge ((cur0 + 3, 2 + u0), 1) ++
        encodeCutEdge ((2 + u0, cur0 + 0), 1) ++
        encodeCutEdge ((cur0 + 0, cur0 + 4), 1) ++
        encodeCutEdge ((cur0 + 4, 0 + 1), 1) ++
        encodeCutEdge ((0 + 0, cur0 + 5), 1) ++
        encodeCutEdge ((cur0 + 5, 2 + v0), 1) ++
        encodeCutEdge ((2 + v0, cur0 + 0), 1) ++
        encodeCutEdge ((cur0 + 0, cur0 + 6), 1) ++
        encodeCutEdge ((cur0 + 6, 0 + 1), 1) =
      pref ++ (singleEdgeGadget cur0 u0 v0).flatMap encodeCutEdge := by
    simp [singleEdgeGadget, List.append_assoc]
  rw [hpeq] at hall
  exact ⟨evals_mono hall (by omega)⟩

lemma evals_gadgetLoop (B : ℕ) :
    ∀ (es : List (ℕ × ℕ)) (cur0 : ℕ) (pref : List Computability.Γ')
      (t : TokId → List Computability.Γ') (c : CntId → ℕ),
      (∀ uv ∈ es, uv.1 ≤ B ∧ uv.2 ≤ B) →
      cur0 + 7 * es.length ≤ B →
      t tokEdges = es.flatMap encodeCliqueEdge →
      t tokOutRev = pref.reverse →
      c cntCur = cur0 → c cntU = 0 → c cntV = 0 → c cntTmp1 = 0 →
      Nonempty (StateTransition.EvalsToInTime tmStep
        (mkCfg (some .gadgetReadBra) t c)
        (some (mkCfg (some (.clearOp 2))
          (Function.update (Function.update t tokEdges []) tokOutRev
            (pref ++ (gadgetEdgesAux cur0 es).flatMap encodeCutEdge).reverse)
          (Function.update c cntCur (cur0 + 7 * es.length))))
        (es.length * (50 * B + 81) + 1)) := by
  intro es
  induction es with
  | nil =>
    intro cur0 pref t c _ _ hte hrev hcur _ _ _
    refine ⟨evals_mono (evals_step ?_) (by omega)⟩
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux _ (t tokEdges).head?
      (Function.update (mkStk t c) (Sum.inl tokEdges) (t tokEdges).tail)) = _
    rw [hte]
    simp only [List.flatMap_nil, List.head?_nil, List.tail_nil, mkStk_update_tok]
    change some (Turing.TM2.stepAux (gotoStmt (.clearOp 2)) none _) = _
    rw [stepAux_gotoStmt]
    have ht1 : Function.update t tokEdges [] = t := by
      rw [List.flatMap_nil] at hte; rw [← hte, Function.update_eq_self]
    have ht2 : Function.update t tokOutRev (pref ++ (gadgetEdgesAux cur0 []).flatMap encodeCutEdge).reverse = t := by
      simp [gadgetEdgesAux, ← hrev, Function.update_eq_self]
    have hc1 : Function.update c cntCur (cur0 + 7 * ([] : List (ℕ × ℕ)).length) = c := by
      simp [← hcur, Function.update_eq_self]
    rw [ht1, ht2, hc1]
  | cons uv rest ih =>
    rcases uv with ⟨u0, v0⟩
    intro cur0 pref t c hB hcurB hte hrev hcur hu hv htmp
    have huvB := hB (u0, v0) (List.mem_cons_self ..)
    have hrestB : ∀ p ∈ rest, p.1 ≤ B ∧ p.2 ≤ B := fun p hp => hB p (List.mem_cons_of_mem _ hp)
    let restEnc := rest.flatMap encodeCliqueEdge
    -- 1. gadgetReadBra pops bra
    let t1 := Function.update t tokEdges
      (encUnary u0 ++ [Computability.Γ'.comma] ++ encUnary v0 ++ [Computability.Γ'.ket] ++ restEnc)
    have hs_bra : tmStep (mkCfg (some .gadgetReadBra) t c) =
        some (mkCfg (some .gadgetReadU) t1 c) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux _ (t tokEdges).head?
        (Function.update (mkStk t c) (Sum.inl tokEdges) (t tokEdges).tail)) = _
      rw [hte]
      simp only [List.flatMap_cons, encodeCliqueEdge, List.cons_append, List.head?_cons,
        List.tail_cons, mkStk_update_tok, List.append_assoc]
      change some (Turing.TM2.stepAux (gotoStmt .gadgetReadU) (some Computability.Γ'.bra) _) = _
      rw [stepAux_gotoStmt]
      simp [t1, restEnc, List.append_assoc]
    -- 2. gadgetReadU reads u0 + comma
    have hpU : tmProg .gadgetReadU = Turing.TM2.Stmt.pop (Sum.inl tokEdges) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v == some (Computability.Γ'.bit true))
          (pushUnitN cntU 1 (gotoStmt .gadgetReadU)) (gotoStmt .gadgetReadV)) := rfl
    have ht1_eq : t1 tokEdges = encUnary u0 ++ [Computability.Γ'.comma] ++
        (encUnary v0 ++ [Computability.Γ'.ket] ++ restEnc) := by
      dsimp [t1]; rw [Function.update_self]; simp [List.append_assoc]
    obtain ⟨hs_u⟩ := evals_read_unary .gadgetReadU .gadgetReadV tokEdges cntU
      Computability.Γ'.comma (by decide) hpU u0 _ t1 c ht1_eq
    let t2 := Function.update t tokEdges (encUnary v0 ++ [Computability.Γ'.ket] ++ restEnc)
    let c1 := Function.update c cntU u0
    have ht2eq : Function.update t1 tokEdges (encUnary v0 ++ [Computability.Γ'.ket] ++ restEnc) = t2 := by
      dsimp [t1, t2]; rw [Function.update_idem]
    have hc1eq : Function.update c cntU (c cntU + u0) = c1 := by rw [hu, Nat.zero_add]
    rw [ht2eq, hc1eq] at hs_u
    -- 3. gadgetReadV reads v0 + ket
    have hpV : tmProg .gadgetReadV = Turing.TM2.Stmt.pop (Sum.inl tokEdges) (fun _ o => o)
        (Turing.TM2.Stmt.branch (fun v => v == some (Computability.Γ'.bit true))
          (pushUnitN cntV 1 (gotoStmt .gadgetReadV)) (gotoStmt (.emitEdge 3 0))) := rfl
    have ht2_eq : t2 tokEdges = encUnary v0 ++ [Computability.Γ'.ket] ++ restEnc := by
      dsimp [t2]; rw [Function.update_self]
    obtain ⟨hs_v⟩ := evals_read_unary .gadgetReadV (.emitEdge 3 0) tokEdges cntV
      Computability.Γ'.ket (by decide) hpV v0 restEnc t2 c1 ht2_eq
    let t3 := Function.update t tokEdges restEnc
    let c2 := Function.update c1 cntV v0
    have ht3eq : Function.update t2 tokEdges restEnc = t3 := by
      dsimp [t2, t3]; rw [Function.update_idem]
    have hc1_v : c1 cntV = 0 := by dsimp [c1]; rw [Function.update_of_ne (by decide), hv]
    have hc2eq : Function.update c1 cntV (c1 cntV + v0) = c2 := by rw [hc1_v, Nat.zero_add]
    rw [ht3eq, hc2eq] at hs_v
    -- 4. singleEdgeGadget
    have ht3_rev : t3 tokOutRev = pref.reverse := by
      dsimp [t3]; rw [Function.update_of_ne (by decide), hrev]
    have hc2_cur : c2 cntCur = cur0 := by
      dsimp [c2, c1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), hcur]
    have hc2_u : c2 cntU = u0 := by
      dsimp [c2, c1]; rw [Function.update_of_ne (by decide), Function.update_self]
    have hc2_v : c2 cntV = v0 := by dsimp [c2]; rw [Function.update_self]
    have hc2_tmp : c2 cntTmp1 = 0 := by
      dsimp [c2, c1]; rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide), htmp]
    obtain ⟨hs_gad⟩ := evals_singleGadget cur0 u0 v0 pref t3 c2 ht3_rev hc2_cur hc2_u hc2_v hc2_tmp
    let pref' := pref ++ (singleEdgeGadget cur0 u0 v0).flatMap encodeCutEdge
    let t4 := Function.update t3 tokOutRev pref'.reverse
    -- 5. clearOp 0 (u) & clearOp 1 (v) & gadgetIncCur
    obtain ⟨hs_cu⟩ := evals_clearOp_eq 0 cntU (.clearOp 1) rfl t4 c2
    rw [hc2_u] at hs_cu
    let c3 := Function.update c2 cntU 0
    obtain ⟨hs_cv⟩ := evals_clearOp_eq 1 cntV .gadgetIncCur rfl t4 c3
    have hc3_v : c3 cntV = v0 := by dsimp [c3]; rw [Function.update_of_ne (by decide), hc2_v]
    rw [hc3_v] at hs_cv
    have hc4_eq : Function.update c3 cntV 0 = c := by
      funext x
      by_cases h1' : x = cntV
      · subst h1'; simp [hv]
      · by_cases h2' : x = cntU
        · subst h2'; simp [c3, h1', hu]
        · simp [c3, c2, c1, h1', h2']
    rw [hc4_eq] at hs_cv
    let c5 := Function.update c cntCur (cur0 + 7)
    have hs_inc : tmStep (mkCfg (some .gadgetIncCur) t4 c) =
        some (mkCfg (some .gadgetReadBra) t4 c5) := by
      rw [tmStep_mkCfg]
      change some (Turing.TM2.stepAux (pushUnitN cntCur 7 (gotoStmt .gadgetReadBra)) none (mkStk t4 c)) = _
      rw [stepAux_pushUnitN, stepAux_gotoStmt, hcur]
    -- 6. IH on rest
    have ht4_ed : t4 tokEdges = restEnc := by
      dsimp [t4, t3]; rw [Function.update_of_ne (by decide), Function.update_self]
    have ht4_rev : t4 tokOutRev = pref'.reverse := by dsimp [t4]; rw [Function.update_self]
    have hc5_cur : c5 cntCur = cur0 + 7 := by dsimp [c5]; rw [Function.update_self]
    have hc5_u : c5 cntU = 0 := by dsimp [c5]; rw [Function.update_of_ne (by decide), hu]
    have hc5_v : c5 cntV = 0 := by dsimp [c5]; rw [Function.update_of_ne (by decide), hv]
    have hc5_tmp : c5 cntTmp1 = 0 := by dsimp [c5]; rw [Function.update_of_ne (by decide), htmp]
    have hcurB' : cur0 + 7 + 7 * rest.length ≤ B := by simp only [List.length_cons] at hcurB; omega
    obtain ⟨hrest⟩ := ih (cur0 + 7) pref' t4 c5 hrestB hcurB' ht4_ed ht4_rev hc5_cur hc5_u hc5_v hc5_tmp
    have hfull := evals_trans (evals_step hs_bra)
      (evals_trans hs_u (evals_trans hs_v (evals_trans hs_gad
        (evals_trans hs_cu (evals_trans hs_cv (evals_trans (evals_step hs_inc) hrest))))))
    have ht_final : Function.update (Function.update t4 tokEdges []) tokOutRev
          (pref' ++ (gadgetEdgesAux (cur0 + 7) rest).flatMap encodeCutEdge).reverse =
        Function.update (Function.update t tokEdges []) tokOutRev
          (pref ++ (gadgetEdgesAux cur0 ((u0, v0) :: rest)).flatMap encodeCutEdge).reverse := by
      funext ti
      by_cases h1' : ti = tokOutRev
      · subst h1'; simp [pref', gadgetEdgesAux, List.append_assoc]
      · by_cases h2' : ti = tokEdges
        · subst h2'; simp [h1']
        · simp [t4, t3, h1', h2']
    have hc_final : Function.update c5 cntCur (cur0 + 7 + 7 * rest.length) =
        Function.update c cntCur (cur0 + 7 * ((u0, v0) :: rest).length) := by
      dsimp [c5]; rw [Function.update_idem]
      congr 1; omega
    rw [ht_final, hc_final] at hfull
    have hcur_le_B : cur0 ≤ B := by simp at hcurB; omega
    exact ⟨evals_mono hfull (by simp only [List.length_cons]; nlinarith)⟩

/-! ### Encoding Length Bounds -/

lemma length_encodeCliqueEdge (uv : ℕ × ℕ) :
    (encodeCliqueEdge uv).length = uv.1 + uv.2 + 3 := by
  simp [encodeCliqueEdge, encUnary]; omega

lemma length_flatMap_encodeCliqueEdge {es : List (ℕ × ℕ)} {n : ℕ}
    (h : ∀ uv ∈ es, uv.1 < n ∧ uv.2 < n) :
    (es.flatMap encodeCliqueEdge).length ≤ es.length * (2 * n + 3) := by
  induction es with
  | nil => simp
  | cons uv rest ih =>
    have huv := h uv (List.mem_cons_self ..)
    have hrest := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [List.flatMap_cons, List.length_append, length_encodeCliqueEdge, List.length_cons]
    nlinarith

lemma length_encodeCutEdge (e : (ℕ × ℕ) × ℕ) :
    (encodeCutEdge e).length = e.1.1 + e.1.2 + e.2 + 4 := by
  simp [encodeCutEdge, encUnary]; omega

lemma length_flatMap_encodeCutEdge {es : List ((ℕ × ℕ) × ℕ)} {N : ℕ}
    (h : ∀ e ∈ es, e.1.1 < N ∧ e.1.2 < N ∧ e.2 ≤ 2) :
    (es.flatMap encodeCutEdge).length ≤ es.length * (2 * N + 6) := by
  induction es with
  | nil => simp
  | cons e rest ih =>
    have he := h e (List.mem_cons_self ..)
    have hrest := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    simp only [List.flatMap_cons, List.length_append, length_encodeCutEdge, List.length_cons]
    nlinarith

lemma length_encodeCut_le {J : CutInput}
    (hJ : ∀ e ∈ J.edges, e.1.1 < J.numVerts ∧ e.1.2 < J.numVerts ∧ e.2 ≤ 2) :
    (encodeCut J).length ≤
      J.numVerts + J.s + J.t + J.k + J.budget + 5 + J.edges.length * (2 * J.numVerts + 6) := by
  simp only [encodeCut, List.length_append, encUnary, List.length_replicate, List.length_cons,
    List.length_nil]
  have hf := length_flatMap_encodeCutEdge hJ
  omega

/-! ### Complete End-to-End TM2 Execution Theorem -/

lemma initList_eq_mkCfg (xs : List Computability.Γ') :
    Turing.initList reductionTM xs =
      mkCfg (some .parseN) (mkTok xs [] [] [] []) (mkCnt 0 0 0 0 0 0 0 0 0 0) := by
  dsimp [Turing.initList, reductionTM, mkCfg]
  congr 1
  funext i
  cases i with
  | inl ti =>
    fin_cases ti <;> rfl
  | inr ci =>
    fin_cases ci <;> rfl

lemma haltList_eq_mkCfg (ys : List Computability.Γ') :
    Turing.haltList reductionTM ys =
      mkCfg none (mkTok [] ys [] [] []) (mkCnt 0 0 0 0 0 0 0 0 0 0) := by
  dsimp [Turing.haltList, reductionTM, mkCfg]
  congr 1
  funext i
  cases i with
  | inl ti =>
    fin_cases ti <;> rfl
  | inr ci =>
    fin_cases ci <;> rfl

def timeFactor (k₀ : ℕ) : ℕ :=
  200000 * (((k₀ + 4) * (k₀ + 4) + 10) * ((k₀ + 4) * (k₀ + 4) + 10))

lemma evals_phaseA (I : CliqueInput) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some .parseN) (mkTok (encodeClique I) [] [] [] []) (mkCnt 0 0 0 0 0 0 0 0 0 0))
      (some (mkCfg (some (.prepEdge 0 0))
        (mkTok [] [] [] (I.edgeList.flatMap encodeCliqueEdge) [])
        (mkCnt I.numVerts I.k₀ I.edgeList.length 0 0 0 0 0 0 0)))
      (I.numVerts + I.k₀ + 2 * (I.edgeList.flatMap encodeCliqueEdge).length + 4)) := by
  set n := I.numVerts
  set k0 := I.k₀
  set m := I.edgeList.length
  set es0 := I.edgeList.flatMap encodeCliqueEdge
  let tA0 := mkTok (encodeClique I) [] [] [] []
  let cA0 := mkCnt 0 0 0 0 0 0 0 0 0 0
  have htA0_in : tA0 tokIn = encUnary n ++ [Computability.Γ'.comma] ++
      (encUnary k0 ++ [Computability.Γ'.comma] ++ es0) := by
    simp [tA0, encodeClique, es0, n, k0, List.append_assoc]
  obtain ⟨hA1⟩ := evals_read_unary .parseN .parseK0 tokIn cntN Computability.Γ'.comma
    (by decide) rfl n _ tA0 cA0 htA0_in
  simp only [tA0, cA0, update_mkTok_in, update_mkCnt_n, mkCnt_n, zero_add] at hA1
  let tA1 := mkTok (encUnary k0 ++ [Computability.Γ'.comma] ++ es0) [] [] [] []
  let cA1 := mkCnt n 0 0 0 0 0 0 0 0 0
  obtain ⟨hA2⟩ := evals_read_unary .parseK0 .parseEdges tokIn cntK0 Computability.Γ'.comma
    (by decide) rfl k0 es0 tA1 cA1 rfl
  simp only [tA1, cA1, update_mkTok_in, update_mkCnt_k0, mkCnt_k0, zero_add] at hA2
  let tA2 := mkTok es0 [] [] [] []
  let cA2 := mkCnt n k0 0 0 0 0 0 0 0 0
  obtain ⟨hA3⟩ := evals_parseEdges es0 tA2 cA2 rfl
  have hes0_bra : es0.countP (· == Computability.Γ'.bra) = m := countP_bra_encodeCliqueEdges I.edgeList
  simp only [tA2, cA2, update_mkTok_in, update_mkTok_edgesTmp, mkTok_edgesTmp, List.append_nil,
    update_mkCnt_m, mkCnt_m, zero_add, hes0_bra] at hA3
  let tA3 := mkTok [] [] [] [] es0.reverse
  let cA3 := mkCnt n k0 m 0 0 0 0 0 0 0
  obtain ⟨hA4⟩ := evals_rev_tok .revEdges tokEdgesTmp tokEdges (by decide)
    (gotoStmt (.prepEdge 0 0)) rfl es0.reverse tA3 cA3 rfl
  simp only [stepAux_gotoStmt, tA3, update_mkTok_edgesTmp, update_mkTok_edges, mkTok_edges,
    List.reverse_reverse, List.append_nil, List.length_reverse] at hA4
  exact ⟨evals_mono (evals_trans hA1 (evals_trans hA2 (evals_trans hA3 hA4))) (by omega)⟩

lemma evals_phaseB (I : CliqueInput) :
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.prepEdge 0 0))
        (mkTok [] [] [] (I.edgeList.flatMap encodeCliqueEdge) [])
        (mkCnt I.numVerts I.k₀ I.edgeList.length 0 0 0 0 0 0 0))
      (some (mkCfg (some .chooseLoop)
        (mkTok [] [] [] ((paddedEdges I).flatMap encodeCliqueEdge) [])
        (mkCnt (I.numVerts + 4) (I.k₀ + 4) (4 * I.numVerts + 6 + I.edgeList.length) 0 0 0 0 (I.k₀ + 4) 0 0)))
      (I.numVerts * (16 * I.numVerts + 26) + 26 * I.numVerts + 2 * (I.k₀ + 4) + 37)) := by
  set n := I.numVerts
  set k0 := I.k₀
  set m := I.edgeList.length
  set n' := n + 4
  set k0' := k0 + 4
  set m' := 4 * n + 6 + m
  let tB0 := mkTok [] [] [] (I.edgeList.flatMap encodeCliqueEdge) []
  let cA3 := mkCnt n k0 m 0 0 0 0 0 0 0
  have stepB : ∀ (idx : Fin 10) (sp : PrepSpec), prepSpec idx = sp → ∀ (acc : List (ℕ × ℕ)),
      Nonempty (StateTransition.EvalsToInTime tmStep
        (mkCfg (some (.prepEdge idx 0)) (mkTok [] [] [] (acc.flatMap encodeCliqueEdge) []) cA3)
        (some (mkCfg (some sp.next)
          (mkTok [] [] [] (((cA3 sp.uSrc + sp.uOff, cA3 sp.vSrc + sp.vOff) :: acc).flatMap encodeCliqueEdge) [])
          cA3))
        (2 * cA3 sp.vSrc + 2 * cA3 sp.uSrc + 5)) := by
    intro idx sp hsp acc
    obtain ⟨h⟩ := evals_prepEdge_eq idx sp hsp
      (mkTok [] [] [] (acc.flatMap encodeCliqueEdge) []) cA3 rfl
    simp only [update_mkTok_edges, mkTok_edges] at h
    exact ⟨h⟩
  obtain ⟨hB0⟩ := stepB 0 ⟨cntN, 2, cntN, 3, .prepEdge 1 0⟩ rfl I.edgeList
  obtain ⟨hB1⟩ := stepB 1 ⟨cntN, 1, cntN, 3, .prepEdge 2 0⟩ rfl _
  obtain ⟨hB2⟩ := stepB 2 ⟨cntN, 1, cntN, 2, .prepEdge 3 0⟩ rfl _
  obtain ⟨hB3⟩ := stepB 3 ⟨cntN, 0, cntN, 3, .prepEdge 4 0⟩ rfl _
  obtain ⟨hB4⟩ := stepB 4 ⟨cntN, 0, cntN, 2, .prepEdge 5 0⟩ rfl _
  obtain ⟨hB5⟩ := stepB 5 ⟨cntN, 0, cntN, 1, .k4Done⟩ rfl _
  have hBk4_raw := evals_trans hB0 (evals_trans hB1 (evals_trans hB2
    (evals_trans hB3 (evals_trans hB4 hB5))))
  let tB1 := mkTok [] [] [] ((k4InternalEdges n ++ I.edgeList).flatMap encodeCliqueEdge) []
  have hBk4 : StateTransition.EvalsToInTime tmStep
      (mkCfg (some (.prepEdge 0 0)) tB0 cA3)
      (some (mkCfg (some .k4Done) tB1 cA3))
      (24 * n + 30) := by
    have h := hBk4_raw
    dsimp only [cA3, mkCnt_n, add_zero] at h
    exact evals_mono h (by omega)
  let cB1 := mkCnt n k0 (m + 6) 0 0 0 0 0 0 0
  have hs_k4Done : tmStep (mkCfg (some .k4Done) tB1 cA3) =
      some (mkCfg (some (.addOp 0 0)) tB1 cB1) := by
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux (pushUnitN cntM 6 (gotoStmt (.addOp 0 0))) none (mkStk tB1 cA3)) = _
    rw [stepAux_pushUnitN, stepAux_gotoStmt]
    simp only [cA3, cB1, update_mkCnt_m, mkCnt_m]
  obtain ⟨hB_cpN⟩ := evals_addOp_eq 0 ⟨cntN, cntCnt, 1, .crossLoop⟩ rfl tB1 cB1 rfl
  simp only [cB1, update_mkCnt_cnt, mkCnt_cnt, mkCnt_n, zero_add, one_mul] at hB_cpN
  let cB2 := mkCnt n k0 (m + 6) 0 0 0 0 n 0 0
  obtain ⟨hB_cross⟩ := evals_crossLoop n n (le_refl n) (k4InternalEdges n ++ I.edgeList)
    tB1 cB2 rfl rfl rfl rfl
  simp only [tB1, cB2, update_mkTok_edges, update_mkCnt_cnt, update_mkCnt_m, mkCnt_m] at hB_cross
  have hm'_eq : m + 6 + 4 * n = m' := by omega
  rw [hm'_eq] at hB_cross
  let tB2 := mkTok [] [] [] ((paddedEdges I).flatMap encodeCliqueEdge) []
  let cB3 := mkCnt n k0 m' 0 0 0 0 0 0 0
  let cB4 := mkCnt n' k0' m' 0 0 0 0 0 0 0
  have hs_padFin : tmStep (mkCfg (some .padFinish) tB2 cB3) =
      some (mkCfg (some (.addOp 1 0)) tB2 cB4) := by
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux
      (pushUnitN cntN 4 (pushUnitN cntK0 4 (gotoStmt (.addOp 1 0)))) none (mkStk tB2 cB3)) = _
    rw [stepAux_pushUnitN, stepAux_pushUnitN, stepAux_gotoStmt]
    simp only [cB3, cB4, update_mkCnt_n, update_mkCnt_k0, mkCnt_n, mkCnt_k0, n', k0']
  obtain ⟨hB_cpK0⟩ := evals_addOp_eq 1 ⟨cntK0, cntCnt, 1, .chooseLoop⟩ rfl tB2 cB4 rfl
  simp only [cB4, update_mkCnt_cnt, mkCnt_cnt, mkCnt_k0, zero_add, one_mul] at hB_cpK0
  have hB := evals_trans hBk4 (evals_trans (evals_step hs_k4Done)
    (evals_trans hB_cpN (evals_trans hB_cross (evals_trans (evals_step hs_padFin) hB_cpK0))))
  exact ⟨evals_mono hB (by omega)⟩

def cutHdrPref (n' k0' m' : ℕ) : List Computability.Γ' :=
  let k := Nat.choose k0' 2
  let N := 2 + n' + 2 * k + 7 * m'
  let bud := 4 * m' + k0'
  encUnary N ++ [Computability.Γ'.comma] ++ encUnary 0 ++ [Computability.Γ'.comma] ++
    encUnary 1 ++ [Computability.Γ'.comma] ++ encUnary k ++ [Computability.Γ'.comma] ++
    encUnary bud ++ [Computability.Γ'.comma]

lemma evals_phaseD (n' k0' m' : ℕ) (esEnc : List Computability.Γ') :
    let k := Nat.choose k0' 2
    let N := 2 + n' + 2 * k + 7 * m'
    let bud := 4 * m' + k0'
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some .hdrStart) (mkTok [] [] [] esEnc []) (mkCnt n' k0' m' k 0 0 0 0 0 0))
      (some (mkCfg (some .vtxLoop)
        (mkTok [] [] (cutHdrPref n' k0' m').reverse esEnc [])
        (mkCnt n' k0' m' k 2 0 0 n' 0 0)))
      (N + bud + 4 * n' + 4 * k + 4 * m' + 2 * k0' + 22)) := by
  intro k N bud
  let tB2 := mkTok [] [] [] esEnc []
  let cD0 := mkCnt n' k0' m' k 0 0 0 0 0 0
  let cD1 := mkCnt n' k0' m' k 0 0 0 0 0 2
  have hs_hdrStart : tmStep (mkCfg (some .hdrStart) tB2 cD0) =
      some (mkCfg (some (.addOp 3 0)) tB2 cD1) := by
    rw [tmStep_mkCfg]
    change some (Turing.TM2.stepAux (pushUnitN cntTmp2 2 (gotoStmt (.addOp 3 0))) none (mkStk tB2 cD0)) = _
    rw [stepAux_pushUnitN, stepAux_gotoStmt]
    simp only [cD0, cD1, update_mkCnt_tmp2, mkCnt_tmp2, zero_add]
  obtain ⟨hD3⟩ := evals_addOp_eq 3 ⟨cntN, cntTmp2, 1, .addOp 4 0⟩ rfl tB2 cD1 rfl
  simp only [cD1, update_mkCnt_tmp2, mkCnt_tmp2, mkCnt_n, one_mul] at hD3
  let cD2 := mkCnt n' k0' m' k 0 0 0 0 0 (2 + n')
  obtain ⟨hD4⟩ := evals_addOp_eq 4 ⟨cntK, cntTmp2, 2, .addOp 5 0⟩ rfl tB2 cD2 rfl
  simp only [cD2, update_mkCnt_tmp2, mkCnt_tmp2, mkCnt_k] at hD4
  let cD3 := mkCnt n' k0' m' k 0 0 0 0 0 (2 + n' + 2 * k)
  obtain ⟨hD5⟩ := evals_addOp_eq 5 ⟨cntM, cntTmp2, 7, .hdrEmit 0 0⟩ rfl tB2 cD3 rfl
  simp only [cD3, update_mkCnt_tmp2, mkCnt_tmp2, mkCnt_m] at hD5
  let cD4 := mkCnt n' k0' m' k 0 0 0 0 0 N
  obtain ⟨hDe0⟩ := evals_drain_to_tok_loop (.hdrEmit 0 0) tokOutRev cntTmp2 _ rfl tB2 cD4
  rw [stepAux_pushTokList, stepAux_gotoStmt] at hDe0
  simp only [tB2, cD4, update_mkTok_outRev, mkTok_outRev, update_mkCnt_tmp2, mkCnt_tmp2,
    List.append_nil] at hDe0
  let pH1 := encUnary N ++ [Computability.Γ'.comma] ++ encUnary 0 ++ [Computability.Γ'.comma] ++
    encUnary 1 ++ [Computability.Γ'.comma]
  have hpH1_rev : [Computability.Γ'.comma, Computability.Γ'.comma,
      Computability.Γ'.bit true, Computability.Γ'.comma].reverse ++ encUnary N = pH1.reverse := by
    simp [pH1, encUnary, List.append_assoc]
  rw [hpH1_rev] at hDe0
  let tD1 := mkTok [] [] pH1.reverse esEnc []
  obtain ⟨hDe1a⟩ := evals_emit_to_tok_loop (.hdrEmit 1 0) (.hdrEmit 1 1) tokOutRev cntK
    (by decide) rfl tD1 cD0
  simp only [tD1, cD0, update_mkTok_outRev, mkTok_outRev, update_mkCnt_k, update_mkCnt_tmp1,
    mkCnt_k, mkCnt_tmp1, zero_add] at hDe1a
  let pH2a := pH1 ++ encUnary k
  have hpH2a_rev : encUnary k ++ pH1.reverse = pH2a.reverse := by
    simp [pH2a, encUnary_reverse]
  rw [hpH2a_rev] at hDe1a
  let tD2a := mkTok [] [] pH2a.reverse esEnc []
  let cD5 := mkCnt n' k0' m' 0 0 0 0 0 k 0
  obtain ⟨hDe1b⟩ := evals_restore_tmp1 (.hdrEmit 1 1) cntK _ (by decide) rfl tD2a cD5
  rw [stepAux_pushTokList, stepAux_gotoStmt] at hDe1b
  simp only [tD2a, cD5, update_mkTok_outRev, mkTok_outRev, update_mkCnt_k, update_mkCnt_tmp1,
    mkCnt_k, mkCnt_tmp1, zero_add] at hDe1b
  let pH2 := pH1 ++ encUnary k ++ [Computability.Γ'.comma]
  have hpH2_rev : [Computability.Γ'.comma].reverse ++ pH2a.reverse = pH2.reverse := by
    simp [pH2, pH2a, List.append_assoc]
  rw [hpH2_rev] at hDe1b
  let tD2 := mkTok [] [] pH2.reverse esEnc []
  obtain ⟨hD6⟩ := evals_addOp_eq 6 ⟨cntM, cntTmp2, 4, .addOp 7 0⟩ rfl tD2 cD0 rfl
  simp only [cD0, update_mkCnt_tmp2, mkCnt_tmp2, mkCnt_m, zero_add] at hD6
  let cD6 := mkCnt n' k0' m' k 0 0 0 0 0 (4 * m')
  obtain ⟨hD7⟩ := evals_addOp_eq 7 ⟨cntK0, cntTmp2, 1, .hdrEmit 2 0⟩ rfl tD2 cD6 rfl
  simp only [cD6, update_mkCnt_tmp2, mkCnt_tmp2, mkCnt_k0, one_mul] at hD7
  let cD7 := mkCnt n' k0' m' k 0 0 0 0 0 bud
  obtain ⟨hDe2⟩ := evals_drain_to_tok_loop (.hdrEmit 2 0) tokOutRev cntTmp2 _ rfl tD2 cD7
  rw [stepAux_pushTokList, stepAux_pushUnitN, stepAux_gotoStmt] at hDe2
  simp only [tD2, cD7, update_mkTok_outRev, mkTok_outRev, update_mkCnt_tmp2, update_mkCnt_cur,
    mkCnt_tmp2, mkCnt_cur, zero_add] at hDe2
  have hpHdr_rev : [Computability.Γ'.comma].reverse ++ (encUnary bud ++ pH2.reverse) =
      (cutHdrPref n' k0' m').reverse := by
    simp [cutHdrPref, pH2, pH1, encUnary_reverse, k, N, bud, List.append_assoc]
  rw [hpHdr_rev] at hDe2
  let tE0 := mkTok [] [] (cutHdrPref n' k0' m').reverse esEnc []
  let cD8 := mkCnt n' k0' m' k 2 0 0 0 0 0
  obtain ⟨hD8⟩ := evals_addOp_eq 8 ⟨cntN, cntCnt, 1, .vtxLoop⟩ rfl tE0 cD8 rfl
  simp only [cD8, update_mkCnt_cnt, mkCnt_cnt, mkCnt_n, zero_add, one_mul] at hD8
  have hD := evals_trans (evals_step hs_hdrStart) (evals_trans hD3 (evals_trans hD4
    (evals_trans hD5 (evals_trans hDe0 (evals_trans hDe1a (evals_trans hDe1b
      (evals_trans hD6 (evals_trans hD7 (evals_trans hDe2 hD8)))))))))
  exact ⟨evals_mono hD (by omega)⟩

lemma evals_phaseEF {I : CliqueInput} (hI : I.Valid) :
    let n' := I.numVerts + 4
    let k0' := I.k₀ + 4
    let m' := 4 * I.numVerts + 6 + I.edgeList.length
    let k := Nat.choose k0' 2
    let N := 2 + n' + 2 * k + 7 * m'
    Nonempty (StateTransition.EvalsToInTime tmStep
      (mkCfg (some .vtxLoop)
        (mkTok [] [] (cutHdrPref n' k0' m').reverse ((paddedEdges I).flatMap encodeCliqueEdge) [])
        (mkCnt n' k0' m' k 2 0 0 n' 0 0))
      (some (mkCfg none (mkTok [] (encodeCut (Φ I)) [] [] []) (mkCnt 0 0 0 0 0 0 0 0 0 0)))
      (n' * (2 * (2 + n') + 7) + 2 * k * (4 * (2 + n' + 2 * k) + 12) + m' * (50 * N + 81) +
        n' + k0' + m' + 3 * k + N + (encodeCut (Φ I)).length + 11)) := by
  intro n' k0' m' k N
  set es' := paddedEdges I
  let pHdr := cutHdrPref n' k0' m'
  let tE0 := mkTok [] [] pHdr.reverse (es'.flatMap encodeCliqueEdge) []
  let cE0 := mkCnt n' k0' m' k 2 0 0 n' 0 0
  obtain ⟨hEvtx⟩ := evals_vtxLoop n' 2 pHdr tE0 cE0 rfl rfl rfl rfl
  simp only [tE0, cE0, update_mkTok_outRev, update_mkCnt_cnt, update_mkCnt_cur] at hEvtx
  let pE1 := pHdr ++ (vtxTermEdgesAux 2 n').flatMap encodeCutEdge
  let tE1 := mkTok [] [] pE1.reverse (es'.flatMap encodeCliqueEdge) []
  let cE1 := mkCnt n' k0' m' k (2 + n') 0 0 0 0 0
  obtain ⟨hE9⟩ := evals_addOp_eq 9 ⟨cntK, cntCnt, 2, .baseLoop⟩ rfl tE1 cE1 rfl
  simp only [cE1, update_mkCnt_cnt, mkCnt_cnt, mkCnt_k, zero_add] at hE9
  let cE2 := mkCnt n' k0' m' k (2 + n') 0 0 (2 * k) 0 0
  obtain ⟨hEbase⟩ := evals_baseLoop (2 * k) (2 + n') pE1 tE1 cE2 rfl rfl rfl rfl
  simp only [tE1, cE2, update_mkTok_outRev, update_mkCnt_cnt, update_mkCnt_cur] at hEbase
  let pE2 := pE1 ++ (basePathEdgesAux (2 + n') (2 * k)).flatMap encodeCutEdge
  let tE2 := mkTok [] [] pE2.reverse (es'.flatMap encodeCliqueEdge) []
  let cE3 := mkCnt n' k0' m' k (2 + n' + 2 * k) 0 0 0 0 0
  have hes'_len : es'.length = m' := length_paddedEdges I
  have hes'_bound : ∀ uv ∈ es', uv.1 ≤ N ∧ uv.2 ≤ N := by
    intro uv huv
    simp only [es', paddedEdges, mem_pushCrossLoop, List.mem_append] at huv
    rcases huv with (huv | huv) | ⟨u, hu, huv⟩
    · simp only [k4InternalEdges, List.mem_cons, List.not_mem_nil, or_false] at huv
      rcases huv with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega
    · have h := hI.1 uv huv; omega
    · rcases huv with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have hcurB : 2 + n' + 2 * k + 7 * es'.length ≤ N := by rw [hes'_len]
  obtain ⟨hEgad⟩ := evals_gadgetLoop N es' (2 + n' + 2 * k) pE2 tE2 cE3
    hes'_bound hcurB rfl rfl rfl rfl rfl rfl
  simp only [tE2, cE3, update_mkTok_edges, update_mkTok_outRev, update_mkCnt_cur, hes'_len] at hEgad
  have hpFinal_eq : pE2 ++ (gadgetEdgesAux (2 + n' + 2 * k) es').flatMap encodeCutEdge =
      encodeCut (Φ I) := by
    simp only [pE2, pE1, pHdr, cutHdrPref, Φ, buildCut, padClique, encodeCut,
      List.flatMap_append, List.append_assoc, n', k0', m', k, es', hes'_len]
  rw [hpFinal_eq] at hEgad
  let tF0 := mkTok [] [] (encodeCut (Φ I)).reverse [] []
  let cF0 := mkCnt n' k0' m' k N 0 0 0 0 0
  obtain ⟨hFc2⟩ := evals_clearOp_eq 2 cntN (.clearOp 3) rfl tF0 cF0
  simp only [cF0, update_mkCnt_n, mkCnt_n] at hFc2
  let cF1 := mkCnt 0 k0' m' k N 0 0 0 0 0
  obtain ⟨hFc3⟩ := evals_clearOp_eq 3 cntK0 (.clearOp 4) rfl tF0 cF1
  simp only [cF1, update_mkCnt_k0, mkCnt_k0] at hFc3
  let cF2 := mkCnt 0 0 m' k N 0 0 0 0 0
  obtain ⟨hFc4⟩ := evals_clearOp_eq 4 cntM (.clearOp 5) rfl tF0 cF2
  simp only [cF2, update_mkCnt_m, mkCnt_m] at hFc4
  let cF3 := mkCnt 0 0 0 k N 0 0 0 0 0
  obtain ⟨hFc5⟩ := evals_clearOp_eq 5 cntK (.clearOp 6) rfl tF0 cF3
  simp only [cF3, update_mkCnt_k, mkCnt_k] at hFc5
  let cF4 := mkCnt 0 0 0 0 N 0 0 0 0 0
  obtain ⟨hFc6⟩ := evals_clearOp_eq 6 cntCur .flushOut rfl tF0 cF4
  simp only [cF4, update_mkCnt_cur, mkCnt_cur] at hFc6
  let cZero := mkCnt 0 0 0 0 0 0 0 0 0 0
  obtain ⟨hFlush⟩ := evals_rev_tok .flushOut tokOutRev tokOut (by decide)
    (Turing.TM2.Stmt.load (fun _ => none) Turing.TM2.Stmt.halt) rfl
    (encodeCut (Φ I)).reverse tF0 cZero rfl
  have hFlushTarget :
      Turing.TM2.stepAux (Turing.TM2.Stmt.load (fun _ => none) Turing.TM2.Stmt.halt) none
        (mkStk (Function.update (Function.update tF0 tokOutRev []) tokOut
          ((encodeCut (Φ I)).reverse.reverse ++ tF0 tokOut)) cZero) =
      mkCfg none (mkTok [] (encodeCut (Φ I)) [] [] []) cZero := by
    change mkCfg none _ cZero = _
    simp only [tF0, update_mkTok_outRev, update_mkTok_out, mkTok_out, List.reverse_reverse,
      List.append_nil]
  rw [hFlushTarget, List.length_reverse] at hFlush
  have hEF := evals_trans hEvtx (evals_trans hE9 (evals_trans hEbase (evals_trans hEgad
    (evals_trans hFc2 (evals_trans hFc3 (evals_trans hFc4
      (evals_trans hFc5 (evals_trans hFc6 hFlush))))))))
  exact ⟨evals_mono hEF (by omega)⟩

lemma mul_mul_assoc4 (a b x : ℕ) : (a * x) * (b * x) = (a * b) * (x * x) := by
  rw [Nat.mul_assoc, ← Nat.mul_assoc x, Nat.mul_comm x b, Nat.mul_assoc b, ← Nat.mul_assoc]

lemma mul_sq_eq (a b : ℕ) : (a * a) * (b * b) = (a * b) * (a * b) := by
  ring

lemma tm_encOut_bound (n k0 m : ℕ) :
    let n' := n + 4
    let k0' := k0 + 4
    let m' := 4 * n + 6 + m
    let k := Nat.choose k0' 2
    let N := 2 + n' + 2 * k + 7 * m'
    let bud := 4 * m' + k0'
    let K := (k0 + 4) * (k0 + 4) + 10
    let S := n + m + 1
    N + 0 + 1 + k + bud + 5 + (n' + 4 * k + 15 * m') * (2 * N + 6) ≤
      30000 * ((K * S) * (K * S)) := by
  intro n' k0' m' k N bud K S
  set KS := K * S
  have hS1 : 1 ≤ S := by omega
  have hK10 : 10 ≤ K := by omega
  have hK_KS : K ≤ KS := Nat.le_mul_of_pos_right K (by omega)
  have hS_KS : S ≤ KS := Nat.le_mul_of_pos_left S (by omega)
  have h1_KS : 1 ≤ KS := le_trans hS1 hS_KS
  have hKS_KS2 : KS ≤ KS * KS := Nat.le_mul_of_pos_right KS (by omega)
  have hk_K : k ≤ K := by
    dsimp [k, k0', K]; rw [Nat.choose_two_right]
    have : (k0 + 4) * (k0 + 4 - 1) ≤ (k0 + 4) * (k0 + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk0'_K : k0' ≤ K := by
    dsimp [k0', K]
    have : (k0 + 4) * 1 ≤ (k0 + 4) * (k0 + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hn'_KS : n' ≤ 5 * KS := by omega
  have hm'_KS : m' ≤ 10 * KS := by omega
  have hk_KS : k ≤ KS := le_trans hk_K hK_KS
  have hk0'_KS : k0' ≤ KS := le_trans hk0'_K hK_KS
  have hN_KS : N ≤ 80 * KS := by dsimp [N]; omega
  have hbud_KS : bud ≤ 41 * KS := by dsimp [bud]; omega
  have hel_KS : n' + 4 * k + 15 * m' ≤ 160 * KS := by omega
  have h2N_KS : 2 * N + 6 ≤ 166 * KS := by omega
  have hprod : (n' + 4 * k + 15 * m') * (2 * N + 6) ≤ 26560 * (KS * KS) := by
    have hc : 160 * 166 = 26560 := by norm_num
    have hr : 160 * KS * (166 * KS) = 26560 * (KS * KS) := by rw [mul_mul_assoc4, hc]
    exact (Nat.mul_le_mul hel_KS h2N_KS).trans_eq hr
  omega

lemma tm_total_steps_bound (n k0 m es0Len encOutLen : ℕ)
    (hes0 : es0Len ≤ 3 * ((n + m + 1) * (n + m + 1)))
    (henc : encOutLen ≤ 30000 * ((((k0 + 4) * (k0 + 4) + 10) * (n + m + 1)) *
      (((k0 + 4) * (k0 + 4) + 10) * (n + m + 1)))) :
    let n' := n + 4
    let k0' := k0 + 4
    let m' := 4 * n + 6 + m
    let k := Nat.choose k0' 2
    let N := 2 + n' + 2 * k + 7 * m'
    let bud := 4 * m' + k0'
    (n + k0 + 2 * es0Len + 4) +
      (n * (16 * n + 26) + 26 * n + 2 * k0' + 37) +
      (k0' * (2 * k0' + 3) + 1) +
      (N + bud + 4 * n' + 4 * k + 4 * m' + 2 * k0' + 22) +
      (n' * (2 * (2 + n') + 7) + 2 * k * (4 * (2 + n' + 2 * k) + 12) + m' * (50 * N + 81) +
        n' + k0' + m' + 3 * k + N + encOutLen + 11) ≤
      timeFactor k0 * (n + m + 1) ^ 2 := by
  intro n' k0' m' k N bud
  set K := (k0 + 4) * (k0 + 4) + 10
  set S := n + m + 1
  set KS := K * S
  have hS1 : 1 ≤ S := by omega
  have hK10 : 10 ≤ K := by omega
  have hK_KS : K ≤ KS := Nat.le_mul_of_pos_right K (by omega)
  have hS_KS : S ≤ KS := Nat.le_mul_of_pos_left S (by omega)
  have h1_KS : 1 ≤ KS := le_trans hS1 hS_KS
  have hKS_KS2 : KS ≤ KS * KS := Nat.le_mul_of_pos_right KS (by omega)
  have hSS_KS2 : S * S ≤ KS * KS := Nat.mul_le_mul hS_KS hS_KS
  have hKK_KS2 : K * K ≤ KS * KS := Nat.mul_le_mul hK_KS hK_KS
  have hk_K : k ≤ K := by
    dsimp [k, k0', K]; rw [Nat.choose_two_right]
    have : (k0 + 4) * (k0 + 4 - 1) ≤ (k0 + 4) * (k0 + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk0'_K : k0' ≤ K := by
    dsimp [k0', K]
    have : (k0 + 4) * 1 ≤ (k0 + 4) * (k0 + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have hk_KS : k ≤ KS := le_trans hk_K hK_KS
  have hk0'_KS : k0' ≤ KS := le_trans hk0'_K hK_KS
  have hn'_KS : n' ≤ 5 * KS := by omega
  have hm'_KS : m' ≤ 10 * KS := by omega
  have hN_KS : N ≤ 80 * KS := by dsimp [N]; omega
  have hbud_KS : bud ≤ 41 * KS := by dsimp [bud]; omega
  have ht1 : n * (16 * n + 26) ≤ 42 * (S * S) := by
    have hr : S * (42 * S) = 42 * (S * S) := by rw [← Nat.mul_assoc, Nat.mul_comm S 42, Nat.mul_assoc]
    exact (Nat.mul_le_mul (show n ≤ S by omega) (show 16 * n + 26 ≤ 42 * S by omega)).trans_eq hr
  have ht2 : k0' * (2 * k0' + 3) ≤ 5 * (K * K) := by
    have hr : K * (5 * K) = 5 * (K * K) := by rw [← Nat.mul_assoc, Nat.mul_comm K 5, Nat.mul_assoc]
    exact (Nat.mul_le_mul hk0'_K (show 2 * k0' + 3 ≤ 5 * K by omega)).trans_eq hr
  have ht3 : n' * (2 * (2 + n') + 7) ≤ 105 * (S * S) := by
    have hc : 5 * 21 = 105 := by norm_num
    have hr : 5 * S * (21 * S) = 105 * (S * S) := by rw [mul_mul_assoc4, hc]
    exact (Nat.mul_le_mul (show n' ≤ 5 * S by omega)
      (show 2 * (2 + n') + 7 ≤ 21 * S by omega)).trans_eq hr
  have ht4 : 2 * k * (4 * (2 + n' + 2 * k) + 12) ≤ 96 * (KS * KS) := by
    have hc : 2 * 48 = 96 := by norm_num
    have hr : 2 * KS * (48 * KS) = 96 * (KS * KS) := by rw [mul_mul_assoc4, hc]
    exact (Nat.mul_le_mul (show 2 * k ≤ 2 * KS by omega)
      (show 4 * (2 + n' + 2 * k) + 12 ≤ 48 * KS by omega)).trans_eq hr
  have ht5 : m' * (50 * N + 81) ≤ 41000 * (KS * KS) := by
    have hc : 10 * 4100 = 41000 := by norm_num
    have hr : 10 * KS * (4100 * KS) = 41000 * (KS * KS) := by rw [mul_mul_assoc4, hc]
    exact (Nat.mul_le_mul hm'_KS (show 50 * N + 81 ≤ 4100 * KS by omega)).trans_eq hr
  have htf : timeFactor k0 * S ^ 2 = 200000 * (KS * KS) := by
    change 200000 * (K * K) * S ^ 2 = 200000 * (KS * KS)
    rw [sq, Nat.mul_assoc, mul_sq_eq K S]
  rw [htf]
  omega

lemma tm_computes_phi {I : CliqueInput} (hI : I.Valid)
    (hPhiEdgeBound : ∀ e ∈ (Φ I).edges, e.1.1 < (Φ I).numVerts ∧ e.1.2 < (Φ I).numVerts ∧ e.2 ≤ 2) :
    Nonempty (Turing.TM2OutputsInTime reductionAux.tm
      (List.map reductionAux.inputAlphabet.invFun (encodeClique I))
      (Option.some (List.map reductionAux.outputAlphabet.invFun (encodeCut (Φ I))))
      (timeFactor I.k₀ * (I.numVerts + I.edgeList.length + 1) ^ 2)) := by
  have hmap_id : ∀ xs : List Computability.Γ',
      List.map reductionAux.inputAlphabet.invFun xs = xs := fun xs => List.map_id xs
  have hmap_id' : ∀ xs : List Computability.Γ',
      List.map reductionAux.outputAlphabet.invFun xs = xs := fun xs => List.map_id xs
  rw [hmap_id, hmap_id']
  change Nonempty (StateTransition.EvalsToInTime tmStep
    (Turing.initList reductionTM (encodeClique I))
    (some (Turing.haltList reductionTM (encodeCut (Φ I))))
    (timeFactor I.k₀ * (I.numVerts + I.edgeList.length + 1) ^ 2))
  rw [initList_eq_mkCfg, haltList_eq_mkCfg]
  obtain ⟨hA⟩ := evals_phaseA I
  obtain ⟨hB⟩ := evals_phaseB I
  obtain ⟨hC⟩ := evals_chooseLoop (I.k₀ + 4)
    (mkTok [] [] [] ((paddedEdges I).flatMap encodeCliqueEdge) [])
    (mkCnt (I.numVerts + 4) (I.k₀ + 4) (4 * I.numVerts + 6 + I.edgeList.length) 0 0 0 0 (I.k₀ + 4) 0 0)
    rfl rfl
  simp only [update_mkCnt_cnt, update_mkCnt_k, mkCnt_k, zero_add] at hC
  obtain ⟨hD⟩ := evals_phaseD (I.numVerts + 4) (I.k₀ + 4) (4 * I.numVerts + 6 + I.edgeList.length)
    ((paddedEdges I).flatMap encodeCliqueEdge)
  obtain ⟨hEF⟩ := evals_phaseEF hI
  have hAll := evals_trans hA (evals_trans hB (evals_trans hC (evals_trans hD hEF)))
  have hes0_len : (I.edgeList.flatMap encodeCliqueEdge).length ≤
      3 * ((I.numVerts + I.edgeList.length + 1) * (I.numVerts + I.edgeList.length + 1)) := by
    have h1 := length_flatMap_encodeCliqueEdge (fun uv huv => ⟨(hI.1 uv huv).1, (hI.1 uv huv).2.1⟩)
    set S := I.numVerts + I.edgeList.length + 1
    have h2 := Nat.mul_le_mul (show I.edgeList.length ≤ S by omega)
      (show 2 * I.numVerts + 3 ≤ 3 * S by omega)
    have hr : S * (3 * S) = 3 * (S * S) := by rw [← Nat.mul_assoc, Nat.mul_comm S 3, Nat.mul_assoc]
    exact h1.trans (h2.trans_eq hr)
  have hEncOut_len : (encodeCut (Φ I)).length ≤
      30000 * ((((I.k₀ + 4) * (I.k₀ + 4) + 10) * (I.numVerts + I.edgeList.length + 1)) *
        (((I.k₀ + 4) * (I.k₀ + 4) + 10) * (I.numVerts + I.edgeList.length + 1))) := by
    have h1 := length_encodeCut_le hPhiEdgeBound
    have hPhi_nv : (Φ I).numVerts =
        2 + (I.numVerts + 4) + 2 * Nat.choose (I.k₀ + 4) 2 + 7 * (4 * I.numVerts + 6 + I.edgeList.length) := by
      dsimp [Φ, buildCut, padClique]; rw [length_paddedEdges]
    have hPhi_el : (Φ I).edges.length =
        (I.numVerts + 4) + 4 * Nat.choose (I.k₀ + 4) 2 + 15 * (4 * I.numVerts + 6 + I.edgeList.length) := by
      dsimp [Φ, buildCut, padClique]
      rw [List.length_append, List.length_append, length_vtxTermEdgesAux,
        length_basePathEdgesAux, length_gadgetEdgesAux, length_paddedEdges]
      omega
    have hPhi_bud : (Φ I).budget = 4 * (4 * I.numVerts + 6 + I.edgeList.length) + (I.k₀ + 4) := by
      dsimp [Φ, buildCut, padClique]; rw [length_paddedEdges]
    have hPhi_s : (Φ I).s = 0 := rfl
    have hPhi_t : (Φ I).t = 1 := rfl
    have hPhi_k : (Φ I).k = Nat.choose (I.k₀ + 4) 2 := rfl
    rw [hPhi_nv, hPhi_el, hPhi_bud, hPhi_s, hPhi_t, hPhi_k] at h1
    exact h1.trans (tm_encOut_bound I.numVerts I.k₀ I.edgeList.length)
  have hbound := tm_total_steps_bound I.numVerts I.k₀ I.edgeList.length
    (I.edgeList.flatMap encodeCliqueEdge).length (encodeCut (Φ I)).length hes0_len hEncOut_len
  refine ⟨evals_mono hAll ?_⟩
  dsimp only at hbound
  omega


/-! ### Computability of parameter and time bounds -/

lemma computable_gk : Computable (fun k₀ : ℕ => (k₀ + 4) * (k₀ + 3) / 2) :=
  (Primrec.nat_div.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_add.comp Primrec.id (Primrec.const 4))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 3)))
    (Primrec.const 2)).to_comp

lemma computable_gM : Computable (fun _ : ℕ => (2 : ℕ)) :=
  (Primrec.const 2).to_comp

lemma computable_timeFactor : Computable timeFactor := by
  have hp1 : Primrec (fun k₀ : ℕ => k₀ + 4) :=
    Primrec.nat_add.comp Primrec.id (Primrec.const 4)
  have hp2 : Primrec (fun k₀ : ℕ => (k₀ + 4) * (k₀ + 4) + 10) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hp1) (Primrec.const 10)
  have hp3 : Primrec timeFactor :=
    Primrec.nat_mul.comp (Primrec.const 200000) (Primrec.nat_mul.comp hp2 hp2)
  exact hp3.to_comp

end DiscountedCutProof

theorem OMA.solution : type_of% @OMA.S_discounted_st_cut_bounded_cost_fpt.main := by
  refine ⟨fun k₀ => (k₀ + 4) * (k₀ + 3) / 2, fun _ => 2, DiscountedCutProof.timeFactor, 2,
    DiscountedCutProof.Φ, DiscountedCutProof.reductionAux,
    DiscountedCutProof.computable_gk, DiscountedCutProof.computable_gM,
    DiscountedCutProof.computable_timeFactor, by decide,
    DiscountedCutProof.tmΓ_finite, ?_⟩
  intro I hI
  have hphi := DiscountedCutProof.phi_properties hI
  refine ⟨hphi.1, hphi.2.1, hphi.2.2.1, hphi.2.2.2, ?_⟩
  have hEdgeBound : ∀ e ∈ (DiscountedCutProof.Φ I).edges,
      e.1.1 < (DiscountedCutProof.Φ I).numVerts ∧
      e.1.2 < (DiscountedCutProof.Φ I).numVerts ∧
      e.2 ≤ 2 := by
    intro e he
    have hv := hphi.1.2.2.2.2.1 e he
    have hc := DiscountedCutProof.buildCut_edge_costs (DiscountedCutProof.padClique_valid hI) e he
    refine ⟨hv.1, hv.2.1, ?_⟩
    rcases hc with h | h <;> omega
  exact DiscountedCutProof.tm_computes_phi hI hEdgeBound
