-- Credit: @longvvy
import OMAReductions.R_graham_haggkvist_conjecture_R1_H2_R2

/-!
# Unconditional `m = 4` Non-Star Graham–Häggkvist Decomposition (`graham-haggkvist-conjecture.R1.H2.R2.H1`)

We prove unconditionally that every finite `8`-regular simple graph `G` decomposes into edge-disjoint
copies of any non-star tree `T` on `Fin 5` (`m = 4` edges):
1. **Non-Star `Fin 5` Tree Classification**: Every non-star tree on `Fin 5` is isomorphic either to
   the fork/chair tree `TFork` (`(0,1), (0,2), (0,3), (3,4)`) or to the length-4 path `P5`
   (`(0,1), (1,2), (2,3), (3,4)`).
2. **Fork Decomposition**: Using an Eulerian orientation `D` (`out-deg = in-deg = 4`) and Hall
   `1`-factorization into four bijections `σ₀, σ₁, σ₂, σ₃ : V ≃ V`, a greedy choice of one pendant
   neighbor `e_u ∈ {σ₁ u, σ₂ u, σ₃ u}` around each `σ₀`-orbit ensuring `e_{σ₀ v} ∉ {σ₁ v, σ₂ v, σ₃ v} \ {e_v}`
   yields `|V|` edge-disjoint simple copies of `TFork` partitioning `E(G)`.
3. **Path `P5` Decomposition (Botler–Talon, arXiv:1607.01456)**: Splitting `G` into two `4`-factors
   `F` and `H = G \ E(F)` with a balanced `P_2`-decomposition `D` of `F`, we construct a good
   Eulerian orientation `O` of `H` via multigraph gadget reduction (handling trapped `P_2`s,
   trapped triangles, `4`-cycles with `0, 1, 2` chords, and maximal chains of quasi-trapped
   triangles), obtain a cycle-free exceptional `(D, O)`-extension decomposition, and eliminate
   remaining exceptional pairs via `3`-element complete-decomposition edge switches.
-/

namespace GrahamHaggkvistM4

open scoped BigOperators
open OMA.S_graham_haggkvist_conjecture
open OMA.R_graham_haggkvist_conjecture_R1
open OMA.R_graham_haggkvist_conjecture_R1_H2_R2

noncomputable section

/- ## Module 1: Part1_TreesAndFork.lean -/

/- ### Isomorphism Transfer for `HasTDecomposition` -/

lemma hasTDecomposition_of_iso {m : ℕ} {V : Type}
    {T₁ T₂ : SimpleGraph (Fin (m + 1))} (e : T₁ ≃g T₂) {G : SimpleGraph V}
    (h : HasTDecomposition T₂ G) : HasTDecomposition T₁ G := by
  obtain ⟨k, φ, hinj, hcov⟩ := h
  refine ⟨k, fun i => (φ i).comp e.toHom, fun i => (hinj i).comp e.injective, fun ed hed => ?_⟩
  obtain ⟨⟨i₀, f₀⟩, ⟨hf₀_mem, hf₀_eq⟩, huniq⟩ := hcov ed hed
  refine ⟨⟨i₀, Sym2.map e.symm f₀⟩, ⟨?_, ?_⟩, ?_⟩
  · induction f₀ using Sym2.ind with
    | _ x y => exact (e.symm.map_rel_iff).mpr hf₀_mem
  · rw [← hf₀_eq]
    induction f₀ using Sym2.ind with
    | _ x y => simp
  · rintro ⟨i, f⟩ ⟨hf_mem, hf_eq⟩
    have hmap_mem : Sym2.map e f ∈ T₂.edgeSet := by
      induction f using Sym2.ind with
      | _ x y => exact (e.map_rel_iff).mpr hf_mem
    have hmap_eq : Sym2.map ⇑(φ i) (Sym2.map e f) = ed := by
      rw [← hf_eq]
      induction f using Sym2.ind with
      | _ x y => rfl
    have heq := huniq ⟨i, Sym2.map e f⟩ ⟨hmap_mem, hmap_eq⟩
    have hi : i = i₀ := congrArg Prod.fst heq
    have hf : Sym2.map e f = f₀ := congrArg Prod.snd heq
    refine Prod.ext hi ?_
    rw [← hf]
    induction f using Sym2.ind with
    | _ x y => simp

/- ### Canonical 4-Edge Non-Star Trees on `Fin 5`: `TFork` and `P5` -/

def TFork : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
             (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
             (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨
             (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i h; fin_cases i <;> simp at h⟩

def P5 : SimpleGraph (Fin 5) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨
             (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
             (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨
             (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3)
  symm := ⟨by intro i j h; tauto⟩
  loopless := ⟨by intro i h; fin_cases i <;> simp at h⟩

lemma TFork_edgeSet_iff (e : Sym2 (Fin 5)) :
    e ∈ TFork.edgeSet ↔
      e = s((0 : Fin 5), 1) ∨ e = s((0 : Fin 5), 2) ∨
      e = s((0 : Fin 5), 3) ∨ e = s((3 : Fin 5), 4) := by
  induction e using Sym2.ind with
  | _ i j =>
    change TFork.Adj i j ↔ _
    fin_cases i <;> fin_cases j <;> simp [TFork]

lemma P5_edgeSet_iff (e : Sym2 (Fin 5)) :
    e ∈ P5.edgeSet ↔
      e = s((0 : Fin 5), 1) ∨ e = s((1 : Fin 5), 2) ∨
      e = s((2 : Fin 5), 3) ∨ e = s((3 : Fin 5), 4) := by
  induction e using Sym2.ind with
  | _ i j =>
    change P5.Adj i j ↔ _
    fin_cases i <;> fin_cases j <;> simp [P5]

lemma TFork_card_edgeFinset [DecidableRel TFork.Adj] : TFork.edgeFinset.card = 4 := by
  have heq : TFork.edgeFinset =
      {s((0 : Fin 5), 1), s((0 : Fin 5), 2), s((0 : Fin 5), 3), s((3 : Fin 5), 4)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, TFork_edgeSet_iff]
    simp
  rw [heq]
  decide

lemma P5_card_edgeFinset [DecidableRel P5.Adj] : P5.edgeFinset.card = 4 := by
  have heq : P5.edgeFinset =
      {s((0 : Fin 5), 1), s((1 : Fin 5), 2), s((2 : Fin 5), 3), s((3 : Fin 5), 4)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, P5_edgeSet_iff]
    simp
  rw [heq]
  decide

lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  induction x using Sym2.ind with
  | _ a b =>
    induction y using Sym2.ind with
    | _ c d =>
      change s(f a, f b) = s(f c, f d) at h
      rw [Sym2.eq_iff] at h ⊢
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hf h1, hf h2⟩
      · exact Or.inr ⟨hf h1, hf h2⟩

lemma fin5_injective_of_ne {α : Type*} {f : Fin 5 → α}
    (h01 : f 0 ≠ f 1) (h02 : f 0 ≠ f 2) (h03 : f 0 ≠ f 3) (h04 : f 0 ≠ f 4)
    (h12 : f 1 ≠ f 2) (h13 : f 1 ≠ f 3) (h14 : f 1 ≠ f 4)
    (h23 : f 2 ≠ f 3) (h24 : f 2 ≠ f 4) (h34 : f 3 ≠ f 4) :
    Function.Injective f := by
  intro i j
  fin_cases i <;> fin_cases j <;> intro hij
  · rfl
  · exact absurd hij h01
  · exact absurd hij h02
  · exact absurd hij h03
  · exact absurd hij h04
  · exact absurd hij h01.symm
  · rfl
  · exact absurd hij h12
  · exact absurd hij h13
  · exact absurd hij h14
  · exact absurd hij h02.symm
  · exact absurd hij h12.symm
  · rfl
  · exact absurd hij h23
  · exact absurd hij h24
  · exact absurd hij h03.symm
  · exact absurd hij h13.symm
  · exact absurd hij h23.symm
  · rfl
  · exact absurd hij h34
  · exact absurd hij h04.symm
  · exact absurd hij h14.symm
  · exact absurd hij h24.symm
  · exact absurd hij h34.symm
  · rfl

lemma iso_of_four_edges (T T₀ : SimpleGraph (Fin 5))
    [DecidableRel T.Adj] [DecidableRel T₀.Adj]
    (hcardT : T.edgeFinset.card = 4) (hcardT₀ : T₀.edgeFinset.card = 4)
    (e : Fin 5 ≃ Fin 5)
    (hsub : ∀ i j : Fin 5, T₀.Adj i j → T.Adj (e i) (e j)) :
    Nonempty (T ≃g T₀) := by
  have himg_sub : T₀.edgeFinset.image (Sym2.map ⇑e) ⊆ T.edgeFinset := by
    intro ed hed
    obtain ⟨f, hf_mem, rfl⟩ := Finset.mem_image.mp hed
    induction f using Sym2.ind with
    | _ i j =>
      rw [SimpleGraph.mem_edgeFinset] at hf_mem ⊢
      exact hsub i j hf_mem
  have himg_card : (T₀.edgeFinset.image (Sym2.map ⇑e)).card = 4 := by
    rw [Finset.card_image_of_injective _ (sym2_map_injective e.injective), hcardT₀]
  have himg_eq : T₀.edgeFinset.image (Sym2.map ⇑e) = T.edgeFinset :=
    Finset.eq_of_subset_of_card_le himg_sub (by omega)
  have hiff : ∀ {i j : Fin 5}, T.Adj (e i) (e j) ↔ T₀.Adj i j := by
    intro i j
    constructor
    · intro hadj
      have hmem : s(e i, e j) ∈ T.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
      rw [← himg_eq, Finset.mem_image] at hmem
      obtain ⟨f, hf_mem, hf_eq⟩ := hmem
      have hfeq : f = s(i, j) := sym2_map_injective e.injective hf_eq
      rw [hfeq] at hf_mem
      exact (SimpleGraph.mem_edgeFinset).mp hf_mem
    · exact hsub i j
  exact ⟨(RelIso.mk e hiff).symm⟩

lemma non_star_tree_fin5_iso (T : SimpleGraph (Fin 5)) (hT : T.IsTree)
    (hns : ¬ ∃ c : Fin 5, ∀ x : Fin 5, x ≠ c → T.Adj c x) :
    Nonempty (T ≃g TFork) ∨ Nonempty (T ≃g P5) := by
  classical
  have hcardE : T.edgeFinset.card = 4 := by
    have h := hT.card_edgeFinset
    simp only [Fintype.card_fin] at h
    omega
  have hsum : ∑ v : Fin 5, T.degree v = 8 := by
    rw [SimpleGraph.sum_degrees_eq_twice_card_edges, hcardE]
  have hdeg_pos : ∀ v : Fin 5, 1 ≤ T.degree v := by
    intro v
    have hne : ∃ w : Fin 5, w ≠ v := by
      by_cases hv : v = 0
      · exact ⟨1, by subst hv; decide⟩
      · exact ⟨0, Ne.symm hv⟩
    obtain ⟨w, hw⟩ := hne
    obtain ⟨p⟩ := hT.connected.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ huv _ =>
      exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset T v u).mpr huv⟩
  have hdeg_le3 : ∀ v : Fin 5, T.degree v ≤ 3 := by
    intro v
    by_contra hgt
    have hsub : T.neighborFinset v ⊆ Finset.univ.erase v := by
      intro w hw
      rw [Finset.mem_erase]
      exact ⟨(T.ne_of_adj ((SimpleGraph.mem_neighborFinset T v w).mp hw)).symm, Finset.mem_univ w⟩
    have hcard_er : (Finset.univ.erase v : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
    have heq : T.neighborFinset v = Finset.univ.erase v :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hcard_er]; omega)
    apply hns
    refine ⟨v, fun x hx => ?_⟩
    have hx_mem : x ∈ T.neighborFinset v := by
      rw [heq, Finset.mem_erase]; exact ⟨hx, Finset.mem_univ x⟩
    exact (SimpleGraph.mem_neighborFinset T v x).mp hx_mem
  have hclosed_univ : ∀ (A : Finset (Fin 5)), (∀ x ∈ A, ∀ y, T.Adj x y → y ∈ A) →
      A.Nonempty → A = Finset.univ := by
    intro A hcl ⟨a, ha⟩
    ext b
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨p⟩ := hT.connected.preconnected a b
    induction p with
    | nil => exact ha
    | @cons x y z hxy _ ih => exact ih (hcl x ha y hxy)
  by_cases hex3 : ∃ c : Fin 5, T.degree c = 3
  · left
    obtain ⟨c, hc_deg⟩ := hex3
    have hc_card : (T.neighborFinset c).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hc_deg
    obtain ⟨a, b, d, hab, had, hbd, hnb_c⟩ := Finset.card_eq_three.mp hc_card
    have hca : T.Adj c a := (SimpleGraph.mem_neighborFinset T c a).mp (by rw [hnb_c]; simp)
    have hcb : T.Adj c b := (SimpleGraph.mem_neighborFinset T c b).mp (by rw [hnb_c]; simp)
    have hcd : T.Adj c d := (SimpleGraph.mem_neighborFinset T c d).mp (by rw [hnb_c]; simp)
    have hca_ne : c ≠ a := T.ne_of_adj hca
    have hcb_ne : c ≠ b := T.ne_of_adj hcb
    have hcd_ne : c ≠ d := T.ne_of_adj hcd
    let S4 : Finset (Fin 5) := {c, a, b, d}
    have hS4_card : S4.card = 4 := by
      dsimp [S4]
      rw [Finset.card_insert_of_notMem (by simp [hca_ne, hcb_ne, hcd_ne]),
          Finset.card_insert_of_notMem (by simp [hab, had]),
          Finset.card_insert_of_notMem (by simp [hbd]),
          Finset.card_singleton]
    have hcompl_card : (Finset.univ \ S4 : Finset (Fin 5)).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hS4_card]
    obtain ⟨u, hu_set⟩ := Finset.card_eq_one.mp hcompl_card
    have hu_not_S4 : u ∉ S4 := by
      have hm : u ∈ Finset.univ \ S4 := by rw [hu_set]; simp
      exact (Finset.mem_sdiff.mp hm).2
    have huc_ne : u ≠ c := fun h => hu_not_S4 (by subst h; simp [S4])
    have hua_ne : u ≠ a := fun h => hu_not_S4 (by subst h; simp [S4])
    have hub_ne : u ≠ b := fun h => hu_not_S4 (by subst h; simp [S4])
    have hud_ne : u ≠ d := fun h => hu_not_S4 (by subst h; simp [S4])
    obtain ⟨w, hw_nb⟩ := Finset.card_pos.mp (hdeg_pos u)
    have huw : T.Adj u w := (SimpleGraph.mem_neighborFinset T u w).mp hw_nb
    have hwu_ne : w ≠ u := (T.ne_of_adj huw).symm
    have hw_in_S4 : w ∈ S4 := by
      by_contra hnot
      have hmem : w ∈ Finset.univ \ S4 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hnot⟩
      rw [hu_set, Finset.mem_singleton] at hmem
      exact hwu_ne hmem
    have hwc_ne : w ≠ c := by
      intro hwc
      subst hwc
      have hu_nb : u ∈ T.neighborFinset w := (SimpleGraph.mem_neighborFinset T w u).mpr huw.symm
      rw [hnb_c] at hu_nb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_nb
      rcases hu_nb with rfl | rfl | rfl
      · exact hua_ne rfl
      · exact hub_ne rfl
      · exact hud_ne rfl
    have hw_abd : w = a ∨ w = b ∨ w = d := by
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hw_in_S4
      rcases hw_in_S4 with rfl | rfl | rfl | rfl
      · exact absurd rfl hwc_ne
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    -- Reorder `(a, b, d)` to `(x1, x2, x3)` with `x3 = w` so `T.Adj x3 u`
    have hex_ord : ∃ x1 x2 x3 : Fin 5,
        ({x1, x2, x3} : Finset (Fin 5)) = {a, b, d} ∧
        x1 ≠ x2 ∧ x1 ≠ x3 ∧ x2 ≠ x3 ∧ T.Adj c x1 ∧ T.Adj c x2 ∧ T.Adj c x3 ∧ T.Adj x3 u := by
      rcases hw_abd with rfl | rfl | rfl
      · refine ⟨b, d, w, ?_, hbd, hab.symm, had.symm, hcb, hcd, hca, huw.symm⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      · refine ⟨a, d, w, ?_, had, hab, hbd.symm, hca, hcd, hcb, huw.symm⟩
        ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
      · refine ⟨a, b, w, rfl, hab, had, hbd, hca, hcb, hcd, huw.symm⟩
    obtain ⟨x1, x2, x3, hset_eq, h12, h13, h23, hc1, hc2, hc3, h3u⟩ := hex_ord
    have hc1_ne : c ≠ x1 := T.ne_of_adj hc1
    have hc2_ne : c ≠ x2 := T.ne_of_adj hc2
    have hc3_ne : c ≠ x3 := T.ne_of_adj hc3
    have hu1_ne : u ≠ x1 := fun h => by
      have : x1 ∈ ({a, b, d} : Finset (Fin 5)) := by rw [← hset_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h' <;> [exact hua_ne (h.trans h'); exact hub_ne (h.trans h'); exact hud_ne (h.trans h')]
    have hu2_ne : u ≠ x2 := fun h => by
      have : x2 ∈ ({a, b, d} : Finset (Fin 5)) := by rw [← hset_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h' <;> [exact hua_ne (h.trans h'); exact hub_ne (h.trans h'); exact hud_ne (h.trans h')]
    have hu3_ne : u ≠ x3 := (T.ne_of_adj h3u).symm
    let f : Fin 5 → Fin 5
      | 0 => c
      | 1 => x1
      | 2 => x2
      | 3 => x3
      | 4 => u
    have hf_inj : Function.Injective f :=
      fin5_injective_of_ne hc1_ne hc2_ne hc3_ne huc_ne.symm h12 h13 hu1_ne.symm h23 hu2_ne.symm hu3_ne.symm
    let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine iso_of_four_edges T TFork hcardE TFork_card_edgeFinset e ?_
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [e, Equiv.ofBijective_apply, f]
    · exact hc1
    · exact hc1.symm
    · exact hc2
    · exact hc2.symm
    · exact hc3
    · exact hc3.symm
    · exact h3u
    · exact h3u.symm
  · right
    have hex3' : ∀ v : Fin 5, T.degree v ≠ 3 := fun v h => hex3 ⟨v, h⟩
    have hdeg_le2 : ∀ v : Fin 5, T.degree v ≤ 2 := fun v => by
      have := hdeg_le3 v; have := hex3' v; omega
    have hex_deg1 : ∃ v : Fin 5, T.degree v = 1 := by
      by_contra hall
      have hall' : ∀ v : Fin 5, T.degree v ≠ 1 := fun v h => hall ⟨v, h⟩
      have hge2 : ∀ v : Fin 5, T.degree v = 2 := fun v => by
        have := hdeg_pos v; have := hdeg_le2 v; have := hall' v; omega
      have h10 : ∑ v : Fin 5, T.degree v = 10 := by
        rw [Finset.sum_congr rfl (fun v _ => hge2 v)]; decide
      omega
    obtain ⟨v0, hv0_deg⟩ := hex_deg1
    have hv0_card : (T.neighborFinset v0).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hv0_deg
    obtain ⟨v1, hv0_nb⟩ := Finset.card_eq_one.mp hv0_card
    have h01 : T.Adj v0 v1 := (SimpleGraph.mem_neighborFinset T v0 v1).mp (by rw [hv0_nb]; simp)
    have hv0_adj : ∀ y, T.Adj v0 y ↔ y = v1 := fun y => by
      rw [← SimpleGraph.mem_neighborFinset, hv0_nb, Finset.mem_singleton]
    have h01_ne : v0 ≠ v1 := T.ne_of_adj h01
    -- Helper: if a non-empty subset `A` of card `< 5` has all neighbors inside `A`, contradiction
    have hnot_closed : ∀ (A : Finset (Fin 5)), A.Nonempty → A.card < 5 →
        ¬ (∀ x ∈ A, ∀ y, T.Adj x y → y ∈ A) := by
      intro A hne hlt hcl
      have huniv := hclosed_univ A hcl hne
      rw [huniv, Finset.card_fin] at hlt
      omega
    have hv1_deg : T.degree v1 = 2 := by
      have h1 := hdeg_pos v1; have h2 := hdeg_le2 v1
      by_contra hne
      have hd1 : T.degree v1 = 1 := by omega
      have hv1_nb : T.neighborFinset v1 = {v0} := by
        have hc1 : (T.neighborFinset v1).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd1
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
        have hm : v0 ∈ T.neighborFinset v1 := (SimpleGraph.mem_neighborFinset T v1 v0).mpr h01.symm
        rw [hz, Finset.mem_singleton] at hm
        rw [hz, hm]
      refine hnot_closed {v0, v1} ⟨v0, by simp⟩ ?_ ?_
      · calc ({v0, v1} : Finset (Fin 5)).card ≤ ({v1} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
          _ = 2 := by simp
          _ < 5 := by omega
      · intro x hx y hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hx | hx
        · rw [hx] at hxy; exact Or.inr ((hv0_adj y).mp hxy)
        · rw [hx] at hxy
          have hy : y ∈ T.neighborFinset v1 := (SimpleGraph.mem_neighborFinset T v1 y).mpr hxy
          rw [hv1_nb, Finset.mem_singleton] at hy
          exact Or.inl hy
    obtain ⟨v2, hv2_mem, h20_ne⟩ := Finset.exists_mem_ne
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv1_deg]; omega : 1 < (T.neighborFinset v1).card) v0
    have h12 : T.Adj v1 v2 := (SimpleGraph.mem_neighborFinset T v1 v2).mp hv2_mem
    have h12_ne : v1 ≠ v2 := T.ne_of_adj h12
    have hv1_nb : T.neighborFinset v1 = {v0, v2} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv1_deg, Finset.card_pair h20_ne.symm])
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw
      · rw [hw]; exact (SimpleGraph.mem_neighborFinset T v1 v0).mpr h01.symm
      · rw [hw]; exact hv2_mem
    have hv1_adj : ∀ y, T.Adj v1 y ↔ y = v0 ∨ y = v2 := fun y => by
      rw [← SimpleGraph.mem_neighborFinset, hv1_nb, Finset.mem_insert, Finset.mem_singleton]
    have hv2_deg : T.degree v2 = 2 := by
      have h1 := hdeg_pos v2; have h2 := hdeg_le2 v2
      by_contra hne
      have hd1 : T.degree v2 = 1 := by omega
      have hv2_nb : T.neighborFinset v2 = {v1} := by
        have hc1 : (T.neighborFinset v2).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd1
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
        have hm : v1 ∈ T.neighborFinset v2 := (SimpleGraph.mem_neighborFinset T v2 v1).mpr h12.symm
        rw [hz, Finset.mem_singleton] at hm
        rw [hz, hm]
      refine hnot_closed {v0, v1, v2} ⟨v0, by simp⟩ ?_ ?_
      · calc ({v0, v1, v2} : Finset (Fin 5)).card ≤ ({v1, v2} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({v2} : Finset (Fin 5)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 3 := by simp
          _ < 5 := by omega
      · intro x hx y hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hx | hx | hx
        · rw [hx] at hxy; exact Or.inr (Or.inl ((hv0_adj y).mp hxy))
        · rw [hx] at hxy
          rcases (hv1_adj y).mp hxy with hy | hy
          · exact Or.inl hy
          · exact Or.inr (Or.inr hy)
        · rw [hx] at hxy
          have hy : y ∈ T.neighborFinset v2 := (SimpleGraph.mem_neighborFinset T v2 y).mpr hxy
          rw [hv2_nb, Finset.mem_singleton] at hy
          exact Or.inr (Or.inl hy)
    obtain ⟨v3, hv3_mem, h31_ne⟩ := Finset.exists_mem_ne
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv2_deg]; omega : 1 < (T.neighborFinset v2).card) v1
    have h23 : T.Adj v2 v3 := (SimpleGraph.mem_neighborFinset T v2 v3).mp hv3_mem
    have h23_ne : v2 ≠ v3 := T.ne_of_adj h23
    have h30_ne : v3 ≠ v0 := fun h => by
      subst h
      exact h12_ne ((hv0_adj v2).mp h23.symm).symm
    have hv2_nb : T.neighborFinset v2 = {v1, v3} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv2_deg, Finset.card_pair h31_ne.symm])
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hw | hw
      · rw [hw]; exact (SimpleGraph.mem_neighborFinset T v2 v1).mpr h12.symm
      · rw [hw]; exact hv3_mem
    have hv2_adj : ∀ y, T.Adj v2 y ↔ y = v1 ∨ y = v3 := fun y => by
      rw [← SimpleGraph.mem_neighborFinset, hv2_nb, Finset.mem_insert, Finset.mem_singleton]
    have hv3_deg : T.degree v3 = 2 := by
      have h1 := hdeg_pos v3; have h2 := hdeg_le2 v3
      by_contra hne
      have hd1 : T.degree v3 = 1 := by omega
      have hv3_nb : T.neighborFinset v3 = {v2} := by
        have hc1 : (T.neighborFinset v3).card = 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hd1
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hc1
        have hm : v2 ∈ T.neighborFinset v3 := (SimpleGraph.mem_neighborFinset T v3 v2).mpr h23.symm
        rw [hz, Finset.mem_singleton] at hm
        rw [hz, hm]
      refine hnot_closed {v0, v1, v2, v3} ⟨v0, by simp⟩ ?_ ?_
      · calc ({v0, v1, v2, v3} : Finset (Fin 5)).card ≤ ({v1, v2, v3} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({v2, v3} : Finset (Fin 5)).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ ≤ ({v3} : Finset (Fin 5)).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
          _ = 4 := by simp
          _ < 5 := by omega
      · intro x hx y hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hx | hx | hx | hx
        · rw [hx] at hxy; exact Or.inr (Or.inl ((hv0_adj y).mp hxy))
        · rw [hx] at hxy
          rcases (hv1_adj y).mp hxy with hy | hy
          · exact Or.inl hy
          · exact Or.inr (Or.inr (Or.inl hy))
        · rw [hx] at hxy
          rcases (hv2_adj y).mp hxy with hy | hy
          · exact Or.inr (Or.inl hy)
          · exact Or.inr (Or.inr (Or.inr hy))
        · rw [hx] at hxy
          have hy : y ∈ T.neighborFinset v3 := (SimpleGraph.mem_neighborFinset T v3 y).mpr hxy
          rw [hv3_nb, Finset.mem_singleton] at hy
          exact Or.inr (Or.inr (Or.inl hy))
    obtain ⟨v4, hv4_mem, h42_ne⟩ := Finset.exists_mem_ne
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hv3_deg]; omega : 1 < (T.neighborFinset v3).card) v2
    have h34 : T.Adj v3 v4 := (SimpleGraph.mem_neighborFinset T v3 v4).mp hv4_mem
    have h34_ne : v3 ≠ v4 := T.ne_of_adj h34
    have h40_ne : v4 ≠ v0 := fun h => by
      subst h
      exact h31_ne ((hv0_adj v3).mp h34.symm)
    have h41_ne : v4 ≠ v1 := fun h => by
      subst h
      rcases (hv1_adj v3).mp h34.symm with h1 | h2
      · exact h30_ne h1
      · exact h23_ne h2.symm
    let f : Fin 5 → Fin 5
      | 0 => v0
      | 1 => v1
      | 2 => v2
      | 3 => v3
      | 4 => v4
    have hf_inj : Function.Injective f :=
      fin5_injective_of_ne h01_ne h20_ne.symm h30_ne.symm h40_ne.symm h12_ne h31_ne.symm h41_ne.symm h23_ne h42_ne.symm h34_ne
    let e : Fin 5 ≃ Fin 5 := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine iso_of_four_edges T P5 hcardE P5_card_edgeFinset e ?_
    intro i j hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [e, Equiv.ofBijective_apply, f]
    · exact h01
    · exact h01.symm
    · exact h12
    · exact h12.symm
    · exact h23
    · exact h23.symm
    · exact h34
    · exact h34.symm

/- ### Simple Graph & Indexed Multigraph Eulerian Orientations + Hall 1-Factorization -/

lemma exists_cycle_of_even_deg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (heven : ∀ v : V, Even (G.degree v))
    (hne : G.edgeFinset.Nonempty) :
    ∃ (k : ℕ) (hk : 3 ≤ k) (c : Fin k → V),
      Function.Injective c ∧
      ∀ i : Fin k, G.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  classical
  let P : ℕ → Prop := fun len =>
    ∃ L : List V, L.length = len ∧ L.Nodup ∧ L.IsChain G.Adj
  have hP2 : P 2 := by
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := (SimpleGraph.mem_edgeFinset).mp he
      have hne_uv : u ≠ v := G.ne_of_adj huv
      exact ⟨[u, v], rfl, by simp [hne_uv], by simp [huv]⟩
  have hP_bdd : ∀ len, P len → len ≤ Fintype.card V := by
    rintro len ⟨L, rfl, hnd, _⟩
    simpa using hnd.length_le_card
  let S : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hS_ne : S.Nonempty :=
    ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hP_bdd 2 hP2; omega), hP2⟩⟩
  let M := S.max' hS_ne
  have hPM : P M := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have h2_le_M : 2 ≤ M :=
    Finset.le_max' S 2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hP_bdd 2 hP2; omega), hP2⟩)
  have hM_max : ∀ len, P len → len ≤ M := fun len hPlen =>
    Finset.le_max' S len
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd len hPlen)), hPlen⟩)
  rcases hPM with ⟨L, hLlen, hLnd, hLch⟩
  match hL : L with
  | [] => simp at hLlen; omega
  | [x] => simp at hLlen; omega
  | x :: y :: rest =>
    subst hL
    have hxy : G.Adj x y := by
      cases hLch with
      | cons_cons h _ => exact h
    have hy_mem : y ∈ G.neighborFinset x := (SimpleGraph.mem_neighborFinset G x y).mpr hxy
    have hdeg_pos : 0 < G.degree x := Finset.card_pos.mpr ⟨y, hy_mem⟩
    have hdeg_ge2 : 2 ≤ G.degree x := by rcases heven x with ⟨t, ht⟩; omega
    obtain ⟨z, hz_nb, hzy⟩ := Finset.exists_mem_ne
      (by rw [SimpleGraph.card_neighborFinset_eq_degree]; omega : 1 < (G.neighborFinset x).card) y
    have hxz : G.Adj x z := (SimpleGraph.mem_neighborFinset G x z).mp hz_nb
    have hzx : G.Adj z x := hxz.symm
    have hz_mem_L : z ∈ x :: y :: rest := by
      by_contra hz_not
      have hP' : P (M + 1) :=
        ⟨z :: x :: y :: rest, by simp [hLlen], List.nodup_cons.mpr ⟨hz_not, hLnd⟩,
         List.IsChain.cons_cons hzx hLch⟩
      have := hM_max (M + 1) hP'
      omega
    have hzx_ne : z ≠ x := G.ne_of_adj hzx
    have hz_idx_lt : (x :: y :: rest).idxOf z < (x :: y :: rest).length :=
      List.idxOf_lt_length_of_mem hz_mem_L
    set idx := (x :: y :: rest).idxOf z
    have hidx_get : (x :: y :: rest)[idx]'hz_idx_lt = z := List.getElem_idxOf hz_idx_lt
    have hidx_ne0 : idx ≠ 0 := by
      intro h0
      have h : (x :: y :: rest)[0] = z := by simpa [h0] using hidx_get
      exact hzx_ne h.symm
    have hidx_ne1 : idx ≠ 1 := by
      intro h1
      have h : (x :: y :: rest)[1] = z := by simpa [h1] using hidx_get
      exact hzy h.symm
    let k := idx + 1
    have hk3 : 3 ≤ k := by omega
    refine ⟨k, hk3, fun i => (x :: y :: rest)[i.1]'(by omega), ?_, ?_⟩
    · intro i j hij
      have hnodup_get := List.nodup_iff_injective_getElem.mp hLnd
      have hij' : (x :: y :: rest)[(⟨i.1, by omega⟩ : Fin (x :: y :: rest).length).1] =
          (x :: y :: rest)[(⟨j.1, by omega⟩ : Fin (x :: y :: rest).length).1] := hij
      exact Fin.ext (by simpa using congrArg Fin.val (hnodup_get hij'))
    · intro i
      dsimp only
      by_cases hlast : i.1 + 1 = k
      · have hi_eq : i.1 = idx := by omega
        have hmod : (i.1 + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        have hleft : (x :: y :: rest)[i.1]'(by omega) = z := by simpa [hi_eq] using hidx_get
        have hright : (x :: y :: rest)[(i.1 + 1) % k]'(by omega) = x := by simp [hmod]
        rw [hleft, hright]
        exact hzx
      · have hlt_k : i.1 + 1 < k := by omega
        have hmod : (i.1 + 1) % k = i.1 + 1 := Nat.mod_eq_of_lt hlt_k
        have hres := (List.isChain_iff_getElem.mp hLch) i.1 (by omega)
        simpa [hmod] using hres

lemma exists_eulerian_orientation {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (m : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      G.edgeFinset.card ≤ m →
      (∀ v : V, Even (G.degree v)) →
      ∃ D : Finset (V × V),
        (∀ u v, G.Adj u v ↔ ((u, v) ∈ D ∨ (v, u) ∈ D)) ∧
        (∀ u v, ¬ ((u, v) ∈ D ∧ (v, u) ∈ D)) ∧
        (∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card =
              (Finset.univ.filter (fun w => (w, v) ∈ D)).card) := by
  intro m
  induction m with
  | zero =>
    intro G _ hcard _
    have hempty : G.edgeFinset = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨∅, ?_, by simp, by simp⟩
    intro u v
    simp only [Finset.notMem_empty, or_self, iff_false]
    intro hadj
    have : s(u, v) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
    rw [hempty] at this
    exact Finset.notMem_empty _ this
  | succ m ih =>
    intro G _ hcard heven
    by_cases hempty : G.edgeFinset = ∅
    · refine ⟨∅, ?_, by simp, by simp⟩
      intro u v
      simp only [Finset.notMem_empty, or_self, iff_false]
      intro hadj
      have : s(u, v) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr hadj
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    · have hne : G.edgeFinset.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
      rcases exists_cycle_of_even_deg G heven hne with ⟨k, hk3, c, hc_inj, hc_adj⟩
      let next : Fin k → Fin k := fun i => ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
      let prev : Fin k → Fin k := fun i => ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
      have hnext_prev : ∀ i : Fin k, next (prev i) = i := by
        intro i; apply Fin.ext; dsimp [next, prev]; have hi := i.2
        by_cases h0 : i.1 = 0
        · have hsub : (0 + k - 1) % k = k - 1 := by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [h0, hsub, Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have hsub : (i.1 + k - 1) % k = i.1 - 1 := by
            rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [hsub, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
      have hprev_next : ∀ i : Fin k, prev (next i) = i := by
        intro i; apply Fin.ext; dsimp [next, prev]; have hi := i.2
        by_cases hlast : i.1 + 1 = k
        · rw [show (i.1 + 1) % k = 0 by rw [hlast, Nat.mod_self], Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < k), show i.1 + 1 + k - 1 = i.1 + k by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have hnext_next_ne : ∀ i : Fin k, next (next i) ≠ i := by
        intro i h
        have hv : ((i.1 + 1) % k + 1) % k = i.1 := congrArg Fin.val h
        have hi := i.2
        have hmod2 : ((i.1 + 1) % k + 1) % k = (i.1 + 2) % k := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        rw [hmod2] at hv
        by_cases h1 : i.1 + 2 < k
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      let EC : Finset (V × V) := Finset.univ.image (fun i : Fin k => (c i, c (next i)))
      let ECsym : Set (Sym2 V) := {e | ∃ i : Fin k, e = s(c i, c (next i))}
      let G' : SimpleGraph V := G.deleteEdges ECsym
      classical
      have hEC_mem : ∀ u v, (u, v) ∈ EC ↔ ∃ i : Fin k, u = c i ∧ v = c (next i) := by
        intro u v
        simp only [EC, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
        exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h1.symm, h2.symm⟩, fun ⟨i, h1, h2⟩ => ⟨i, h1.symm, h2.symm⟩⟩
      have hEC_no_rev : ∀ u v, ¬ ((u, v) ∈ EC ∧ (v, u) ∈ EC) := by
        rintro u v ⟨huv, hvu⟩
        rcases (hEC_mem u v).mp huv with ⟨i, rfl, rfl⟩
        rcases (hEC_mem _ _).mp hvu with ⟨j, hj1, hj2⟩
        have h1 : next i = j := hc_inj hj1
        have h2 : i = next j := hc_inj hj2
        rw [← h1] at h2
        exact hnext_next_ne i h2.symm
      have hEC_sub_G : ∀ u v, (u, v) ∈ EC → G.Adj u v := by
        intro u v h; rcases (hEC_mem u v).mp h with ⟨i, rfl, rfl⟩; exact hc_adj i
      have hG'_adj : ∀ u v, G'.Adj u v ↔ G.Adj u v ∧ (u, v) ∉ EC ∧ (v, u) ∉ EC := by
        intro u v
        simp only [G', SimpleGraph.deleteEdges_adj, ECsym, Set.mem_ofPred_eq, not_exists]
        constructor
        · rintro ⟨hadj, hnot⟩
          refine ⟨hadj, fun hm => ?_, fun hm => ?_⟩
          · rcases (hEC_mem u v).mp hm with ⟨i, rfl, rfl⟩; exact hnot i rfl
          · rcases (hEC_mem v u).mp hm with ⟨i, rfl, rfl⟩; exact hnot i Sym2.eq_swap
        · rintro ⟨hadj, h1, h2⟩
          refine ⟨hadj, fun i heq => ?_⟩
          rcases Sym2.eq_iff.mp heq with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact h1 ((hEC_mem u v).mpr ⟨i, hu, hv⟩)
          · exact h2 ((hEC_mem v u).mpr ⟨i, hv, hu⟩)
      have hG'_card_lt : G'.edgeFinset.card < G.edgeFinset.card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he => ?_, fun heq => ?_⟩
        · rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono (SimpleGraph.deleteEdges_le ECsym) he
        · let i0 : Fin k := ⟨0, by omega⟩
          have hmem : s(c i0, c (next i0)) ∈ G.edgeFinset := (SimpleGraph.mem_edgeFinset).mpr (hc_adj i0)
          rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
          exact ((hG'_adj _ _).mp hmem).2.1 ((hEC_mem _ _).mpr ⟨i0, rfl, rfl⟩)
      have hEC_deg_out : ∀ v : V,
          (Finset.univ.filter (fun w => (v, w) ∈ EC)).card = if ∃ i, c i = v then 1 else 0 := by
        intro v
        by_cases hv : ∃ i, c i = v
        · rcases hv with ⟨i, rfl⟩
          rw [if_pos ⟨i, rfl⟩]
          have hset : Finset.univ.filter (fun w => (c i, w) ∈ EC) = {c (next i)} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hEC_mem]
            exact ⟨fun ⟨j, hj1, h2⟩ => h2.trans (by rw [hc_inj hj1]), fun h => ⟨i, rfl, h⟩⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hm; rcases (hEC_mem v w).mp hm with ⟨i, hi, _⟩; exact hv ⟨i, hi.symm⟩
      have hEC_deg_in : ∀ v : V,
          (Finset.univ.filter (fun w => (w, v) ∈ EC)).card = if ∃ i, c i = v then 1 else 0 := by
        intro v
        by_cases hv : ∃ i, c i = v
        · rcases hv with ⟨i, rfl⟩
          rw [if_pos ⟨i, rfl⟩]
          have hset : Finset.univ.filter (fun w => (w, c i) ∈ EC) = {c (prev i)} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hEC_mem]
            constructor
            · rintro ⟨j, rfl, hj2⟩
              have : next j = i := (hc_inj hj2).symm
              rw [← hprev_next j, this]
            · rintro rfl; exact ⟨prev i, rfl, by rw [hnext_prev]⟩
          rw [hset, Finset.card_singleton]
        · rw [if_neg hv, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro w _ hm; rcases (hEC_mem w v).mp hm with ⟨i, _, hi⟩; exact hv ⟨next i, hi.symm⟩
      have hG'_even : ∀ v : V, Even (G'.degree v) := by
        intro v
        have hpart : G.neighborFinset v =
            G'.neighborFinset v ∪
              (Finset.univ.filter (fun w => (v, w) ∈ EC)) ∪
              (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          ext w
          simp only [Finset.mem_union, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
            Finset.mem_univ, true_and, hG'_adj]
          constructor
          · intro hadj
            by_cases h1 : (v, w) ∈ EC
            · exact Or.inl (Or.inr h1)
            · by_cases h2 : (w, v) ∈ EC
              · exact Or.inr h2
              · exact Or.inl (Or.inl ⟨hadj, h1, h2⟩)
          · rintro ((⟨hadj, _, _⟩ | h1) | h2)
            · exact hadj
            · exact hEC_sub_G v w h1
            · exact (hEC_sub_G w v h2).symm
        have hdisj1 : Disjoint (G'.neighborFinset v) (Finset.univ.filter (fun w => (v, w) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact ((hG'_adj v w).mp ((SimpleGraph.mem_neighborFinset G' v w).mp hw1)).2.1
            (Finset.mem_filter.mp hw2).2
        have hdisj2 : Disjoint (G'.neighborFinset v ∪ Finset.univ.filter (fun w => (v, w) ∈ EC))
            (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have h2 : (w, v) ∈ EC := (Finset.mem_filter.mp hw2).2
          rcases Finset.mem_union.mp hw1 with h1 | h1
          · exact ((hG'_adj v w).mp ((SimpleGraph.mem_neighborFinset G' v w).mp h1)).2.2 h2
          · exact hEC_no_rev v w ⟨(Finset.mem_filter.mp h1).2, h2⟩
        have hdeg_eq : G.degree v = G'.degree v +
            (Finset.univ.filter (fun w => (v, w) ∈ EC)).card +
            (Finset.univ.filter (fun w => (w, v) ∈ EC)).card := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
            hpart, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
        rw [hEC_deg_out v, hEC_deg_in v] at hdeg_eq
        rcases heven v with ⟨t, ht⟩
        by_cases hv : ∃ i, c i = v
        · rw [if_pos hv] at hdeg_eq; exact ⟨t - 1, by omega⟩
        · rw [if_neg hv] at hdeg_eq; exact ⟨t, by omega⟩
      rcases ih G' (by omega) hG'_even with ⟨D', hD'_adj, hD'_asym, hD'_bal⟩
      have hdisj_D : Disjoint D' EC := by
        rw [Finset.disjoint_left]
        rintro ⟨u, v⟩ h1 h2
        exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inl h1))).2.1 h2
      refine ⟨D' ∪ EC, ?_, ?_, ?_⟩
      · intro u v
        simp only [Finset.mem_union]
        constructor
        · intro hadj
          by_cases h1 : (u, v) ∈ EC
          · exact Or.inl (Or.inr h1)
          · by_cases h2 : (v, u) ∈ EC
              <;> [exact Or.inr (Or.inr h2);
                   (rcases (hD'_adj u v).mp ((hG'_adj u v).mpr ⟨hadj, h1, h2⟩) with hd | hd
                    · exact Or.inl (Or.inl hd)
                    · exact Or.inr (Or.inl hd))]
        · rintro ((h | h) | (h | h))
          · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inl h))).1
          · exact hEC_sub_G u v h
          · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inr h))).1
          · exact (hEC_sub_G v u h).symm
      · rintro u v ⟨h1, h2⟩
        rcases Finset.mem_union.mp h1 with hd1 | he1 <;> rcases Finset.mem_union.mp h2 with hd2 | he2
        · exact hD'_asym u v ⟨hd1, hd2⟩
        · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inl hd1))).2.2 he2
        · exact ((hG'_adj u v).mp ((hD'_adj u v).mpr (Or.inr hd2))).2.1 he1
        · exact hEC_no_rev u v ⟨he1, he2⟩
      · intro v
        have hout : Finset.univ.filter (fun w => (v, w) ∈ D' ∪ EC) =
            Finset.univ.filter (fun w => (v, w) ∈ D') ∪ Finset.univ.filter (fun w => (v, w) ∈ EC) := by
          ext w; simp
        have hin : Finset.univ.filter (fun w => (w, v) ∈ D' ∪ EC) =
            Finset.univ.filter (fun w => (w, v) ∈ D') ∪ Finset.univ.filter (fun w => (w, v) ∈ EC) := by
          ext w; simp
        have hdo : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ D'))
            (Finset.univ.filter (fun w => (v, w) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact Finset.disjoint_left.mp hdisj_D (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hdi : Disjoint (Finset.univ.filter (fun w => (w, v) ∈ D'))
            (Finset.univ.filter (fun w => (w, v) ∈ EC)) := by
          rw [Finset.disjoint_left]
          intro w h1 h2
          exact Finset.disjoint_left.mp hdisj_D (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        rw [hout, hin, Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdi,
          hD'_bal v, hEC_deg_out v, hEC_deg_in v]

/-- Indexed multigraph Eulerian orientation: reduces to `exists_eulerian_orientation` by peeling
off parallel edge pairs `{e₁, e₂}` with opposite directions. -/
lemma multigraph_eulerian_orientation {V α : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq α] (ends : α → V × V) :
    ∀ (m : ℕ) (E : Finset α),
      E.card ≤ m →
      (∀ e ∈ E, (ends e).1 ≠ (ends e).2) →
      (∀ v : V, Even ((E.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card)) →
      ∃ dir : α → Bool,
        ∀ v : V,
          (E.filter fun e => (if dir e then (ends e).1 else (ends e).2) = v).card =
          (E.filter fun e => (if dir e then (ends e).2 else (ends e).1) = v).card := by
  intro m
  induction m with
  | zero =>
    intro E hcard _ _
    have hE : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    exact ⟨fun _ => true, fun v => by simp [hE]⟩
  | succ m ih =>
    intro E hcard hloop heven
    by_cases hpar : ∃ e₁ ∈ E, ∃ e₂ ∈ E, e₁ ≠ e₂ ∧
        s((ends e₁).1, (ends e₁).2) = s((ends e₂).1, (ends e₂).2)
    · rcases hpar with ⟨e₁, he₁, e₂, he₂, hne12, hsym⟩
      let E' : Finset α := (E.erase e₁).erase e₂
      have he₂' : e₂ ∈ E.erase e₁ := Finset.mem_erase.mpr ⟨hne12.symm, he₂⟩
      have hcard' : E'.card + 2 = E.card := by
        dsimp [E']
        rw [Finset.card_erase_of_mem he₂', Finset.card_erase_of_mem he₁]
        have : 1 < E.card := Finset.one_lt_card.mpr ⟨e₁, he₁, e₂, he₂, hne12⟩
        omega
      have hloop' : ∀ e ∈ E', (ends e).1 ≠ (ends e).2 := fun e he =>
        hloop e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he))
      have hends_iff : ∀ v : V,
          ((ends e₁).1 = v ∨ (ends e₁).2 = v) ↔ ((ends e₂).1 = v ∨ (ends e₂).2 = v) := by
        intro v
        have h1 : v ∈ s((ends e₁).1, (ends e₁).2) ↔ v ∈ s((ends e₂).1, (ends e₂).2) := by rw [hsym]
        simp only [Sym2.mem_iff] at h1
        tauto
      have hfilter_split : ∀ (P : α → Prop) [DecidablePred P],
          (E.filter P).card = (E'.filter P).card + (if P e₁ then 1 else 0) + (if P e₂ then 1 else 0) := by
        intro P _
        have hE_eq : E = insert e₁ (insert e₂ E') := by
          dsimp [E']
          rw [Finset.insert_erase he₂', Finset.insert_erase he₁]
        have hnot1 : e₁ ∉ insert e₂ E' := by
          simp [E', hne12]
        have hnot2 : e₂ ∉ E' := Finset.notMem_erase e₂ _
        have hnot1_f : e₁ ∉ insert e₂ (E'.filter P) := by
          intro hm
          rcases Finset.mem_insert.mp hm with rfl | hm'
          · exact hne12 rfl
          · exact hnot1 (Finset.mem_insert_of_mem (Finset.mem_of_mem_filter _ hm'))
        have hnot2_f : e₂ ∉ E'.filter P := fun hm => hnot2 (Finset.mem_of_mem_filter _ hm)
        have hnot1_f' : e₁ ∉ E'.filter P := fun hm =>
          hnot1 (Finset.mem_insert_of_mem (Finset.mem_of_mem_filter _ hm))
        rw [hE_eq, Finset.filter_insert, Finset.filter_insert]
        by_cases hp1 : P e₁ <;> by_cases hp2 : P e₂ <;> simp only [hp1, hp2, ↓reduceIte]
        · rw [Finset.card_insert_of_notMem hnot1_f, Finset.card_insert_of_notMem hnot2_f]
        · rw [Finset.card_insert_of_notMem hnot1_f']
        · rw [Finset.card_insert_of_notMem hnot2_f]
        · rfl
      have heven' : ∀ v : V, Even ((E'.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card) := by
        intro v
        have hsp := hfilter_split (fun e => (ends e).1 = v ∨ (ends e).2 = v)
        rcases heven v with ⟨t, ht⟩
        by_cases hv1 : (ends e₁).1 = v ∨ (ends e₁).2 = v
        · have hv2 : (ends e₂).1 = v ∨ (ends e₂).2 = v := (hends_iff v).mp hv1
          rw [if_pos hv1, if_pos hv2] at hsp
          exact ⟨t - 1, by omega⟩
        · have hv2 : ¬ ((ends e₂).1 = v ∨ (ends e₂).2 = v) := fun h => hv1 ((hends_iff v).mpr h)
          rw [if_neg hv1, if_neg hv2] at hsp
          exact ⟨t, by omega⟩
      obtain ⟨dir', hdir'⟩ := ih E' (by omega) hloop' heven'
      -- Orient `e₁` as `(ends e₁).1 → (ends e₁).2`, and `e₂` as `(ends e₁).2 → (ends e₁).1`
      let b₂ : Bool := decide ((ends e₂).1 = (ends e₁).2)
      let dir : α → Bool := fun e =>
        if e = e₁ then true else if e = e₂ then b₂ else dir' e
      have hdir_on_E' : ∀ e ∈ E', dir e = dir' e := by
        intro e he
        have h1 : e ≠ e₁ := fun h => by subst h; simp [E'] at he
        have h2 : e ≠ e₂ := fun h => by subst h; exact Finset.notMem_erase _ _ he
        simp [dir, h1, h2]
      have hsym_cases : ((ends e₂).1 = (ends e₁).1 ∧ (ends e₂).2 = (ends e₁).2) ∨
          ((ends e₂).1 = (ends e₁).2 ∧ (ends e₂).2 = (ends e₁).1) := by
        have h := Sym2.eq_iff.mp hsym.symm
        exact h
      have he₂_tail : (if b₂ then (ends e₂).1 else (ends e₂).2) = (ends e₁).2 := by
        rcases hsym_cases with ⟨h1, h2⟩ | ⟨h1, _⟩
        · have hne : (ends e₂).1 ≠ (ends e₁).2 := by rw [h1]; exact hloop e₁ he₁
          have hb : ¬ (b₂ = true) := by simp [b₂, hne]
          rw [if_neg hb, h2]
        · have hb : b₂ = true := by simp [b₂, h1]
          rw [if_pos hb, h1]
      have he₂_head : (if b₂ then (ends e₂).2 else (ends e₂).1) = (ends e₁).1 := by
        rcases hsym_cases with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hne : (ends e₂).1 ≠ (ends e₁).2 := by rw [h1]; exact hloop e₁ he₁
          have hb : ¬ (b₂ = true) := by simp [b₂, hne]
          rw [if_neg hb, h1]
        · have hb : b₂ = true := by simp [b₂, h1]
          rw [if_pos hb, h2]
      refine ⟨dir, fun v => ?_⟩
      have hsp_out := hfilter_split (fun e => (if dir e then (ends e).1 else (ends e).2) = v)
      have hsp_in := hfilter_split (fun e => (if dir e then (ends e).2 else (ends e).1) = v)
      have hcongr_out : E'.filter (fun e => (if dir e then (ends e).1 else (ends e).2) = v) =
          E'.filter (fun e => (if dir' e then (ends e).1 else (ends e).2) = v) := by
        refine Finset.filter_congr fun e he => ?_
        rw [hdir_on_E' e he]
      have hcongr_in : E'.filter (fun e => (if dir e then (ends e).2 else (ends e).1) = v) =
          E'.filter (fun e => (if dir' e then (ends e).2 else (ends e).1) = v) := by
        refine Finset.filter_congr fun e he => ?_
        rw [hdir_on_E' e he]
      have hd1 : dir e₁ = true := by simp [dir]
      have hd2 : dir e₂ = b₂ := by simp [dir, hne12.symm]
      rw [hsp_out, hsp_in, hcongr_out, hcongr_in, hdir' v, hd1, hd2, he₂_tail, he₂_head]
      simp only [ite_true]
      omega
    · -- No parallel edges in `E`: `E` embeds injectively into a simple graph `G_E`!
      have hpar' : ∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
          s((ends e₁).1, (ends e₁).2) ≠ s((ends e₂).1, (ends e₂).2) :=
        fun e₁ h1 e₂ h2 hne hs => hpar ⟨e₁, h1, e₂, h2, hne, hs⟩
      classical
      let G_E : SimpleGraph V :=
        { Adj := fun u w => ∃ e ∈ E, s((ends e).1, (ends e).2) = s(u, w)
          symm := ⟨fun u w ⟨e, he, hs⟩ => ⟨e, he, hs.trans Sym2.eq_swap⟩⟩
          loopless := ⟨fun u ⟨e, he, hs⟩ => by
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hloop e he (h1.trans h2.symm)
            · exact hloop e he (h1.trans h2.symm)⟩ }
      have hbij_nb : ∀ v : V,
          (G_E.neighborFinset v).card =
            (E.filter fun e => (ends e).1 = v ∨ (ends e).2 = v).card := by
        intro v
        symm
        refine Finset.card_bij (fun e _ => if (ends e).1 = v then (ends e).2 else (ends e).1) ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_filter] at he
          rw [SimpleGraph.mem_neighborFinset]
          refine ⟨e, he.1, ?_⟩
          rcases he.2 with h1 | h2
          · rw [if_pos h1, h1]
          · have hne : (ends e).1 ≠ v := fun h1 => hloop e he.1 (h1.trans h2.symm)
            rw [if_neg hne, h2, Sym2.eq_swap]
        · intro e₁ he₁ e₂ he₂ hw_eq
          rw [Finset.mem_filter] at he₁ he₂
          by_contra hne
          have hs1 : s((ends e₁).1, (ends e₁).2) =
              s(v, if (ends e₁).1 = v then (ends e₁).2 else (ends e₁).1) := by
            rcases he₁.2 with h1 | h2
            · rw [if_pos h1, h1]
            · have hn : (ends e₁).1 ≠ v := fun h1 => hloop e₁ he₁.1 (h1.trans h2.symm)
              rw [if_neg hn, h2, Sym2.eq_swap]
          have hs2 : s((ends e₂).1, (ends e₂).2) =
              s(v, if (ends e₂).1 = v then (ends e₂).2 else (ends e₂).1) := by
            rcases he₂.2 with h1 | h2
            · rw [if_pos h1, h1]
            · have hn : (ends e₂).1 ≠ v := fun h1 => hloop e₂ he₂.1 (h1.trans h2.symm)
              rw [if_neg hn, h2, Sym2.eq_swap]
          exact hpar' e₁ he₁.1 e₂ he₂.1 hne (hs1.trans (by rw [hw_eq, ← hs2]))
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rcases hw with ⟨e, he, hs⟩
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · refine ⟨e, Finset.mem_filter.mpr ⟨he, Or.inl h1⟩, ?_⟩
            rw [if_pos h1, h2]
          · refine ⟨e, Finset.mem_filter.mpr ⟨he, Or.inr h2⟩, ?_⟩
            have hn : (ends e).1 ≠ v := fun hv => hloop e he (hv.trans h2.symm)
            rw [if_neg hn, h1]
      have hGE_even : ∀ v : V, Even (G_E.degree v) := by
        intro v
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij_nb v]
        exact heven v
      obtain ⟨D, hD_adj, hD_asym, hD_bal⟩ :=
        exists_eulerian_orientation G_E.edgeFinset.card G_E le_rfl hGE_even
      let dir : α → Bool := fun e => decide ((ends e) ∈ D)
      have he_dir : ∀ e ∈ E, ((ends e).1, (ends e).2) ∈ D ↔ dir e = true := by
        intro e he; simp [dir]
      have he_rev : ∀ e ∈ E, ((ends e).2, (ends e).1) ∈ D ↔ dir e = false := by
        intro e he
        have hadj : G_E.Adj (ends e).1 (ends e).2 := ⟨e, he, rfl⟩
        rcases (hD_adj _ _).mp hadj with h1 | h2
        · have hn2 : ((ends e).2, (ends e).1) ∉ D := fun h => hD_asym _ _ ⟨h1, h⟩
          simp [dir, h1, hn2]
        · have hn1 : ((ends e).1, (ends e).2) ∉ D := fun h => hD_asym _ _ ⟨h, h2⟩
          simp [dir, h2, hn1]
      refine ⟨dir, fun v => ?_⟩
      have hout_eq : (E.filter fun e => (if dir e then (ends e).1 else (ends e).2) = v).card =
          (Finset.univ.filter fun w => (v, w) ∈ D).card := by
        refine Finset.card_bij (fun e _ => if dir e then (ends e).2 else (ends e).1) ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_filter] at he ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          cases hde : dir e
          · simp only [hde, Bool.false_eq_true, ↓reduceIte] at he ⊢
            rw [← he.2]
            exact (he_rev e he.1).mpr hde
          · simp only [hde, ↓reduceIte] at he ⊢
            rw [← he.2]
            exact (he_dir e he.1).mpr hde
        · intro e₁ he₁ e₂ he₂ hw_eq
          rw [Finset.mem_filter] at he₁ he₂
          by_contra hne
          have hs : ∀ e, (if dir e then (ends e).1 else (ends e).2) = v →
              s((ends e).1, (ends e).2) = s(v, if dir e then (ends e).2 else (ends e).1) := by
            intro e hv
            cases hd : dir e <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            · rw [hv, Sym2.eq_swap]
            · rw [hv]
          exact hpar' e₁ he₁.1 e₂ he₂.1 hne ((hs e₁ he₁.2).trans (by rw [hw_eq, ← hs e₂ he₂.2]))
        · intro w hw
          rw [Finset.mem_filter] at hw
          have hadj : G_E.Adj v w := (hD_adj v w).mpr (Or.inl hw.2)
          rcases hadj with ⟨e, he, hs⟩
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hd : dir e = true := (he_dir e he).mp (by rw [h1, h2]; exact hw.2)
            exact ⟨e, Finset.mem_filter.mpr ⟨he, by simp [hd, h1]⟩, by simp [hd, h2]⟩
          · have hd : dir e = false := (he_rev e he).mp (by rw [h2, h1]; exact hw.2)
            exact ⟨e, Finset.mem_filter.mpr ⟨he, by simp [hd, h2]⟩, by simp [hd, h1]⟩
      have hin_eq : (E.filter fun e => (if dir e then (ends e).2 else (ends e).1) = v).card =
          (Finset.univ.filter fun w => (w, v) ∈ D).card := by
        refine Finset.card_bij (fun e _ => if dir e then (ends e).1 else (ends e).2) ?_ ?_ ?_
        · intro e he
          rw [Finset.mem_filter] at he ⊢
          refine ⟨Finset.mem_univ _, ?_⟩
          cases hde : dir e
          · simp only [hde, Bool.false_eq_true, ↓reduceIte] at he ⊢
            rw [← he.2]
            exact (he_rev e he.1).mpr hde
          · simp only [hde, ↓reduceIte] at he ⊢
            rw [← he.2]
            exact (he_dir e he.1).mpr hde
        · intro e₁ he₁ e₂ he₂ hw_eq
          rw [Finset.mem_filter] at he₁ he₂
          by_contra hne
          have hs : ∀ e, (if dir e then (ends e).2 else (ends e).1) = v →
              s((ends e).1, (ends e).2) = s(if dir e then (ends e).1 else (ends e).2, v) := by
            intro e hv
            cases hd : dir e <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            · rw [hv, Sym2.eq_swap]
            · rw [hv]
          exact hpar' e₁ he₁.1 e₂ he₂.1 hne ((hs e₁ he₁.2).trans (by rw [hw_eq, ← hs e₂ he₂.2]))
        · intro w hw
          rw [Finset.mem_filter] at hw
          have hadj : G_E.Adj w v := (hD_adj w v).mpr (Or.inl hw.2)
          rcases hadj with ⟨e, he, hs⟩
          rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hd : dir e = true := (he_dir e he).mp (by rw [h1, h2]; exact hw.2)
            exact ⟨e, Finset.mem_filter.mpr ⟨he, by simp [hd, h2]⟩, by simp [hd, h1]⟩
          · have hd : dir e = false := (he_rev e he).mp (by rw [h2, h1]; exact hw.2)
            exact ⟨e, Finset.mem_filter.mpr ⟨he, by simp [hd, h1]⟩, by simp [hd, h2]⟩
      rw [hout_eq, hin_eq, hD_bal v]

lemma eulerian_regular_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hreg : ∀ v : V, G.degree v = 2 * k) :
    ∃ D : Finset (V × V),
      (∀ u v, G.Adj u v ↔ ((u, v) ∈ D ∨ (v, u) ∈ D)) ∧
      (∀ u v, ¬ ((u, v) ∈ D ∧ (v, u) ∈ D)) ∧
      (∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card = k) ∧
      (∀ v, (Finset.univ.filter (fun w => (w, v) ∈ D)).card = k) := by
  have heven : ∀ v : V, Even (G.degree v) := fun v => ⟨k, by rw [hreg v]; omega⟩
  obtain ⟨D, hadj, hasym, hbal⟩ := exists_eulerian_orientation G.edgeFinset.card G le_rfl heven
  have hdeg_split : ∀ v : V,
      G.degree v =
        (Finset.univ.filter (fun w => (v, w) ∈ D)).card +
        (Finset.univ.filter (fun w => (w, v) ∈ D)).card := by
    intro v
    have hpart : G.neighborFinset v =
        Finset.univ.filter (fun w => (v, w) ∈ D) ∪ Finset.univ.filter (fun w => (w, v) ∈ D) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact hadj v w
    have hdisj : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ D))
        (Finset.univ.filter (fun w => (w, v) ∈ D)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hasym v w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdisj]
  refine ⟨D, hadj, hasym, fun v => ?_, fun v => ?_⟩
  · have h1 := hdeg_split v; have h2 := hbal v; rw [hreg v] at h1; omega
  · have h1 := hdeg_split v; have h2 := hbal v; rw [hreg v] at h1; omega

lemma exists_matching_of_regular_digraph {V : Type*} [Fintype V] [DecidableEq V]
    (D : Finset (V × V)) (k : ℕ) (hk : 0 < k)
    (hout : ∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card = k)
    (hin : ∀ w, (Finset.univ.filter (fun v => (v, w) ∈ D)).card = k) :
    ∃ σ : V ≃ V, ∀ v : V, (v, σ v) ∈ D := by
  let t : V → Finset V := fun v => Finset.univ.filter (fun w => (v, w) ∈ D)
  have hhall : ∀ s : Finset V, s.card ≤ (s.biUnion t).card := by
    intro s
    let T := s.biUnion t
    have h1 : ∑ v ∈ s, (t v).card = s.card * k := by
      rw [Finset.sum_congr rfl (fun v _ => hout v), Finset.sum_const, smul_eq_mul]
    have h2 : ∑ v ∈ s, (t v).card = ∑ w ∈ T, (s.filter (fun v => (v, w) ∈ D)).card := by
      trans ∑ v ∈ s, ∑ w ∈ T, if (v, w) ∈ D then 1 else 0
      · refine Finset.sum_congr rfl fun v hv => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1; ext w
        simp only [Finset.mem_filter, T, Finset.mem_biUnion, t, Finset.mem_univ, true_and]
        exact ⟨fun hw => ⟨⟨v, hv, hw⟩, hw⟩, fun hw => hw.2⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
    have h3 : ∑ w ∈ T, (s.filter (fun v => (v, w) ∈ D)).card ≤ T.card * k := by
      calc ∑ w ∈ T, (s.filter (fun v => (v, w) ∈ D)).card
          ≤ ∑ w ∈ T, (Finset.univ.filter (fun v => (v, w) ∈ D)).card :=
            Finset.sum_le_sum fun w _ =>
              Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))
        _ = ∑ _w ∈ T, k := Finset.sum_congr rfl (fun w _ => hin w)
        _ = T.card * k := by rw [Finset.sum_const, smul_eq_mul]
    exact Nat.le_of_mul_le_mul_right (by omega : s.card * k ≤ T.card * k) hk
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj),
         fun v => (Finset.mem_filter.mp (hf_mem v)).2⟩

lemma one_factorization {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ (k : ℕ) (D : Finset (V × V)),
      (∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D)).card = k) →
      (∀ w, (Finset.univ.filter (fun v => (v, w) ∈ D)).card = k) →
      ∃ σ : Fin k → (V ≃ V),
        (∀ i v, (v, σ i v) ∈ D) ∧
        (∀ i j v, σ i v = σ j v → i = j) ∧
        (∀ u v, (u, v) ∈ D → ∃ i : Fin k, σ i u = v) := by
  intro k
  induction k with
  | zero =>
    intro D hout _
    refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun u v huv => ?_⟩
    have hpos : 0 < (Finset.univ.filter (fun w => (u, w) ∈ D)).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
    have := hout u; omega
  | succ k ih =>
    intro D hout hin
    obtain ⟨σ₀, hσ₀⟩ := exists_matching_of_regular_digraph D (k + 1) (Nat.succ_pos k) hout hin
    let E₀ : Finset (V × V) := Finset.univ.image (fun v => (v, σ₀ v))
    let D' : Finset (V × V) := D \ E₀
    have hmem_E₀ : ∀ u v, (u, v) ∈ E₀ ↔ v = σ₀ u := by
      intro u v
      simp only [E₀, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      exact ⟨fun ⟨_, h1, h2⟩ => h2.symm.trans (congrArg σ₀ h1), fun h => ⟨u, rfl, h.symm⟩⟩
    have hout' : ∀ v, (Finset.univ.filter (fun w => (v, w) ∈ D')).card = k := by
      intro v
      have hsub : Finset.univ.filter (fun w => (v, w) ∈ D') =
          (Finset.univ.filter (fun w => (v, w) ∈ D)).erase (σ₀ v) := by
        ext w; simp only [D', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          hmem_E₀, Finset.mem_erase]; tauto
      have hmem_v : σ₀ v ∈ Finset.univ.filter (fun w => (v, w) ∈ D) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ₀ v⟩
      rw [hsub, Finset.card_erase_of_mem hmem_v, hout v]
      omega
    have hin' : ∀ w, (Finset.univ.filter (fun v => (v, w) ∈ D')).card = k := by
      intro w
      have hsub : Finset.univ.filter (fun v => (v, w) ∈ D') =
          (Finset.univ.filter (fun v => (v, w) ∈ D)).erase (σ₀.symm w) := by
        ext v; simp only [D', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          hmem_E₀, Finset.mem_erase]
        exact ⟨fun ⟨h1, h2⟩ => ⟨fun hv => h2 (by rw [hv, Equiv.apply_symm_apply]), h1⟩,
               fun ⟨h1, h2⟩ => ⟨h2, fun hw => h1 (by rw [hw, Equiv.symm_apply_apply])⟩⟩
      have hmem_symm : σ₀.symm w ∈ Finset.univ.filter (fun v => (v, w) ∈ D) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hσ₀ (σ₀.symm w)⟩
      rw [hsub, Finset.card_erase_of_mem hmem_symm, hin w]; omega
    obtain ⟨σ', hσ'_mem, hσ'_inj, hσ'_cov⟩ := ih D' hout' hin'
    refine ⟨Fin.cons σ₀ σ', ?_, ?_, ?_⟩
    · intro i v
      refine Fin.cases (hσ₀ v) (fun j => (Finset.mem_sdiff.mp (hσ'_mem j v)).1) i
    · intro i j v
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        intro hij <;> simp only [Fin.cons_zero, Fin.cons_succ] at hij
      · rfl
      · exfalso; exact ((Finset.mem_sdiff.mp (hσ'_mem j' v)).2) ((hmem_E₀ _ _).mpr hij.symm)
      · exfalso; exact ((Finset.mem_sdiff.mp (hσ'_mem i' v)).2) ((hmem_E₀ _ _).mpr hij)
      · exact congrArg Fin.succ (hσ'_inj i' j' v hij)
    · intro u v huv
      by_cases heq : v = σ₀ u
      · exact ⟨0, heq.symm⟩
      · obtain ⟨j, hj⟩ := hσ'_cov u v (Finset.mem_sdiff.mpr ⟨huv, (hmem_E₀ u v).not.mpr heq⟩)
        exact ⟨j.succ, hj⟩

/- ### Fork (`TFork`) Decomposition of Every Finite 8-Regular Graph -/

lemma exists_mem_notMem_of_lt_card {α : Type*} [DecidableEq α] {A B : Finset α}
    (hlt : B.card < A.card) : ∃ x ∈ A, x ∉ B := by
  by_contra hnex
  have hsub : A ⊆ B := fun x hxA => by_contra fun hxB => hnex ⟨x, hxA, hxB⟩
  exact Nat.lt_irrefl _ (lt_of_lt_of_le hlt (Finset.card_le_card hsub))

def greedyForkSeq {V : Type*} [DecidableEq V] (k : ℕ) (hk : 0 < k)
    (c' : Fin k → V) (S : V → Finset V) (hcard3 : ∀ v, (S v).card = 3)
    (x₀ : V) (hx₀ : x₀ ∈ S (c' ⟨0, hk⟩)) :
    (t : ℕ) → { y : V // y ∈ S (c' ⟨t % k, Nat.mod_lt _ hk⟩) }
  | 0 => ⟨x₀, by simpa only [Nat.zero_mod] using hx₀⟩
  | t + 1 =>
    let prev := greedyForkSeq k hk c' S hcard3 x₀ hx₀ t
    let forb := (S (c' ⟨t % k, Nat.mod_lt _ hk⟩)).erase prev.1
    let nextS := S (c' ⟨(t + 1) % k, Nat.mod_lt _ hk⟩)
    have hex : ∃ y ∈ nextS, y ∉ forb := by
      refine exists_mem_notMem_of_lt_card ?_
      rw [show forb.card = 2 by dsimp [forb]; rw [Finset.card_erase_of_mem prev.2, hcard3],
          show nextS.card = 3 by dsimp [nextS]; rw [hcard3]]
      omega
    ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩

lemma greedyForkSeq_step_notMem {V : Type*} [DecidableEq V] (k : ℕ) (hk : 0 < k)
    (c' : Fin k → V) (S : V → Finset V) (hcard3 : ∀ v, (S v).card = 3)
    (x₀ : V) (hx₀ : x₀ ∈ S (c' ⟨0, hk⟩)) (t : ℕ) :
    (greedyForkSeq k hk c' S hcard3 x₀ hx₀ (t + 1)).1 ∉
      (S (c' ⟨t % k, Nat.mod_lt _ hk⟩)).erase (greedyForkSeq k hk c' S hcard3 x₀ hx₀ t).1 := by
  let prev := greedyForkSeq k hk c' S hcard3 x₀ hx₀ t
  let forb := (S (c' ⟨t % k, Nat.mod_lt _ hk⟩)).erase prev.1
  let nextS := S (c' ⟨(t + 1) % k, Nat.mod_lt _ hk⟩)
  have hex : ∃ y ∈ nextS, y ∉ forb := by
    refine exists_mem_notMem_of_lt_card ?_
    rw [show forb.card = 2 by dsimp [forb]; rw [Finset.card_erase_of_mem prev.2, hcard3],
        show nextS.card = 3 by dsimp [nextS]; rw [hcard3]]
    omega
  exact (Classical.choose_spec hex).2

lemma cycle_orbit_fork {V : Type*} [DecidableEq V]
    (k : ℕ) (hk : 0 < k) (c : Fin k → V) (S : V → Finset V) (hcard3 : ∀ v, (S v).card = 3) :
    ∃ eC : Fin k → V,
      (∀ i : Fin k, eC i ∈ S (c i)) ∧
      (∀ i : Fin k, eC ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩ ∉ (S (c i)).erase (eC i)) := by
  let i0 : Fin k := ⟨0, hk⟩
  by_cases hall : ∀ i : Fin k, S (c i) = S (c i0)
  · have hpos : (S (c i0)).Nonempty := Finset.card_pos.mp (by rw [hcard3]; omega)
    obtain ⟨x₀, hx₀⟩ := hpos
    refine ⟨fun _ => x₀, fun i => by rw [hall i]; exact hx₀, fun i => Finset.notMem_erase x₀ _⟩
  · have hex_nat : ∃ m : ℕ, ∃ hm : m < k, S (c ⟨m, hm⟩) ≠ S (c i0) := by
      obtain ⟨i, hi⟩ := not_forall.mp hall; exact ⟨i.1, i.2, hi⟩
    classical
    let s := Nat.find hex_nat
    have hs_spec := Nat.find_spec hex_nat
    have hs_lt : s < k := hs_spec.1
    have hs_ne : S (c ⟨s, hs_lt⟩) ≠ S (c i0) := hs_spec.2
    have hs_pos : 0 < s := by
      by_contra h0
      have hs0 : s = 0 := by omega
      exact hs_ne (congrArg (fun j => S (c j)) (Fin.ext hs0))
    have hprev_eq : S (c ⟨s - 1, by omega⟩) = S (c i0) := by
      by_contra hne
      exact Nat.find_min hex_nat (by omega : s - 1 < s) ⟨by omega, hne⟩
    let c' : Fin k → V := fun t => c ⟨(t.1 + s) % k, Nat.mod_lt _ hk⟩
    have hS_ne : S (c' ⟨0, hk⟩) ≠ S (c' ⟨k - 1, by omega⟩) := by
      have h0 : (⟨(0 + s) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨s, hs_lt⟩ :=
        Fin.ext (by dsimp; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt hs_lt)
      have hk1 : (⟨(k - 1 + s) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨s - 1, by omega⟩ :=
        Fin.ext (by dsimp; rw [show k - 1 + s = k + (s - 1) by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)])
      show S (c ⟨(0 + s) % k, Nat.mod_lt _ hk⟩) ≠ S (c ⟨(k - 1 + s) % k, Nat.mod_lt _ hk⟩)
      rw [h0, hk1, hprev_eq]; exact hs_ne
    have hex_x : ∃ x ∈ S (c' ⟨0, hk⟩), x ∉ S (c' ⟨k - 1, by omega⟩) := by
      by_contra hnex
      have hsub : S (c' ⟨0, hk⟩) ⊆ S (c' ⟨k - 1, by omega⟩) :=
        fun x hx1 => by_contra fun hx2 => hnex ⟨x, hx1, hx2⟩
      exact hS_ne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard3, hcard3]))
    obtain ⟨x₀, hx₀, hxlast⟩ := hex_x
    let g := greedyForkSeq k hk c' S hcard3 x₀ hx₀
    refine ⟨fun i => (g ((i.1 + k - s) % k)).1, fun i => ?_, fun i => ?_⟩
    · let t := (i.1 + k - s) % k
      have ht_lt : t < k := Nat.mod_lt _ hk
      have hci : c' ⟨t, ht_lt⟩ = c i := by
        dsimp only [c']; congr 1; apply Fin.ext; dsimp only [t]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + k - s + s = i.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hmod : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨t, ht_lt⟩ := Fin.ext (Nat.mod_eq_of_lt ht_lt)
      have hS_eq : S (c i) = S (c' ⟨t % k, Nat.mod_lt _ hk⟩) := by rw [hmod, hci]
      change (g t).1 ∈ S (c i)
      rw [hS_eq]
      exact (g t).2
    · let t := (i.1 + k - s) % k
      have ht_lt : t < k := Nat.mod_lt _ hk
      have hci : c' ⟨t, ht_lt⟩ = c i := by
        dsimp only [c']; congr 1; apply Fin.ext; dsimp only [t]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + k - s + s = i.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
      have hnext_idx : ((i.1 + 1) % k + k - s) % k = (t + 1) % k := by
        dsimp only [t]
        rw [show (i.1 + 1) % k + k - s = (i.1 + 1) % k + (k - s) by omega,
            show i.1 + k - s = i.1 + (k - s) by omega]
        conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      change (g (((i.1 + 1) % k + k - s) % k)).1 ∉ (S (c i)).erase (g t).1
      rw [hnext_idx]
      by_cases hlast : t + 1 = k
      · have ht_eq : t = k - 1 := by omega
        have hmod0 : (t + 1) % k = 0 := by rw [hlast, Nat.mod_self]
        have hfin1 : (⟨t, ht_lt⟩ : Fin k) = ⟨k - 1, by omega⟩ := Fin.ext ht_eq
        have hS_eq : S (c i) = S (c' ⟨k - 1, by omega⟩) := by rw [← hci, hfin1]
        rw [hmod0, hS_eq]
        change x₀ ∉ (S (c' ⟨k - 1, by omega⟩)).erase _
        exact fun hm => hxlast (Finset.mem_of_mem_erase hm)
      · have hlt : t + 1 < k := by omega
        have hmod : (t + 1) % k = t + 1 := Nat.mod_eq_of_lt hlt
        have hmod_t : (⟨t % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨t, ht_lt⟩ := Fin.ext (Nat.mod_eq_of_lt ht_lt)
        have hS_eq : S (c i) = S (c' ⟨t % k, Nat.mod_lt _ hk⟩) := by rw [hmod_t, hci]
        rw [hmod, hS_eq]
        exact greedyForkSeq_step_notMem k hk c' S hcard3 x₀ hx₀ t

lemma perm_cycle_fork_choice {V : Type*} [Fintype V] [DecidableEq V]
    (σ₀ : V ≃ V) (S : V → Finset V) (hcard3 : ∀ v, (S v).card = 3) :
    ∃ e : V → V, (∀ v : V, e v ∈ S v) ∧ (∀ v : V, e (σ₀ v) ∉ (S v).erase (e v)) := by
  have hmain : ∀ (n : ℕ) (U : Finset V), U.card ≤ n → (∀ v ∈ U, σ₀ v ∈ U) →
      ∃ e : V → V, (∀ v ∈ U, e v ∈ S v) ∧ (∀ v ∈ U, e (σ₀ v) ∉ (S v).erase (e v)) := by
    intro n
    induction n with
    | zero =>
      intro U hcard _
      have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      exact ⟨fun v => v, fun v hv => by simp [hU] at hv, fun v hv => by simp [hU] at hv⟩
    | succ n ih =>
      intro U hcard hinv
      rcases U.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
      · exact ⟨fun v => v, fun v hv => by simp at hv, fun v hv => by simp at hv⟩
      · have hex_per : ∃ m : ℕ, 0 < m ∧ (σ₀^[m]) u = u := by
          obtain ⟨i, _, j, _, hij, heq⟩ :=
            Finset.exists_ne_map_eq_of_card_lt_of_maps_to
              (s := Finset.range (Fintype.card V + 1)) (t := Finset.univ)
              (f := fun m => (σ₀^[m]) u) (by simp) (fun _ _ => Finset.mem_univ _)
          rcases lt_or_gt_of_ne hij with hlt_ij | hlt_ji
          · refine ⟨j - i, by omega, (σ₀.injective.iterate i) ?_⟩
            rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
          · refine ⟨i - j, by omega, (σ₀.injective.iterate j) ?_⟩
            rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
        classical
        let k := Nat.find hex_per
        have hk_spec := Nat.find_spec hex_per
        have hk_pos : 0 < k := hk_spec.1
        have hk_eq : (σ₀^[k]) u = u := hk_spec.2
        let c : Fin k → V := fun i => (σ₀^[i.1]) u
        have hc_inj : Function.Injective c := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_ij | hlt_ji
          · have h1 : (σ₀^[i.1]) ((σ₀^[j.1 - i.1]) u) = (σ₀^[i.1]) u := by
              rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]; exact hij.symm
            exact Nat.find_min hex_per (by omega : j.1 - i.1 < k) ⟨by omega, (σ₀.injective.iterate i.1) h1⟩
          · have h1 : (σ₀^[j.1]) ((σ₀^[i.1 - j.1]) u) = (σ₀^[j.1]) u := by
              rw [← Function.iterate_add_apply, show j.1 + (i.1 - j.1) = i.1 by omega]; exact hij
            exact Nat.find_min hex_per (by omega : i.1 - j.1 < k) ⟨by omega, (σ₀.injective.iterate j.1) h1⟩
        have hc_step : ∀ i : Fin k, σ₀ (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := by
          intro i; dsimp only [c]; rw [← Function.iterate_succ_apply' σ₀ i.1 u]
          change (σ₀^[i.1 + 1]) u = (σ₀^[(i.1 + 1) % k]) u
          by_cases hlast : i.1 + 1 = k
          · rw [hlast, Nat.mod_self]; simpa using hk_eq
          · rw [Nat.mod_eq_of_lt (by omega)]
        let C : Finset V := Finset.univ.image c
        have hC_sub : C ⊆ U := by
          intro v hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          dsimp only [c]
          induction i.1 with
          | zero => exact hu
          | succ m ihm => rw [Function.iterate_succ_apply']; exact hinv _ ihm
        have hu_mem_C : u ∈ C := Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩
        have hC_inv : ∀ v, v ∈ C ↔ σ₀ v ∈ C := by
          intro v
          constructor
          · intro hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
            rw [hc_step i]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          · intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
            let j : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩
            have hj : σ₀ (c j) = c i := by
              rw [hc_step j]; congr 1; apply Fin.ext; dsimp only [j]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + k - 1 + 1 = i.1 + k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
            have hvc : v = c j := σ₀.injective (hi.symm.trans hj.symm)
            rw [hvc]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        let U' := U \ C
        have hU'_inv : ∀ v ∈ U', σ₀ v ∈ U' := fun v hv => by
          rw [Finset.mem_sdiff] at hv ⊢
          exact ⟨hinv v hv.1, fun h => hv.2 ((hC_inv v).mpr h)⟩
        have hU'_card : U'.card ≤ n := by
          have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨u, hu_mem_C⟩
          have hsd : U'.card = U.card - C.card := by
            dsimp only [U']; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub]
          omega
        obtain ⟨e_rest, hrest_mem, hrest_ok⟩ := ih U' hU'_card hU'_inv
        obtain ⟨eC, heC_mem, heC_ok⟩ := cycle_orbit_fork k hk_pos c S hcard3
        let e : V → V := fun v =>
          if hv : ∃ i : Fin k, c i = v then eC (Classical.choose hv) else e_rest v
        have he_C : ∀ i : Fin k, e (c i) = eC i := by
          intro i
          have hex : ∃ j : Fin k, c j = c i := ⟨i, rfl⟩
          simp only [e, dif_pos hex]
          congr 1; exact hc_inj (Classical.choose_spec hex)
        have he_notC : ∀ v, v ∉ C → e v = e_rest v := by
          intro v hv
          have hnex : ¬ ∃ i : Fin k, c i = v := fun ⟨i, hi⟩ =>
            hv (by rw [← hi]; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
          simp only [e, dif_neg hnex]
        refine ⟨e, fun v hv => ?_, fun v hv => ?_⟩
        · by_cases hvC : v ∈ C
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
            rw [he_C i]; exact heC_mem i
          · rw [he_notC v hvC]; exact hrest_mem v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)
        · by_cases hvC : v ∈ C
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
            rw [hc_step i, he_C i, he_C]; exact heC_ok i
          · have hσv_notC : σ₀ v ∉ C := fun h => hvC ((hC_inv v).mpr h)
            rw [he_notC v hvC, he_notC (σ₀ v) hσv_notC]
            exact hrest_ok v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)
  obtain ⟨e, he_mem, he_ok⟩ := hmain (Fintype.card V) Finset.univ (by simp) (fun _ _ => Finset.mem_univ _)
  exact ⟨e, fun v => he_mem v (Finset.mem_univ v), fun v => he_ok v (Finset.mem_univ v)⟩

theorem hasTDecomposition_TFork_of_eight_regular {V : Type} [Finite V]
    (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 8) :
    HasTDecomposition TFork G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v : V, G.degree v = 2 * 4 := by
    intro v
    have h := hreg v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
      SimpleGraph.card_neighborFinset_eq_degree] at h
    omega
  obtain ⟨D, hD_adj, hD_asym, hD_out, hD_in⟩ := eulerian_regular_orientation G 4 hdeg
  obtain ⟨σ, hσ_mem, hσ_inj, hσ_cov⟩ := one_factorization 4 D hD_out hD_in
  let σ₀ : V ≃ V := σ 0
  let S : V → Finset V := fun v => {σ 1 v, σ 2 v, σ 3 v}
  have hS_card : ∀ v : V, (S v).card = 3 := by
    intro v
    have h12 : σ 1 v ≠ σ 2 v := fun h => absurd (hσ_inj 1 2 v h) (by decide)
    have h13 : σ 1 v ≠ σ 3 v := fun h => absurd (hσ_inj 1 3 v h) (by decide)
    have h23 : σ 2 v ≠ σ 3 v := fun h => absurd (hσ_inj 2 3 v h) (by decide)
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
        Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hS_mem_D : ∀ v w, w ∈ S v → (v, w) ∈ D := by
    intro v w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> exact hσ_mem _ v
  have hσ0_not_S : ∀ v, σ₀ v ∉ S v := by
    intro v hm
    simp only [S, σ₀, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h
    · exact absurd (hσ_inj 0 1 v h) (by decide)
    · exact absurd (hσ_inj 0 2 v h) (by decide)
    · exact absurd (hσ_inj 0 3 v h) (by decide)
  obtain ⟨e, he_mem, he_avoid⟩ := perm_cycle_fork_choice σ₀ S hS_card
  have herase_card2 : ∀ v : V, ∃ a b : V, a ≠ b ∧ (S v).erase (e v) = {a, b} := by
    intro v
    have hc2 : ((S v).erase (e v)).card = 2 := by
      rw [Finset.card_erase_of_mem (he_mem v), hS_card v]
    exact Finset.card_eq_two.mp hc2
  choose aV bV hab_ne hab_eq using herase_card2
  have ha_in_er : ∀ v, aV v ∈ (S v).erase (e v) := fun v => by rw [hab_eq v]; simp
  have hb_in_er : ∀ v, bV v ∈ (S v).erase (e v) := fun v => by rw [hab_eq v]; simp
  have ha_in_S : ∀ v, aV v ∈ S v := fun v => Finset.mem_of_mem_erase (ha_in_er v)
  have hb_in_S : ∀ v, bV v ∈ S v := fun v => Finset.mem_of_mem_erase (hb_in_er v)
  have ha_ne_e : ∀ v, aV v ≠ e v := fun v => (Finset.mem_erase.mp (ha_in_er v)).1
  have hb_ne_e : ∀ v, bV v ≠ e v := fun v => (Finset.mem_erase.mp (hb_in_er v)).1
  have hS_decomp : ∀ v w, w ∈ S v ↔ (w = aV v ∨ w = bV v ∨ w = e v) := by
    intro v w
    constructor
    · intro hw
      by_cases hwe : w = e v
      · exact Or.inr (Or.inr hwe)
      · have hwer : w ∈ (S v).erase (e v) := Finset.mem_erase.mpr ⟨hwe, hw⟩
        rw [hab_eq v] at hwer
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwer
        rcases hwer with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
    · rintro (rfl | rfl | rfl)
      · exact ha_in_S v
      · exact hb_in_S v
      · exact he_mem v
  let k := Fintype.card V
  let eV : Fin k ≃ V := (Fintype.equivFin V).symm
  let mapVert (v : V) : Fin 5 → V
    | 0 => v
    | 1 => aV v
    | 2 => bV v
    | 3 => σ₀ v
    | 4 => e (σ₀ v)
  have hmap_adj : ∀ (v : V) (i j : Fin 5), TFork.Adj i j → G.Adj (mapVert v i) (mapVert v j) := by
    intro v i j hij
    have hva : G.Adj v (aV v) := (hD_adj v (aV v)).mpr (Or.inl (hS_mem_D v _ (ha_in_S v)))
    have hvb : G.Adj v (bV v) := (hD_adj v (bV v)).mpr (Or.inl (hS_mem_D v _ (hb_in_S v)))
    have hv0 : G.Adj v (σ₀ v) := (hD_adj v (σ₀ v)).mpr (Or.inl (hσ_mem 0 v))
    have h0e : G.Adj (σ₀ v) (e (σ₀ v)) :=
      (hD_adj (σ₀ v) (e (σ₀ v))).mpr (Or.inl (hS_mem_D (σ₀ v) _ (he_mem (σ₀ v))))
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> dsimp only [mapVert]
    · exact hva
    · exact hva.symm
    · exact hvb
    · exact hvb.symm
    · exact hv0
    · exact hv0.symm
    · exact h0e
    · exact h0e.symm
  let φ : Fin k → (TFork →g G) := fun idx => ⟨mapVert (eV idx), fun {i j} h => hmap_adj (eV idx) i j h⟩
  have hφ_inj : ∀ idx : Fin k, Function.Injective ⇑(φ idx) := by
    intro idx i j hij
    set v := eV idx
    have h01 : v ≠ aV v := G.ne_of_adj ((hD_adj v (aV v)).mpr (Or.inl (hS_mem_D v _ (ha_in_S v))))
    have h02 : v ≠ bV v := G.ne_of_adj ((hD_adj v (bV v)).mpr (Or.inl (hS_mem_D v _ (hb_in_S v))))
    have h03 : v ≠ σ₀ v := G.ne_of_adj ((hD_adj v (σ₀ v)).mpr (Or.inl (hσ_mem 0 v)))
    have h04 : v ≠ e (σ₀ v) := fun h => by
      have heD := hS_mem_D (σ₀ v) (e (σ₀ v)) (he_mem (σ₀ v))
      rw [← h] at heD
      exact hD_asym v (σ₀ v) ⟨hσ_mem 0 v, heD⟩
    have h12 : aV v ≠ bV v := hab_ne v
    have h13 : aV v ≠ σ₀ v := fun h => hσ0_not_S v (h ▸ ha_in_S v)
    have h14 : aV v ≠ e (σ₀ v) := fun h => he_avoid v (h ▸ ha_in_er v)
    have h23 : bV v ≠ σ₀ v := fun h => hσ0_not_S v (h ▸ hb_in_S v)
    have h24 : bV v ≠ e (σ₀ v) := fun h => he_avoid v (h ▸ hb_in_er v)
    have h34 : σ₀ v ≠ e (σ₀ v) :=
      G.ne_of_adj ((hD_adj (σ₀ v) (e (σ₀ v))).mpr (Or.inl (hS_mem_D (σ₀ v) _ (he_mem (σ₀ v)))))
    exact @fin5_injective_of_ne V (mapVert v) h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 i j hij
  have hD_sym2_inj : ∀ u₁ w₁ u₂ w₂ : V, (u₁, w₁) ∈ D → (u₂, w₂) ∈ D →
      s(u₁, w₁) = s(u₂, w₂) → u₁ = u₂ ∧ w₁ = w₂ := by
    intro u₁ w₁ u₂ w₂ h1 h2 hs
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact (hD_asym u₁ w₁ ⟨h1, h2⟩).elim
  have hdir_of_edge : ∀ (idx : Fin k) (f : Sym2 (Fin 5)), f ∈ TFork.edgeSet →
      (f = s((0 : Fin 5), 1) ∧ Sym2.map ⇑(φ idx) f = s(eV idx, aV (eV idx))) ∨
      (f = s((0 : Fin 5), 2) ∧ Sym2.map ⇑(φ idx) f = s(eV idx, bV (eV idx))) ∨
      (f = s((0 : Fin 5), 3) ∧ Sym2.map ⇑(φ idx) f = s(eV idx, σ₀ (eV idx))) ∨
      (f = s((3 : Fin 5), 4) ∧ Sym2.map ⇑(φ idx) f = s(σ₀ (eV idx), e (σ₀ (eV idx)))) := by
    intro idx f hf
    rw [TFork_edgeSet_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  refine ⟨k, φ, hφ_inj, fun ed hed => ?_⟩
  induction ed using Sym2.ind with
  | _ u w =>
    have hex_dir : ∃ x y : V, (x, y) ∈ D ∧ s(x, y) = s(u, w) := by
      rcases (hD_adj u w).mp hed with h1 | h2
      · exact ⟨u, w, h1, rfl⟩
      · exact ⟨w, u, h2, Sym2.eq_swap⟩
    obtain ⟨x, y, hxy_D, hxy_eq⟩ := hex_dir
    obtain ⟨c_idx, hc_eq⟩ := hσ_cov x y hxy_D
    have hy_cases : y = σ₀ x ∨ y ∈ S x := by
      rw [← hc_eq]
      fin_cases c_idx <;> simp [S, σ₀]
    have hex_pair : ∃ p : Fin k × Sym2 (Fin 5),
        p.2 ∈ TFork.edgeSet ∧ Sym2.map ⇑(φ p.1) p.2 = s(u, w) := by
      rcases hy_cases with h0 | hS
      · refine ⟨(eV.symm x, s(0, 3)), (TFork_edgeSet_iff _).mpr (Or.inr (Or.inr (Or.inl rfl))), ?_⟩
        change s(eV (eV.symm x), σ₀ (eV (eV.symm x))) = s(u, w)
        rw [Equiv.apply_symm_apply, ← h0, hxy_eq]
      · rcases (hS_decomp x y).mp hS with ha | hb | he_eq
        · refine ⟨(eV.symm x, s(0, 1)), (TFork_edgeSet_iff _).mpr (Or.inl rfl), ?_⟩
          change s(eV (eV.symm x), aV (eV (eV.symm x))) = s(u, w)
          rw [Equiv.apply_symm_apply, ← ha, hxy_eq]
        · refine ⟨(eV.symm x, s(0, 2)), (TFork_edgeSet_iff _).mpr (Or.inr (Or.inl rfl)), ?_⟩
          change s(eV (eV.symm x), bV (eV (eV.symm x))) = s(u, w)
          rw [Equiv.apply_symm_apply, ← hb, hxy_eq]
        · refine ⟨(eV.symm (σ₀.symm x), s(3, 4)),
                  (TFork_edgeSet_iff _).mpr (Or.inr (Or.inr (Or.inr rfl))), ?_⟩
          change s(σ₀ (eV (eV.symm (σ₀.symm x))), e (σ₀ (eV (eV.symm (σ₀.symm x))))) = s(u, w)
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← he_eq, hxy_eq]
    obtain ⟨p₀, hp₀⟩ := hex_pair
    refine ⟨p₀, hp₀, fun p hp => ?_⟩
    have hmatch : ∀ q : Fin k × Sym2 (Fin 5),
        q.2 ∈ TFork.edgeSet → Sym2.map ⇑(φ q.1) q.2 = s(u, w) →
        (q.2 = s((0 : Fin 5), 1) ∧ eV q.1 = x ∧ aV x = y) ∨
        (q.2 = s((0 : Fin 5), 2) ∧ eV q.1 = x ∧ bV x = y) ∨
        (q.2 = s((0 : Fin 5), 3) ∧ eV q.1 = x ∧ σ₀ x = y) ∨
        (q.2 = s((3 : Fin 5), 4) ∧ σ₀ (eV q.1) = x ∧ e x = y) := by
      rintro ⟨q1, q2⟩ hq_mem hq_eq
      rcases hdir_of_edge q1 q2 hq_mem with ⟨rfl, hmap⟩ | ⟨rfl, hmap⟩ | ⟨rfl, hmap⟩ | ⟨rfl, hmap⟩
      · obtain ⟨h1, h2⟩ := hD_sym2_inj (eV q1) (aV (eV q1)) x y
          (hS_mem_D _ _ (ha_in_S _)) hxy_D (hmap.symm.trans (hq_eq.trans hxy_eq.symm))
        exact Or.inl ⟨rfl, h1, h1 ▸ h2⟩
      · obtain ⟨h1, h2⟩ := hD_sym2_inj (eV q1) (bV (eV q1)) x y
          (hS_mem_D _ _ (hb_in_S _)) hxy_D (hmap.symm.trans (hq_eq.trans hxy_eq.symm))
        exact Or.inr (Or.inl ⟨rfl, h1, h1 ▸ h2⟩)
      · obtain ⟨h1, h2⟩ := hD_sym2_inj (eV q1) (σ₀ (eV q1)) x y
          (hσ_mem 0 _) hxy_D (hmap.symm.trans (hq_eq.trans hxy_eq.symm))
        exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h1 ▸ h2⟩))
      · obtain ⟨h1, h2⟩ := hD_sym2_inj (σ₀ (eV q1)) (e (σ₀ (eV q1))) x y
          (hS_mem_D _ _ (he_mem _)) hxy_D (hmap.symm.trans (hq_eq.trans hxy_eq.symm))
        exact Or.inr (Or.inr (Or.inr ⟨rfl, h1, h1 ▸ h2⟩))
    rcases hmatch p hp.1 hp.2 with ⟨hf1, hv1, hy1⟩ | ⟨hf1, hv1, hy1⟩ | ⟨hf1, hv1, hy1⟩ | ⟨hf1, hv1, hy1⟩ <;>
    rcases hmatch p₀ hp₀.1 hp₀.2 with ⟨hf2, hv2, hy2⟩ | ⟨hf2, hv2, hy2⟩ | ⟨hf2, hv2, hy2⟩ | ⟨hf2, hv2, hy2⟩
    · exact Prod.ext (eV.injective (hv1.trans hv2.symm)) (hf1.trans hf2.symm)
    · exact (hab_ne x (hy1.trans hy2.symm)).elim
    · exact (hσ0_not_S x (hy2.trans hy1.symm ▸ ha_in_S x)).elim
    · exact (ha_ne_e x (hy1.trans hy2.symm)).elim
    · exact (hab_ne x (hy2.trans hy1.symm)).elim
    · exact Prod.ext (eV.injective (hv1.trans hv2.symm)) (hf1.trans hf2.symm)
    · exact (hσ0_not_S x (hy2.trans hy1.symm ▸ hb_in_S x)).elim
    · exact (hb_ne_e x (hy1.trans hy2.symm)).elim
    · exact (hσ0_not_S x (hy1.trans hy2.symm ▸ ha_in_S x)).elim
    · exact (hσ0_not_S x (hy1.trans hy2.symm ▸ hb_in_S x)).elim
    · exact Prod.ext (eV.injective (hv1.trans hv2.symm)) (hf1.trans hf2.symm)
    · exact (hσ0_not_S x (hy1.trans hy2.symm ▸ he_mem x)).elim
    · exact (ha_ne_e x (hy2.trans hy1.symm)).elim
    · exact (hb_ne_e x (hy2.trans hy1.symm)).elim
    · exact (hσ0_not_S x (hy2.trans hy1.symm ▸ he_mem x)).elim
    · exact Prod.ext (eV.injective (σ₀.injective (hv1.trans hv2.symm))) (hf1.trans hf2.symm)

/- ## Module 2: Part2_GoodOrientation.lean -/

/- ### Section 2A: General Disjoint-Gadget Eulerian Orientation Framework -/

structure Gadget (V : Type*) where
  edges : Finset (Sym2 V)
  ports : List (V × V)
  orient : (Fin ports.length → Bool) → Finset (V × V)

def gadOut {V : Type*} [Fintype V] [DecidableEq V] (g : Gadget V)
    (b : Fin g.ports.length → Bool) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => (v, w) ∈ g.orient b)).card

def gadIn {V : Type*} [Fintype V] [DecidableEq V] (g : Gadget V)
    (b : Fin g.ports.length → Bool) (v : V) : ℕ :=
  (Finset.univ.filter (fun w => (w, v) ∈ g.orient b)).card

def portOut {V : Type*} [DecidableEq V] (g : Gadget V)
    (b : Fin g.ports.length → Bool) (v : V) : ℕ :=
  ((Finset.univ : Finset (Fin g.ports.length)).filter
    (fun i => (if b i then (g.ports.get i).1 else (g.ports.get i).2) = v)).card

def portIn {V : Type*} [DecidableEq V] (g : Gadget V)
    (b : Fin g.ports.length → Bool) (v : V) : ℕ :=
  ((Finset.univ : Finset (Fin g.ports.length)).filter
    (fun i => (if b i then (g.ports.get i).2 else (g.ports.get i).1) = v)).card

structure ValidGadget {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (g : Gadget V) : Prop where
  edges_sub : g.edges ⊆ H.edgeFinset
  ports_ne : ∀ i : Fin g.ports.length, (g.ports.get i).1 ≠ (g.ports.get i).2
  orient_iff : ∀ (b : Fin g.ports.length → Bool) (u w : V),
    s(u, w) ∈ g.edges ↔ ((u, w) ∈ g.orient b ∨ (w, u) ∈ g.orient b)
  orient_asym : ∀ (b : Fin g.ports.length → Bool) (u w : V),
    ¬ ((u, w) ∈ g.orient b ∧ (w, u) ∈ g.orient b)
  balance : ∀ (b : Fin g.ports.length → Bool) (v : V),
    gadOut g b v + portIn g b v = gadIn g b v + portOut g b v

lemma validGadget_orient_loopless {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {g : Gadget V} (hg : ValidGadget H g)
    (b : Fin g.ports.length → Bool) (v : V) : (v, v) ∉ g.orient b :=
  fun h => hg.orient_asym b v v ⟨h, h⟩

lemma validGadget_edge_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {g : Gadget V} (hg : ValidGadget H g)
    (b : Fin g.ports.length → Bool) (v : V) :
    (g.edges.filter (fun e => v ∈ e)).card = gadOut g b v + gadIn g b v := by
  dsimp [gadOut, gadIn]
  have hdisj : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ g.orient b))
      (Finset.univ.filter (fun w => (w, v) ∈ g.orient b)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hg.orient_asym b v w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
  rw [← Finset.card_union_of_disjoint hdisj]
  symm
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [Finset.mem_filter]
    have hor : (v, w) ∈ g.orient b ∨ (w, v) ∈ g.orient b := by
      rcases Finset.mem_union.mp hw with h1 | h2
      · exact Or.inl (Finset.mem_filter.mp h1).2
      · exact Or.inr (Finset.mem_filter.mp h2).2
    exact ⟨(hg.orient_iff b v w).mpr hor, Sym2.mem_mk_left v w⟩
  · intro w₁ _ w₂ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact h2
    · exact h2.trans h1
  · intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he.2
    rcases (hg.orient_iff b v w).mp he.1 with h1 | h2
    · exact ⟨w, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩), rfl⟩
    · exact ⟨w, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2⟩), rfl⟩

lemma validGadget_port_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {g : Gadget V} (hg : ValidGadget H g)
    (b : Fin g.ports.length → Bool) (v : V) :
    ((Finset.univ : Finset (Fin g.ports.length)).filter
      (fun i => (g.ports.get i).1 = v ∨ (g.ports.get i).2 = v)).card =
    portOut g b v + portIn g b v := by
  dsimp only [portOut, portIn]
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin g.ports.length)).filter
        (fun i => (if b i then (g.ports.get i).1 else (g.ports.get i).2) = v))
      ((Finset.univ : Finset (Fin g.ports.length)).filter
        (fun i => (if b i then (g.ports.get i).2 else (g.ports.get i).1) = v)) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    have e1 := (Finset.mem_filter.mp h1).2
    have e2 := (Finset.mem_filter.mp h2).2
    cases hbi : b i <;> simp only [hbi, Bool.false_eq_true, ↓reduceIte] at e1 e2
    · exact hg.ports_ne i (e2.trans e1.symm)
    · exact hg.ports_ne i (e1.trans e2.symm)
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  cases b i <;> simp [or_comm]

lemma orient_from_disjoint_gadgets {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (heven : ∀ v : V, Even (H.degree v))
    (gs : List (Gadget V))
    (hvalid : ∀ g ∈ gs, ValidGadget H g)
    (hdisj : gs.Pairwise (fun g₁ g₂ => Disjoint g₁.edges g₂.edges)) :
    ∃ (b : ∀ idx : Fin gs.length, Fin (gs.get idx).ports.length → Bool)
      (O : Finset (V × V)),
      (∀ u w, H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)) ∧
      (∀ u w, ¬ ((u, w) ∈ O ∧ (w, u) ∈ O)) ∧
      (∀ v, (Finset.univ.filter (fun w => (v, w) ∈ O)).card =
            (Finset.univ.filter (fun w => (w, v) ∈ O)).card) ∧
      (∀ (idx : Fin gs.length) (u w : V),
        s(u, w) ∈ (gs.get idx).edges → ((u, w) ∈ O ↔ (u, w) ∈ (gs.get idx).orient (b idx))) := by
  classical
  let Idx := Fin gs.length
  let hvalid_idx : ∀ idx : Idx, ValidGadget H (gs.get idx) :=
    fun idx => hvalid (gs.get idx) (List.get_mem gs idx)
  have hdisj_idx : ∀ i j : Idx, i ≠ j → Disjoint (gs.get i).edges (gs.get j).edges := by
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact List.pairwise_iff_get.mp hdisj i j hlt
    · exact (List.pairwise_iff_get.mp hdisj j i hgt).symm
  let usedEdges : Finset (Sym2 V) := (Finset.univ : Finset Idx).biUnion (fun idx => (gs.get idx).edges)
  let remEdges : Finset (Sym2 V) := H.edgeFinset \ usedEdges
  have hused_sub : usedEdges ⊆ H.edgeFinset := by
    intro e he
    obtain ⟨idx, _, hmem⟩ := Finset.mem_biUnion.mp he
    exact (hvalid_idx idx).edges_sub hmem
  have hpart_H : H.edgeFinset = remEdges ∪ usedEdges := by
    ext e
    simp only [remEdges, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun h => if hu : e ∈ usedEdges then Or.inr hu else Or.inl ⟨h, hu⟩,
           fun h => h.elim And.left (fun hu => hused_sub hu)⟩
  have hrem_disj_used : Disjoint remEdges usedEdges := Finset.sdiff_disjoint
  -- Build indexed multigraph `α := Sym2 V ⊕ (Σ idx : Idx, Fin (gs.get idx).ports.length)`
  let PortIdx := Σ idx : Idx, Fin (gs.get idx).ports.length
  let α := Sym2 V ⊕ PortIdx
  have hex_mk : ∀ e : Sym2 V, ∃ p : V × V, s(p.1, p.2) = e := fun e =>
    Sym2.ind (fun x y => ⟨(x, y), rfl⟩) e
  let symEnds (e : Sym2 V) : V × V := Classical.choose (hex_mk e)
  have hsymEnds_eq : ∀ e : Sym2 V, s((symEnds e).1, (symEnds e).2) = e :=
    fun e => Classical.choose_spec (hex_mk e)
  let ends : α → V × V
    | Sum.inl e => symEnds e
    | Sum.inr ⟨idx, p⟩ => (gs.get idx).ports.get p
  let E_rem : Finset α := remEdges.image Sum.inl
  let E_ports : Finset α := (Finset.univ : Finset PortIdx).image Sum.inr
  let E_star : Finset α := E_rem ∪ E_ports
  have hdisj_star : Disjoint E_rem E_ports := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨p, _, heq⟩ := Finset.mem_image.mp h2
    cases heq
  have hloop_star : ∀ x ∈ E_star, (ends x).1 ≠ (ends x).2 := by
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h1
      have heH : e ∈ H.edgeFinset := (Finset.mem_sdiff.mp he).1
      rw [← hsymEnds_eq e, SimpleGraph.mem_edgeFinset] at heH
      exact H.ne_of_adj heH
    · obtain ⟨⟨idx, p⟩, _, rfl⟩ := Finset.mem_image.mp h2
      exact (hvalid_idx idx).ports_ne p
  -- Degree of `v` in `H` equals `(H.edgeFinset.filter (v ∈ ·)).card`
  have hH_inc_deg : ∀ v : V, (H.edgeFinset.filter (fun e => v ∈ e)).card = H.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun e he => Classical.choose (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2)) ?_ ?_ ?_
    · intro e he
      have hspec := Classical.choose_spec (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he).2)
      have heH := (Finset.mem_filter.mp he).1
      rw [hspec, SimpleGraph.mem_edgeFinset] at heH
      exact (SimpleGraph.mem_neighborFinset H v _).mpr heH
    · intro e₁ he₁ e₂ he₂ hw
      have hs1 := Classical.choose_spec (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₁).2)
      have hs2 := Classical.choose_spec (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp he₂).2)
      rw [hs1, hs2, hw]
    · intro w hw
      have hadj : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hw
      have hmem : s(v, w) ∈ H.edgeFinset.filter (fun e => v ∈ e) :=
        Finset.mem_filter.mpr ⟨(SimpleGraph.mem_edgeFinset).mpr hadj, Sym2.mem_mk_left v w⟩
      refine ⟨s(v, w), hmem, ?_⟩
      have hs := Classical.choose_spec (Sym2.mem_iff_exists.mp (Finset.mem_filter.mp hmem).2)
      rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨_, h2⟩
      · exact h2.symm
      · exact (H.ne_of_adj hadj h2.symm).elim
  have heven_star : ∀ v : V,
      Even ((E_star.filter fun x => (ends x).1 = v ∨ (ends x).2 = v).card) := by
    intro v
    have hsp : (E_star.filter fun x => (ends x).1 = v ∨ (ends x).2 = v).card =
        (E_rem.filter fun x => (ends x).1 = v ∨ (ends x).2 = v).card +
        (E_ports.filter fun x => (ends x).1 = v ∨ (ends x).2 = v).card := by
      dsimp only [E_star]
      rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_star)]
    have hrem_card : (E_rem.filter fun x => (ends x).1 = v ∨ (ends x).2 = v).card =
        (remEdges.filter fun e => v ∈ e).card := by
      dsimp only [E_rem]
      rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inl_injective]
      congr 1; ext e
      simp only [Finset.mem_filter, ends]
      refine and_congr_right fun _ => ?_
      conv_rhs => rw [← hsymEnds_eq e, Sym2.mem_iff]
      tauto
    have hports_card : (E_ports.filter fun x => (ends x).1 = v ∨ (ends x).2 = v).card =
        ∑ idx : Idx, ((Finset.univ : Finset (Fin (gs.get idx).ports.length)).filter
          (fun p => ((gs.get idx).ports.get p).1 = v ∨ ((gs.get idx).ports.get p).2 = v)).card := by
      dsimp only [E_ports]
      rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inr_injective]
      have hsigma : ((Finset.univ : Finset PortIdx).filter
          (fun q => (ends (Sum.inr q)).1 = v ∨ (ends (Sum.inr q)).2 = v)) =
          (Finset.univ : Finset Idx).sigma (fun idx =>
            (Finset.univ : Finset (Fin (gs.get idx).ports.length)).filter
              (fun p => ((gs.get idx).ports.get p).1 = v ∨ ((gs.get idx).ports.get p).2 = v)) := by
        ext q; rcases q with ⟨idx, p⟩
        rw [Finset.mem_filter, Finset.mem_sigma]
        simp [ends]
      rw [hsigma, Finset.card_sigma]
    have hused_card : (usedEdges.filter fun e => v ∈ e).card =
        ∑ idx : Idx, ((gs.get idx).edges.filter fun e => v ∈ e).card := by
      dsimp only [usedEdges]
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      intro i _ j _ hij
      exact Finset.disjoint_filter_filter (hdisj_idx i j hij)
    have hH_split : H.degree v =
        (remEdges.filter fun e => v ∈ e).card + (usedEdges.filter fun e => v ∈ e).card := by
      rw [← hH_inc_deg v, hpart_H, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hrem_disj_used)]
    have hgad_even : ∀ idx : Idx,
        Even (((gs.get idx).edges.filter fun e => v ∈ e).card +
          ((Finset.univ : Finset (Fin (gs.get idx).ports.length)).filter
            (fun p => ((gs.get idx).ports.get p).1 = v ∨ ((gs.get idx).ports.get p).2 = v)).card) := by
      intro idx
      let b₀ : Fin (gs.get idx).ports.length → Bool := fun _ => true
      rw [validGadget_edge_deg_eq (hvalid_idx idx) b₀ v,
          validGadget_port_deg_eq (hvalid_idx idx) b₀ v]
      have hbal := (hvalid_idx idx).balance b₀ v
      exact ⟨gadIn (gs.get idx) b₀ v + portOut (gs.get idx) b₀ v, by omega⟩
    have hsum_even : Even (∑ idx : Idx,
        (((gs.get idx).edges.filter fun e => v ∈ e).card +
          ((Finset.univ : Finset (Fin (gs.get idx).ports.length)).filter
            (fun p => ((gs.get idx).ports.get p).1 = v ∨ ((gs.get idx).ports.get p).2 = v)).card)) := by
      classical
      induction (Finset.univ : Finset Idx) using Finset.induction_on with
      | empty => simp
      | @insert idx s hnot ih =>
        rw [Finset.sum_insert hnot]
        exact (hgad_even idx).add ih
    rw [Finset.sum_add_distrib] at hsum_even
    rw [hsp, hrem_card, hports_card]
    rw [hused_card] at hH_split
    rcases heven v with ⟨k₁, hk₁⟩
    rcases hsum_even with ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂ - ∑ idx : Idx, ((gs.get idx).edges.filter fun e => v ∈ e).card, ?_⟩
    omega
  obtain ⟨dir, hdir_bal⟩ :=
    multigraph_eulerian_orientation ends E_star.card E_star le_rfl hloop_star heven_star
  let b : ∀ idx : Idx, Fin (gs.get idx).ports.length → Bool :=
    fun idx p => dir (Sum.inr ⟨idx, p⟩)
  let dirEdge (e : Sym2 V) : V × V :=
    if dir (Sum.inl e) then ((symEnds e).1, (symEnds e).2) else ((symEnds e).2, (symEnds e).1)
  let O_rem : Finset (V × V) := remEdges.image dirEdge
  let O_gad : Finset (V × V) := (Finset.univ : Finset Idx).biUnion (fun idx => (gs.get idx).orient (b idx))
  let O : Finset (V × V) := O_rem ∪ O_gad
  have hO_rem_iff : ∀ u w : V, s(u, w) ∈ remEdges →
      (((u, w) ∈ O_rem ∨ (w, u) ∈ O_rem) ∧ ¬ ((u, w) ∈ O_rem ∧ (w, u) ∈ O_rem)) := by
    intro u w he
    have heH : s(u, w) ∈ H.edgeFinset := (Finset.mem_sdiff.mp he).1
    have hne_uw : u ≠ w := H.ne_of_adj ((SimpleGraph.mem_edgeFinset).mp heH)
    have hmem_iff : ∀ x y : V, (x, y) ∈ O_rem ↔
        s(x, y) ∈ remEdges ∧ dirEdge s(x, y) = (x, y) := by
      intro x y
      simp only [O_rem, Finset.mem_image]
      constructor
      · rintro ⟨e, he', hde⟩
        have hse : s(x, y) = e := by
          dsimp [dirEdge] at hde
          by_cases hd : dir (Sum.inl e)
          · rw [if_pos hd] at hde
            rcases Prod.mk.injEq _ _ _ _ ▸ hde with ⟨rfl, rfl⟩
            exact hsymEnds_eq e
          · rw [if_neg hd] at hde
            rcases Prod.mk.injEq _ _ _ _ ▸ hde with ⟨rfl, rfl⟩
            exact Sym2.eq_swap.trans (hsymEnds_eq e)
        rw [hse]; exact ⟨he', hde⟩
      · rintro ⟨he', hde⟩; exact ⟨s(x, y), he', hde⟩
    have hde_cases : dirEdge s(u, w) = (u, w) ∨ dirEdge s(u, w) = (w, u) := by
      have hs := hsymEnds_eq s(u, w)
      dsimp [dirEdge]
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (cases dir (Sum.inl s(u, w)) <;> simp [h1, h2])
    refine ⟨?_, ?_⟩
    · rcases hde_cases with h1 | h2
      · exact Or.inl ((hmem_iff u w).mpr ⟨he, h1⟩)
      · exact Or.inr ((hmem_iff w u).mpr ⟨by rwa [Sym2.eq_swap], by rwa [Sym2.eq_swap]⟩)
    · rintro ⟨h1, h2⟩
      have e1 := ((hmem_iff u w).mp h1).2
      have e2 := ((hmem_iff w u).mp h2).2
      rw [Sym2.eq_swap] at e2
      exact hne_uw (congrArg Prod.fst (e1.symm.trans e2))
  have hO_rem_sub : ∀ u w : V, (u, w) ∈ O_rem → s(u, w) ∈ remEdges := by
    intro u w hm
    obtain ⟨e, he, hde⟩ := Finset.mem_image.mp hm
    have hse : s(u, w) = e := by
      dsimp [dirEdge] at hde
      by_cases hd : dir (Sum.inl e)
      · rw [if_pos hd] at hde
        rcases Prod.mk.injEq _ _ _ _ ▸ hde with ⟨rfl, rfl⟩
        exact hsymEnds_eq e
      · rw [if_neg hd] at hde
        rcases Prod.mk.injEq _ _ _ _ ▸ hde with ⟨rfl, rfl⟩
        exact Sym2.eq_swap.trans (hsymEnds_eq e)
    rwa [hse]
  have hO_gad_sub : ∀ idx : Idx, ∀ u w : V,
      (u, w) ∈ (gs.get idx).orient (b idx) → s(u, w) ∈ (gs.get idx).edges :=
    fun idx u w hm => ((hvalid_idx idx).orient_iff (b idx) u w).mpr (Or.inl hm)
  have hdisj_O_rem_gad : Disjoint O_rem O_gad := by
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    have hr : s(u, w) ∈ remEdges := hO_rem_sub u w h1
    obtain ⟨idx, _, hg⟩ := Finset.mem_biUnion.mp h2
    have hu : s(u, w) ∈ usedEdges :=
      Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hO_gad_sub idx u w hg⟩
    exact Finset.disjoint_left.mp hrem_disj_used hr hu
  have hdisj_O_gads : ∀ i j : Idx, i ≠ j →
      Disjoint ((gs.get i).orient (b i)) ((gs.get j).orient (b j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    rintro ⟨u, w⟩ h1 h2
    exact Finset.disjoint_left.mp (hdisj_idx i j hij) (hO_gad_sub i u w h1) (hO_gad_sub j u w h2)
  refine ⟨b, O, ?_, ?_, ?_, ?_⟩
  · -- `H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)`
    intro u w
    rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hpart_H, Finset.mem_union]
    constructor
    · rintro (hr | hu)
      · rcases (hO_rem_iff u w hr).1 with h1 | h2
        · exact Or.inl (Finset.mem_union_left _ h1)
        · exact Or.inr (Finset.mem_union_left _ h2)
      · obtain ⟨idx, _, hmem⟩ := Finset.mem_biUnion.mp hu
        rcases ((hvalid_idx idx).orient_iff (b idx) u w).mp hmem with h1 | h2
        · exact Or.inl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, h1⟩))
        · exact Or.inr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, h2⟩))
    · rintro (h1 | h2)
      · rcases Finset.mem_union.mp h1 with hr | hg
        · exact Or.inl (hO_rem_sub u w hr)
        · obtain ⟨idx, _, hm⟩ := Finset.mem_biUnion.mp hg
          exact Or.inr (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hO_gad_sub idx u w hm⟩)
      · rcases Finset.mem_union.mp h2 with hr | hg
        · exact Or.inl (by rw [Sym2.eq_swap]; exact hO_rem_sub w u hr)
        · obtain ⟨idx, _, hm⟩ := Finset.mem_biUnion.mp hg
          exact Or.inr (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx,
            by rw [Sym2.eq_swap]; exact hO_gad_sub idx w u hm⟩)
  · -- Asymmetry of `O`
    rintro u w ⟨h1, h2⟩
    rcases Finset.mem_union.mp h1 with hr1 | hg1 <;> rcases Finset.mem_union.mp h2 with hr2 | hg2
    · exact (hO_rem_iff u w (hO_rem_sub u w hr1)).2 ⟨hr1, hr2⟩
    · obtain ⟨idx, _, hm2⟩ := Finset.mem_biUnion.mp hg2
      have hr : s(u, w) ∈ remEdges := hO_rem_sub u w hr1
      have hu : s(u, w) ∈ usedEdges := Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx,
        by rw [Sym2.eq_swap]; exact hO_gad_sub idx w u hm2⟩
      exact Finset.disjoint_left.mp hrem_disj_used hr hu
    · obtain ⟨idx, _, hm1⟩ := Finset.mem_biUnion.mp hg1
      have hr : s(u, w) ∈ remEdges := by rw [Sym2.eq_swap]; exact hO_rem_sub w u hr2
      have hu : s(u, w) ∈ usedEdges := Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hO_gad_sub idx u w hm1⟩
      exact Finset.disjoint_left.mp hrem_disj_used hr hu
    · obtain ⟨i, _, hmi⟩ := Finset.mem_biUnion.mp hg1
      obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp hg2
      by_cases hij : i = j
      · subst hij; exact (hvalid_idx i).orient_asym (b i) u w ⟨hmi, hmj⟩
      · exact Finset.disjoint_left.mp (hdisj_idx i j hij)
          (hO_gad_sub i u w hmi) (by rw [Sym2.eq_swap]; exact hO_gad_sub j w u hmj)
  · -- Eulerian balance `out(O, v) = in(O, v)`
    intro v
    have hO_out_split : (Finset.univ.filter fun w => (v, w) ∈ O).card =
        (Finset.univ.filter fun w => (v, w) ∈ O_rem).card + ∑ idx : Idx, gadOut (gs.get idx) (b idx) v := by
      have hu1 : Finset.univ.filter (fun w => (v, w) ∈ O) =
          Finset.univ.filter (fun w => (v, w) ∈ O_rem) ∪ Finset.univ.filter (fun w => (v, w) ∈ O_gad) := by
        ext w; simp [O]
      have hd1 : Disjoint (Finset.univ.filter fun w => (v, w) ∈ O_rem)
          (Finset.univ.filter fun w => (v, w) ∈ O_gad) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact Finset.disjoint_left.mp hdisj_O_rem_gad (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hu2 : Finset.univ.filter (fun w => (v, w) ∈ O_gad) =
          (Finset.univ : Finset Idx).biUnion (fun idx => Finset.univ.filter fun w => (v, w) ∈ (gs.get idx).orient (b idx)) := by
        ext w; simp [O_gad]
      rw [hu1, Finset.card_union_of_disjoint hd1, hu2, Finset.card_biUnion]
      · rfl
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact Finset.disjoint_left.mp (hdisj_O_gads i j hij) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hO_in_split : (Finset.univ.filter fun w => (w, v) ∈ O).card =
        (Finset.univ.filter fun w => (w, v) ∈ O_rem).card + ∑ idx : Idx, gadIn (gs.get idx) (b idx) v := by
      have hu1 : Finset.univ.filter (fun w => (w, v) ∈ O) =
          Finset.univ.filter (fun w => (w, v) ∈ O_rem) ∪ Finset.univ.filter (fun w => (w, v) ∈ O_gad) := by
        ext w; simp [O]
      have hd1 : Disjoint (Finset.univ.filter fun w => (w, v) ∈ O_rem)
          (Finset.univ.filter fun w => (w, v) ∈ O_gad) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact Finset.disjoint_left.mp hdisj_O_rem_gad (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hu2 : Finset.univ.filter (fun w => (w, v) ∈ O_gad) =
          (Finset.univ : Finset Idx).biUnion (fun idx => Finset.univ.filter fun w => (w, v) ∈ (gs.get idx).orient (b idx)) := by
        ext w; simp [O_gad]
      rw [hu1, Finset.card_union_of_disjoint hd1, hu2, Finset.card_biUnion]
      · rfl
      · intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro w h1 h2
        exact Finset.disjoint_left.mp (hdisj_O_gads i j hij) (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hrem_out_eq : (E_rem.filter fun x => (if dir x then (ends x).1 else (ends x).2) = v).card =
        (Finset.univ.filter fun w => (v, w) ∈ O_rem).card := by
      dsimp only [E_rem]
      rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inl_injective]
      refine Finset.card_bij (fun e _ => (dirEdge e).2) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfst : (dirEdge e).1 = v := by
          dsimp [dirEdge]; cases hd : dir (Sum.inl e) <;> simpa [ends, hd] using he.2
        have hmem : dirEdge e ∈ O_rem := Finset.mem_image.mpr ⟨e, he.1, rfl⟩
        rwa [← Prod.eta (dirEdge e), hfst] at hmem
      · intro e₁ he₁ e₂ he₂ hw
        rw [Finset.mem_filter] at he₁ he₂
        have hf1 : (dirEdge e₁).1 = v := by dsimp [dirEdge]; cases hd : dir (Sum.inl e₁) <;> simpa [ends, hd] using he₁.2
        have hf2 : (dirEdge e₂).1 = v := by dsimp [dirEdge]; cases hd : dir (Sum.inl e₂) <;> simpa [ends, hd] using he₂.2
        have hse : ∀ e, s((dirEdge e).1, (dirEdge e).2) = e := fun e => by
          dsimp [dirEdge]
          cases dir (Sum.inl e)
          · exact Sym2.eq_swap.trans (hsymEnds_eq e)
          · exact hsymEnds_eq e
        rw [← hse e₁, ← hse e₂, hf1, hf2, hw]
      · intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨e, he, hde⟩ := Finset.mem_image.mp hw.2
        refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, congrArg Prod.snd hde⟩
        have hf : (dirEdge e).1 = v := congrArg Prod.fst hde
        dsimp [dirEdge] at hf
        cases hd : dir (Sum.inl e) <;> simpa [ends, hd] using hf
    have hrem_in_eq : (E_rem.filter fun x => (if dir x then (ends x).2 else (ends x).1) = v).card =
        (Finset.univ.filter fun w => (w, v) ∈ O_rem).card := by
      dsimp only [E_rem]
      rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inl_injective]
      refine Finset.card_bij (fun e _ => (dirEdge e).1) ?_ ?_ ?_
      · intro e he
        rw [Finset.mem_filter] at he ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        have hsnd : (dirEdge e).2 = v := by
          dsimp [dirEdge]; cases hd : dir (Sum.inl e) <;> simpa [ends, hd] using he.2
        have hmem : dirEdge e ∈ O_rem := Finset.mem_image.mpr ⟨e, he.1, rfl⟩
        rwa [← Prod.eta (dirEdge e), hsnd] at hmem
      · intro e₁ he₁ e₂ he₂ hw
        rw [Finset.mem_filter] at he₁ he₂
        have hs1 : (dirEdge e₁).2 = v := by dsimp [dirEdge]; cases hd : dir (Sum.inl e₁) <;> simpa [ends, hd] using he₁.2
        have hs2 : (dirEdge e₂).2 = v := by dsimp [dirEdge]; cases hd : dir (Sum.inl e₂) <;> simpa [ends, hd] using he₂.2
        have hse : ∀ e, s((dirEdge e).1, (dirEdge e).2) = e := fun e => by
          dsimp [dirEdge]
          cases dir (Sum.inl e)
          · exact Sym2.eq_swap.trans (hsymEnds_eq e)
          · exact hsymEnds_eq e
        rw [← hse e₁, ← hse e₂, hs1, hs2, hw]
      · intro w hw
        rw [Finset.mem_filter] at hw
        obtain ⟨e, he, hde⟩ := Finset.mem_image.mp hw.2
        refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩, congrArg Prod.fst hde⟩
        have hs : (dirEdge e).2 = v := congrArg Prod.snd hde
        dsimp [dirEdge] at hs
        cases hd : dir (Sum.inl e) <;> simpa [ends, hd] using hs
    have hports_out_eq : (E_ports.filter fun x => (if dir x then (ends x).1 else (ends x).2) = v).card =
        ∑ idx : Idx, portOut (gs.get idx) (b idx) v := by
      dsimp only [E_ports, portOut]
      rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inr_injective]
      have hsigma : ((Finset.univ : Finset PortIdx).filter
          (fun q => (if dir (Sum.inr q) then (ends (Sum.inr q)).1 else (ends (Sum.inr q)).2) = v)) =
          (Finset.univ : Finset Idx).sigma (fun idx =>
            (Finset.univ : Finset (Fin (gs.get idx).ports.length)).filter
              (fun p => (if b idx p then ((gs.get idx).ports.get p).1 else ((gs.get idx).ports.get p).2) = v)) := by
        ext q; rcases q with ⟨idx, p⟩
        rw [Finset.mem_filter, Finset.mem_sigma]
        simp [ends, b]
      rw [hsigma, Finset.card_sigma]
    have hports_in_eq : (E_ports.filter fun x => (if dir x then (ends x).2 else (ends x).1) = v).card =
        ∑ idx : Idx, portIn (gs.get idx) (b idx) v := by
      dsimp only [E_ports, portIn]
      rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inr_injective]
      have hsigma : ((Finset.univ : Finset PortIdx).filter
          (fun q => (if dir (Sum.inr q) then (ends (Sum.inr q)).2 else (ends (Sum.inr q)).1) = v)) =
          (Finset.univ : Finset Idx).sigma (fun idx =>
            (Finset.univ : Finset (Fin (gs.get idx).ports.length)).filter
              (fun p => (if b idx p then ((gs.get idx).ports.get p).2 else ((gs.get idx).ports.get p).1) = v)) := by
        ext q; rcases q with ⟨idx, p⟩
        rw [Finset.mem_filter, Finset.mem_sigma]
        simp [ends, b]
      rw [hsigma, Finset.card_sigma]
    have hstar_v := hdir_bal v
    dsimp only [E_star] at hstar_v
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_star),
        Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj_star),
        hrem_out_eq, hports_out_eq, hrem_in_eq, hports_in_eq] at hstar_v
    have hsum_bal : ∑ idx : Idx, gadOut (gs.get idx) (b idx) v + ∑ idx : Idx, portIn (gs.get idx) (b idx) v =
        ∑ idx : Idx, gadIn (gs.get idx) (b idx) v + ∑ idx : Idx, portOut (gs.get idx) (b idx) v := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun idx _ => (hvalid_idx idx).balance (b idx) v
    rw [hO_out_split, hO_in_split]
    omega
  · -- Local agreement on `(gs.get idx).edges`
    intro idx u w hmem
    constructor
    · intro hO
      rcases Finset.mem_union.mp hO with hr | hg
      · exfalso
        have hu : s(u, w) ∈ usedEdges := Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hmem⟩
        exact Finset.disjoint_left.mp hrem_disj_used (hO_rem_sub u w hr) hu
      · obtain ⟨j, _, hmj⟩ := Finset.mem_biUnion.mp hg
        by_cases hij : j = idx
        · subst hij; exact hmj
        · exfalso
          exact Finset.disjoint_left.mp (hdisj_idx j idx hij) (hO_gad_sub j u w hmj) hmem
    · intro hgad
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨idx, Finset.mem_univ idx, hgad⟩)

/- ### Section 2B: Degree Helpers and the Concrete Orbit Gadgets -/

lemma card_out_empty {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (Finset.univ.filter (fun w : V => (v, w) ∈ (∅ : Finset (V × V)))).card = 0 := by
  simp

lemma card_in_empty {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    (Finset.univ.filter (fun w : V => (w, v) ∈ (∅ : Finset (V × V)))).card = 0 := by
  simp

lemma card_out_insert {V : Type*} [Fintype V] [DecidableEq V]
    (p : V × V) (S : Finset (V × V)) (hp : p ∉ S) (v : V) :
    (Finset.univ.filter (fun w : V => (v, w) ∈ insert p S)).card =
      (if p.1 = v then 1 else 0) + (Finset.univ.filter (fun w : V => (v, w) ∈ S)).card := by
  by_cases h1 : p.1 = v
  · have hset : Finset.univ.filter (fun w : V => (v, w) ∈ insert p S) =
        insert p.2 (Finset.univ.filter (fun w : V => (v, w) ∈ S)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.ext_iff]
      rw [← h1]
      exact ⟨fun h => h.elim (fun ⟨_, hw⟩ => Or.inl hw) Or.inr,
             fun h => h.elim (fun hw => Or.inl ⟨rfl, hw⟩) Or.inr⟩
    have hnot : p.2 ∉ Finset.univ.filter (fun w : V => (v, w) ∈ S) := by
      intro hm
      have hmem := (Finset.mem_filter.mp hm).2
      rw [← h1, Prod.mk.eta] at hmem
      exact hp hmem
    rw [if_pos h1, hset, Finset.card_insert_of_notMem hnot, Nat.add_comm]
  · have hset : Finset.univ.filter (fun w : V => (v, w) ∈ insert p S) =
        Finset.univ.filter (fun w : V => (v, w) ∈ S) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.ext_iff]
      exact ⟨fun h => h.elim (fun ⟨hv, _⟩ => absurd hv.symm h1) id, Or.inr⟩
    rw [if_neg h1, Nat.zero_add, hset]

lemma card_in_insert {V : Type*} [Fintype V] [DecidableEq V]
    (p : V × V) (S : Finset (V × V)) (hp : p ∉ S) (v : V) :
    (Finset.univ.filter (fun w : V => (w, v) ∈ insert p S)).card =
      (if p.2 = v then 1 else 0) + (Finset.univ.filter (fun w : V => (w, v) ∈ S)).card := by
  by_cases h2 : p.2 = v
  · have hset : Finset.univ.filter (fun w : V => (w, v) ∈ insert p S) =
        insert p.1 (Finset.univ.filter (fun w : V => (w, v) ∈ S)) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.ext_iff]
      rw [← h2]
      exact ⟨fun h => h.elim (fun ⟨hw, _⟩ => Or.inl hw) Or.inr,
             fun h => h.elim (fun hw => Or.inl ⟨hw, rfl⟩) Or.inr⟩
    have hnot : p.1 ∉ Finset.univ.filter (fun w : V => (w, v) ∈ S) := by
      intro hm
      have hmem := (Finset.mem_filter.mp hm).2
      rw [← h2, Prod.mk.eta] at hmem
      exact hp hmem
    rw [if_pos h2, hset, Finset.card_insert_of_notMem hnot, Nat.add_comm]
  · have hset : Finset.univ.filter (fun w : V => (w, v) ∈ insert p S) =
        Finset.univ.filter (fun w : V => (w, v) ∈ S) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.ext_iff]
      exact ⟨fun h => h.elim (fun ⟨_, hv⟩ => absurd hv.symm h2) id, Or.inr⟩
    rw [if_neg h2, Nat.zero_add, hset]

lemma card_out_image_of_injective {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {f g : ι → V}
    (hinj : Function.Injective (fun i => (f i, g i))) (v : V) :
    (Finset.univ.filter (fun w : V => (v, w) ∈ Finset.univ.image (fun i => (f i, g i)))).card =
      ((Finset.univ : Finset ι).filter (fun i => f i = v)).card := by
  symm
  refine Finset.card_bij (fun i _ => g i) ?_ ?_ ?_
  · intro i hi
    have hfi : f i = v := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hfi]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  · intro i₁ h1 i₂ h2 hg
    have hf1 : f i₁ = v := (Finset.mem_filter.mp h1).2
    have hf2 : f i₂ = v := (Finset.mem_filter.mp h2).2
    exact hinj (Prod.ext (hf1.trans hf2.symm) hg)
  · intro w hw
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, congrArg Prod.fst heq⟩, congrArg Prod.snd heq⟩

lemma card_in_image_of_injective {V ι : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [DecidableEq ι] {f g : ι → V}
    (hinj : Function.Injective (fun i => (f i, g i))) (v : V) :
    (Finset.univ.filter (fun w : V => (w, v) ∈ Finset.univ.image (fun i => (f i, g i)))).card =
      ((Finset.univ : Finset ι).filter (fun i => g i = v)).card := by
  symm
  refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
  · intro i hi
    have hgi : g i = v := (Finset.mem_filter.mp hi).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [← hgi]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  · intro i₁ h1 i₂ h2 hf
    have hg1 : g i₁ = v := (Finset.mem_filter.mp h1).2
    have hg2 : g i₂ = v := (Finset.mem_filter.mp h2).2
    exact hinj (Prod.ext hf (hg1.trans hg2.symm))
  · intro w hw
    obtain ⟨i, _, heq⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).2
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, congrArg Prod.snd heq⟩, congrArg Prod.fst heq⟩

lemma card_out_singleton {V : Type*} [Fintype V] [DecidableEq V] (p : V × V) (v : V) :
    (Finset.univ.filter (fun w : V => (v, w) ∈ ({p} : Finset (V × V)))).card =
      if p.1 = v then 1 else 0 := by
  have h : ({p} : Finset (V × V)) = insert p ∅ := rfl
  rw [h, card_out_insert p ∅ (by simp), card_out_empty, Nat.add_zero]

lemma card_in_singleton {V : Type*} [Fintype V] [DecidableEq V] (p : V × V) (v : V) :
    (Finset.univ.filter (fun w : V => (w, v) ∈ ({p} : Finset (V × V)))).card =
      if p.2 = v then 1 else 0 := by
  have h : ({p} : Finset (V × V)) = insert p ∅ := rfl
  rw [h, card_in_insert p ∅ (by simp), card_in_empty, Nat.add_zero]

lemma portOut_nil {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (orient : (Fin ([] : List (V × V)).length → Bool) → Finset (V × V))
    (b : Fin ([] : List (V × V)).length → Bool) (v : V) :
    portOut ⟨edges, [], orient⟩ b v = 0 := by
  dsimp [portOut]; rfl

lemma portIn_nil {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (orient : (Fin ([] : List (V × V)).length → Bool) → Finset (V × V))
    (b : Fin ([] : List (V × V)).length → Bool) (v : V) :
    portIn ⟨edges, [], orient⟩ b v = 0 := by
  dsimp [portIn]; rfl

lemma portOut_singleton {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (p : V × V) (orient : (Fin [p].length → Bool) → Finset (V × V))
    (b : Fin [p].length → Bool) (v : V) :
    portOut ⟨edges, [p], orient⟩ b v =
      if (if b ⟨0, Nat.zero_lt_succ 0⟩ then p.1 else p.2) = v then 1 else 0 := by
  dsimp only [portOut]
  let i0 : Fin [p].length := ⟨0, Nat.zero_lt_succ 0⟩
  have huniv : (Finset.univ : Finset (Fin [p].length)) = {i0} := by
    ext i; fin_cases i; rfl
  rw [huniv, Finset.filter_singleton]
  change (if (if b i0 then p.1 else p.2) = v then ({i0} : Finset (Fin [p].length)) else ∅).card =
    if (if b i0 then p.1 else p.2) = v then 1 else 0
  split_ifs <;> rfl

lemma portIn_singleton {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (p : V × V) (orient : (Fin [p].length → Bool) → Finset (V × V))
    (b : Fin [p].length → Bool) (v : V) :
    portIn ⟨edges, [p], orient⟩ b v =
      if (if b ⟨0, Nat.zero_lt_succ 0⟩ then p.2 else p.1) = v then 1 else 0 := by
  dsimp only [portIn]
  let i0 : Fin [p].length := ⟨0, Nat.zero_lt_succ 0⟩
  have huniv : (Finset.univ : Finset (Fin [p].length)) = {i0} := by
    ext i; fin_cases i; rfl
  rw [huniv, Finset.filter_singleton]
  change (if (if b i0 then p.2 else p.1) = v then ({i0} : Finset (Fin [p].length)) else ∅).card =
    if (if b i0 then p.2 else p.1) = v then 1 else 0
  split_ifs <;> rfl

lemma portOut_pair {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (p₀ p₁ : V × V) (orient : (Fin [p₀, p₁].length → Bool) → Finset (V × V))
    (b : Fin [p₀, p₁].length → Bool) (v : V) :
    portOut ⟨edges, [p₀, p₁], orient⟩ b v =
      (if (if b ⟨0, Nat.zero_lt_succ 1⟩ then p₀.1 else p₀.2) = v then 1 else 0) +
      (if (if b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ then p₁.1 else p₁.2) = v then 1 else 0) := by
  dsimp only [portOut]
  let i0 : Fin [p₀, p₁].length := ⟨0, Nat.zero_lt_succ 1⟩
  let i1 : Fin [p₀, p₁].length := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have huniv : (Finset.univ : Finset (Fin [p₀, p₁].length)) = {i0, i1} := by
    ext i; fin_cases i <;> simp [i0, i1]
  have hne01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  rw [huniv, Finset.filter_insert, Finset.filter_singleton]
  by_cases h0 : (if b i0 then (List.get [p₀, p₁] i0).1 else (List.get [p₀, p₁] i0).2) = v <;>
  by_cases h1 : (if b i1 then (List.get [p₀, p₁] i1).1 else (List.get [p₀, p₁] i1).2) = v
  · rw [if_pos h0, if_pos h1]
    have h0' : (if b i0 then p₀.1 else p₀.2) = v := h0
    have h1' : (if b i1 then p₁.1 else p₁.2) = v := h1
    rw [if_pos h0', if_pos h1', Finset.card_pair hne01]
  · rw [if_pos h0, if_neg h1]
    have h0' : (if b i0 then p₀.1 else p₀.2) = v := h0
    have h1' : ¬ ((if b i1 then p₁.1 else p₁.2) = v) := h1
    rw [if_pos h0', if_neg h1', Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
  · rw [if_neg h0, if_pos h1]
    have h0' : ¬ ((if b i0 then p₀.1 else p₀.2) = v) := h0
    have h1' : (if b i1 then p₁.1 else p₁.2) = v := h1
    rw [if_neg h0', if_pos h1', Finset.card_singleton]
  · rw [if_neg h0, if_neg h1]
    have h0' : ¬ ((if b i0 then p₀.1 else p₀.2) = v) := h0
    have h1' : ¬ ((if b i1 then p₁.1 else p₁.2) = v) := h1
    rw [if_neg h0', if_neg h1', Finset.card_empty]

lemma portIn_pair {V : Type*} [DecidableEq V] (edges : Finset (Sym2 V))
    (p₀ p₁ : V × V) (orient : (Fin [p₀, p₁].length → Bool) → Finset (V × V))
    (b : Fin [p₀, p₁].length → Bool) (v : V) :
    portIn ⟨edges, [p₀, p₁], orient⟩ b v =
      (if (if b ⟨0, Nat.zero_lt_succ 1⟩ then p₀.2 else p₀.1) = v then 1 else 0) +
      (if (if b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ then p₁.2 else p₁.1) = v then 1 else 0) := by
  dsimp only [portIn]
  let i0 : Fin [p₀, p₁].length := ⟨0, Nat.zero_lt_succ 1⟩
  let i1 : Fin [p₀, p₁].length := ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩
  have huniv : (Finset.univ : Finset (Fin [p₀, p₁].length)) = {i0, i1} := by
    ext i; fin_cases i <;> simp [i0, i1]
  have hne01 : i0 ≠ i1 := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  rw [huniv, Finset.filter_insert, Finset.filter_singleton]
  by_cases h0 : (if b i0 then (List.get [p₀, p₁] i0).2 else (List.get [p₀, p₁] i0).1) = v <;>
  by_cases h1 : (if b i1 then (List.get [p₀, p₁] i1).2 else (List.get [p₀, p₁] i1).1) = v
  · rw [if_pos h0, if_pos h1]
    have h0' : (if b i0 then p₀.2 else p₀.1) = v := h0
    have h1' : (if b i1 then p₁.2 else p₁.1) = v := h1
    rw [if_pos h0', if_pos h1', Finset.card_pair hne01]
  · rw [if_pos h0, if_neg h1]
    have h0' : (if b i0 then p₀.2 else p₀.1) = v := h0
    have h1' : ¬ ((if b i1 then p₁.2 else p₁.1) = v) := h1
    rw [if_pos h0', if_neg h1', Finset.card_insert_of_notMem (Finset.notMem_empty _), Finset.card_empty]
  · rw [if_neg h0, if_pos h1]
    have h0' : ¬ ((if b i0 then p₀.2 else p₀.1) = v) := h0
    have h1' : (if b i1 then p₁.2 else p₁.1) = v := h1
    rw [if_neg h0', if_pos h1', Finset.card_singleton]
  · rw [if_neg h0, if_neg h1]
    have h0' : ¬ ((if b i0 then p₀.2 else p₀.1) = v) := h0
    have h1' : ¬ ((if b i1 then p₁.2 else p₁.1) = v) := h1
    rw [if_neg h0', if_neg h1', Finset.card_empty]

/- 1. `gadgetP2 u v w`: trapped `P₂` `(u - v - w)` with virtual port `(u, w)` -/
def gadgetP2 {V : Type*} [DecidableEq V] (u v w : V) : Gadget V where
  edges := {s(u, v), s(v, w)}
  ports := [(u, w)]
  orient b := if b ⟨0, Nat.zero_lt_succ 0⟩ then {(u, v), (v, w)} else {(w, v), (v, u)}

lemma valid_gadgetP2 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {u v w : V}
    (huv : H.Adj u v) (hvw : H.Adj v w) (huw_ne : u ≠ w) :
    ValidGadget H (gadgetP2 u v w) := by
  have huv_ne : u ≠ v := H.ne_of_adj huv
  have hvw_ne : v ≠ w := H.ne_of_adj hvw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [gadgetP2, Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl
    · exact huv
    · exact hvw
  · dsimp only [gadgetP2]; intro i; fin_cases i; exact huw_ne
  · dsimp only [gadgetP2]; intro b x y
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · rw [if_pos hb]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]; tauto
    · rw [if_neg hb]
      simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]; tauto
  · dsimp only [gadgetP2]; intro b x y
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · rw [if_pos hb]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;> simp_all
    · rw [if_neg hb]
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      rintro ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;> simp_all
  · dsimp only [gadgetP2]; intro b x
    rw [portOut_singleton, portIn_singleton]
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · simp only [gadOut, gadIn, hb, ↓reduceIte]
      have hn : (u, v) ∉ ({(v, w)} : Finset (V × V)) := by simp [huv_ne]
      rw [card_out_insert (u, v) {(v, w)} hn, card_out_singleton,
          card_in_insert (u, v) {(v, w)} hn, card_in_singleton]
      by_cases hxu : u = x <;> by_cases hxv : v = x <;> by_cases hxw : w = x <;> simp [hxu, hxv, hxw]
    · simp only [gadOut, gadIn, hb, Bool.false_eq_true, ↓reduceIte]
      have hn : (w, v) ∉ ({(v, u)} : Finset (V × V)) := by simp [hvw_ne.symm]
      rw [card_out_insert (w, v) {(v, u)} hn, card_out_singleton,
          card_in_insert (w, v) {(v, u)} hn, card_in_singleton]
      by_cases hxu : u = x <;> by_cases hxv : v = x <;> by_cases hxw : w = x <;> simp [hxu, hxv, hxw]

/- 2. `gadgetK3 u v w`: trapped triangle OR length-1 open chain `(u - v - w - u)` (`0` ports) -/
def gadgetK3 {V : Type*} [DecidableEq V] (u v w : V) : Gadget V where
  edges := {s(u, v), s(v, w), s(w, u)}
  ports := []
  orient _ := {(u, v), (v, w), (w, u)}

lemma valid_gadgetK3 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {u v w : V}
    (huv : H.Adj u v) (hvw : H.Adj v w) (hwu : H.Adj w u) :
    ValidGadget H (gadgetK3 u v w) := by
  have huv_ne : u ≠ v := H.ne_of_adj huv
  have hvw_ne : v ≠ w := H.ne_of_adj hvw
  have hwu_ne : w ≠ u := H.ne_of_adj hwu
  refine ⟨?_, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
  · intro e he
    simp only [gadgetK3, Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl | rfl
    · exact huv
    · exact hvw
    · exact hwu
  · dsimp only [gadgetK3]; intro b x y
    simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
    tauto
  · dsimp only [gadgetK3]; intro b x y
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rintro ⟨⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩, ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ <;> simp_all
  · dsimp only [gadgetK3]; intro b x
    rw [portOut_nil, portIn_nil]
    dsimp only [gadOut, gadIn]
    have hn1 : (u, v) ∉ ({(v, w), (w, u)} : Finset (V × V)) := by simp [huv_ne, hwu_ne.symm]
    have hn2 : (v, w) ∉ ({(w, u)} : Finset (V × V)) := by simp [hvw_ne]
    rw [card_out_insert (u, v) _ hn1, card_out_insert (v, w) _ hn2, card_out_singleton,
        card_in_insert (u, v) _ hn1, card_in_insert (v, w) _ hn2, card_in_singleton]
    by_cases hxu : u = x <;> by_cases hxv : v = x <;> by_cases hxw : w = x <;> simp [hxu, hxv, hxw]

/- 3. `gadgetCycle4_1 d₀ d₁ a₀ a₁`: 4-cycle `(d₀ - a₀ - d₁ - a₁ - d₀)` + single chord `(d₀, d₁)` -/
def gadgetCycle4_1 {V : Type*} [DecidableEq V] (d₀ d₁ a₀ a₁ : V) : Gadget V where
  edges := {s(d₀, d₁), s(d₀, a₀), s(a₀, d₁), s(d₀, a₁), s(a₁, d₁)}
  ports := [(d₀, d₁)]
  orient b :=
    let d := if b ⟨0, Nat.zero_lt_succ 0⟩ then d₀ else d₁
    let d' := if b ⟨0, Nat.zero_lt_succ 0⟩ then d₁ else d₀
    {(d', d), (d, a₀), (a₀, d'), (d, a₁), (a₁, d')}

lemma sym2_five_orient_iff {V : Type*} [DecidableEq V] (d d' a₀ a₁ x y : V) :
    s(x, y) ∈ ({s(d, d'), s(d, a₀), s(a₀, d'), s(d, a₁), s(a₁, d')} : Finset (Sym2 V)) ↔
      ((x, y) ∈ ({(d', d), (d, a₀), (a₀, d'), (d, a₁), (a₁, d')} : Finset (V × V)) ∨
       (y, x) ∈ ({(d', d), (d, a₀), (a₀, d'), (d, a₁), (a₁, d')} : Finset (V × V))) := by
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h <;>
    (rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  · rintro (h | h) <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
     rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
       simp [Sym2.eq_swap])

lemma sym2_six_orient_iff {V : Type*} [DecidableEq V] (a a' d d' x y : V) :
    s(x, y) ∈ ({s(a, a'), s(d, d'), s(d, a), s(a, d'), s(d, a'), s(a', d')} : Finset (Sym2 V)) ↔
      ((x, y) ∈ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)) ∨
       (y, x) ∈ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V))) := by
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h <;>
    (rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
  · rintro (h | h) <;>
    (simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
     rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
       simp [Sym2.eq_swap])

lemma valid_gadgetCycle4_1 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {d₀ d₁ a₀ a₁ : V}
    (ha₀a₁ : a₀ ≠ a₁)
    (hdd : H.Adj d₀ d₁) (hd₀a₀ : H.Adj d₀ a₀) (ha₀d₁ : H.Adj a₀ d₁)
    (hd₀a₁ : H.Adj d₀ a₁) (ha₁d₁ : H.Adj a₁ d₁) :
    ValidGadget H (gadgetCycle4_1 d₀ d₁ a₀ a₁) := by
  have hd₀d₁ : d₀ ≠ d₁ := H.ne_of_adj hdd
  have hd₀a₀_ne : d₀ ≠ a₀ := H.ne_of_adj hd₀a₀
  have ha₀d₁_ne : a₀ ≠ d₁ := H.ne_of_adj ha₀d₁
  have hd₀a₁_ne : d₀ ≠ a₁ := H.ne_of_adj hd₀a₁
  have ha₁d₁_ne : a₁ ≠ d₁ := H.ne_of_adj ha₁d₁
  have hfive : ∀ (d d' : V), d ≠ d' → d ≠ a₀ → d' ≠ a₀ → d ≠ a₁ → d' ≠ a₁ →
      (∀ x y : V, ¬ ((x, y) ∈ ({(d', d), (d, a₀), (a₀, d'), (d, a₁), (a₁, d')} : Finset (V × V)) ∧
                     (y, x) ∈ ({(d', d), (d, a₀), (a₀, d'), (d, a₁), (a₁, d')} : Finset (V × V)))) ∧
      (∀ x : V,
        (Finset.univ.filter (fun w => (x, w) ∈ ({(d', d), (d, a₀), (a₀, d'), (d, a₁), (a₁, d')} : Finset (V × V)))).card +
          (if d' = x then 1 else 0) =
        (Finset.univ.filter (fun w => (w, x) ∈ ({(d', d), (d, a₀), (a₀, d'), (d, a₁), (a₁, d')} : Finset (V × V)))).card +
          (if d = x then 1 else 0)) := by
    intro d d' hdd' hda0 hd'a0 hda1 hd'a1
    have hn1 : (d', d) ∉ ({(d, a₀), (a₀, d'), (d, a₁), (a₁, d')} : Finset (V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hdd' h.1.symm, fun h => hd'a0 h.1, fun h => hdd' h.1.symm, fun h => hd'a1 h.1⟩
    have hn2 : (d, a₀) ∉ ({(a₀, d'), (d, a₁), (a₁, d')} : Finset (V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hda0 h.1, fun h => ha₀a₁ h.2, fun h => hda1 h.1⟩
    have hn3 : (a₀, d') ∉ ({(d, a₁), (a₁, d')} : Finset (V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hda0 h.1.symm, fun h => ha₀a₁ h.1⟩
    have hn4 : (d, a₁) ∉ ({(a₁, d')} : Finset (V × V)) := by
      simp [hda1]
    refine ⟨?_, ?_⟩
    · intro x y ⟨h1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        simp_all
    · intro x
      rw [card_out_insert _ _ hn1, card_out_insert _ _ hn2, card_out_insert _ _ hn3,
          card_out_insert _ _ hn4, card_out_singleton,
          card_in_insert _ _ hn1, card_in_insert _ _ hn2, card_in_insert _ _ hn3,
          card_in_insert _ _ hn4, card_in_singleton]
      by_cases h1 : d = x <;> by_cases h2 : d' = x <;>
      by_cases h3 : a₀ = x <;> by_cases h4 : a₁ = x <;>
        simp [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [gadgetCycle4_1, Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact hdd
    · exact hd₀a₀
    · exact ha₀d₁
    · exact hd₀a₁
    · exact ha₁d₁
  · dsimp only [gadgetCycle4_1]; intro i; fin_cases i; exact hd₀d₁
  · dsimp only [gadgetCycle4_1]; intro b x y
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · rw [if_pos hb, if_pos hb]
      exact sym2_five_orient_iff d₀ d₁ a₀ a₁ x y
    · rw [if_neg hb, if_neg hb]
      have hset : ({s(d₀, d₁), s(d₀, a₀), s(a₀, d₁), s(d₀, a₁), s(a₁, d₁)} : Finset (Sym2 V)) =
          {s(d₁, d₀), s(d₁, a₀), s(a₀, d₀), s(d₁, a₁), s(a₁, d₀)} := by
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [Sym2.eq_swap (a := d₀) (b := d₁), Sym2.eq_swap (a := a₀) (b := d₁),
            Sym2.eq_swap (a := d₀) (b := a₀), Sym2.eq_swap (a := a₁) (b := d₁),
            Sym2.eq_swap (a := d₀) (b := a₁)]
        tauto
      rw [hset]
      exact sym2_five_orient_iff d₁ d₀ a₀ a₁ x y
  · dsimp only [gadgetCycle4_1]; intro b x y
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · rw [if_pos hb, if_pos hb]
      exact (hfive d₀ d₁ hd₀d₁ hd₀a₀_ne ha₀d₁_ne.symm hd₀a₁_ne ha₁d₁_ne.symm).1 x y
    · rw [if_neg hb, if_neg hb]
      exact (hfive d₁ d₀ hd₀d₁.symm ha₀d₁_ne.symm hd₀a₀_ne ha₁d₁_ne.symm hd₀a₁_ne).1 x y
  · dsimp only [gadgetCycle4_1]; intro b x
    rw [portOut_singleton, portIn_singleton]
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · simp only [gadOut, gadIn, hb, ↓reduceIte]
      exact (hfive d₀ d₁ hd₀d₁ hd₀a₀_ne ha₀d₁_ne.symm hd₀a₁_ne ha₁d₁_ne.symm).2 x
    · simp only [gadOut, gadIn, hb, Bool.false_eq_true, ↓reduceIte]
      exact (hfive d₁ d₀ hd₀d₁.symm ha₀d₁_ne.symm hd₀a₀_ne ha₁d₁_ne.symm hd₀a₁_ne).2 x

/- 4. `gadgetK4 d₀ d₁ a₀ a₁`: trapped `K₄` on 4-cycle `(d₀ - a₀ - d₁ - a₁ - d₀)` + both chords -/
def gadgetK4 {V : Type*} [DecidableEq V] (d₀ d₁ a₀ a₁ : V) : Gadget V where
  edges := {s(a₀, a₁), s(d₀, d₁), s(d₀, a₀), s(a₀, d₁), s(d₀, a₁), s(a₁, d₁)}
  ports := [(a₀, a₁), (d₀, d₁)]
  orient b :=
    let a := if b ⟨0, Nat.zero_lt_succ 1⟩ then a₀ else a₁
    let a' := if b ⟨0, Nat.zero_lt_succ 1⟩ then a₁ else a₀
    let d := if b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ then d₀ else d₁
    let d' := if b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ then d₁ else d₀
    {(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')}

lemma valid_gadgetK4 {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {d₀ d₁ a₀ a₁ : V}
    (haa : H.Adj a₀ a₁) (hdd : H.Adj d₀ d₁)
    (hd₀a₀ : H.Adj d₀ a₀) (ha₀d₁ : H.Adj a₀ d₁)
    (hd₀a₁ : H.Adj d₀ a₁) (ha₁d₁ : H.Adj a₁ d₁) :
    ValidGadget H (gadgetK4 d₀ d₁ a₀ a₁) := by
  have ha₀a₁ : a₀ ≠ a₁ := H.ne_of_adj haa
  have hd₀d₁ : d₀ ≠ d₁ := H.ne_of_adj hdd
  have hd₀a₀_ne : d₀ ≠ a₀ := H.ne_of_adj hd₀a₀
  have ha₀d₁_ne : a₀ ≠ d₁ := H.ne_of_adj ha₀d₁
  have hd₀a₁_ne : d₀ ≠ a₁ := H.ne_of_adj hd₀a₁
  have ha₁d₁_ne : a₁ ≠ d₁ := H.ne_of_adj ha₁d₁
  have hsix : ∀ (a a' d d' : V), a ≠ a' → d ≠ d' → d ≠ a → d' ≠ a → d ≠ a' → d' ≠ a' →
      (∀ x y : V, ¬ ((x, y) ∈ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)) ∧
                     (y, x) ∈ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)))) ∧
      (∀ x : V,
        (Finset.univ.filter (fun w => (x, w) ∈ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)))).card +
          ((if a' = x then 1 else 0) + (if d' = x then 1 else 0)) =
        (Finset.univ.filter (fun w => (w, x) ∈ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)))).card +
          ((if a = x then 1 else 0) + (if d = x then 1 else 0))) := by
    intro a a' d d' haa' hdd' hda hd'a hda' hd'a'
    have hn0 : (a, a') ∉ ({(d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hd'a h.1.symm, fun h => hda h.1.symm, fun h => hd'a' h.2.symm,
             fun h => hda h.1.symm, fun h => haa' h.1⟩
    have hn1 : (d', d) ∉ ({(d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hdd' h.1.symm, fun h => hd'a h.1, fun h => hdd' h.1.symm, fun h => hd'a' h.1⟩
    have hn2 : (d, a) ∉ ({(a, d'), (d, a'), (a', d')} : Finset (V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hda h.1, fun h => haa' h.2, fun h => hda' h.1⟩
    have hn3 : (a, d') ∉ ({(d, a'), (a', d')} : Finset (V × V)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
      exact ⟨fun h => hda h.1.symm, fun h => haa' h.1⟩
    have hn4 : (d, a') ∉ ({(a', d')} : Finset (V × V)) := by
      simp [hda']
    refine ⟨?_, ?_⟩
    · intro x y ⟨h1, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ <;>
      rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ <;>
        simp_all
    · intro x
      rw [card_out_insert _ _ hn0, card_out_insert _ _ hn1, card_out_insert _ _ hn2,
          card_out_insert _ _ hn3, card_out_insert _ _ hn4, card_out_singleton,
          card_in_insert _ _ hn0, card_in_insert _ _ hn1, card_in_insert _ _ hn2,
          card_in_insert _ _ hn3, card_in_insert _ _ hn4, card_in_singleton]
      by_cases h1 : d = x <;> by_cases h2 : d' = x <;>
      by_cases h3 : a = x <;> by_cases h4 : a' = x <;>
        simp [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [gadgetK4, Finset.mem_insert, Finset.mem_singleton] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact haa
    · exact hdd
    · exact hd₀a₀
    · exact ha₀d₁
    · exact hd₀a₁
    · exact ha₁d₁
  · dsimp only [gadgetK4]; intro i; fin_cases i
    · exact ha₀a₁
    · exact hd₀d₁
  · dsimp only [gadgetK4]; intro b x y
    by_cases hb0 : b ⟨0, Nat.zero_lt_succ 1⟩ = true <;>
    by_cases hb1 : b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = true
    · rw [if_pos hb0, if_pos hb0, if_pos hb1, if_pos hb1]
      exact sym2_six_orient_iff a₀ a₁ d₀ d₁ x y
    · rw [if_pos hb0, if_pos hb0, if_neg hb1, if_neg hb1]
      have hset : ({s(a₀, a₁), s(d₀, d₁), s(d₀, a₀), s(a₀, d₁), s(d₀, a₁), s(a₁, d₁)} : Finset (Sym2 V)) =
          {s(a₀, a₁), s(d₁, d₀), s(d₁, a₀), s(a₀, d₀), s(d₁, a₁), s(a₁, d₀)} := by
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [Sym2.eq_swap (a := d₀) (b := d₁), Sym2.eq_swap (a := a₀) (b := d₁),
            Sym2.eq_swap (a := d₀) (b := a₀), Sym2.eq_swap (a := a₁) (b := d₁),
            Sym2.eq_swap (a := d₀) (b := a₁)]
        tauto
      rw [hset]; exact sym2_six_orient_iff a₀ a₁ d₁ d₀ x y
    · rw [if_neg hb0, if_neg hb0, if_pos hb1, if_pos hb1]
      have hset : ({s(a₀, a₁), s(d₀, d₁), s(d₀, a₀), s(a₀, d₁), s(d₀, a₁), s(a₁, d₁)} : Finset (Sym2 V)) =
          {s(a₁, a₀), s(d₀, d₁), s(d₀, a₁), s(a₁, d₁), s(d₀, a₀), s(a₀, d₁)} := by
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [Sym2.eq_swap (a := a₀) (b := a₁)]
        tauto
      rw [hset]; exact sym2_six_orient_iff a₁ a₀ d₀ d₁ x y
    · rw [if_neg hb0, if_neg hb0, if_neg hb1, if_neg hb1]
      have hset : ({s(a₀, a₁), s(d₀, d₁), s(d₀, a₀), s(a₀, d₁), s(d₀, a₁), s(a₁, d₁)} : Finset (Sym2 V)) =
          {s(a₁, a₀), s(d₁, d₀), s(d₁, a₁), s(a₁, d₀), s(d₁, a₀), s(a₀, d₀)} := by
        ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
        rw [Sym2.eq_swap (a := a₀) (b := a₁), Sym2.eq_swap (a := d₀) (b := d₁),
            Sym2.eq_swap (a := a₁) (b := d₁), Sym2.eq_swap (a := d₀) (b := a₁),
            Sym2.eq_swap (a := a₀) (b := d₁), Sym2.eq_swap (a := d₀) (b := a₀)]
        tauto
      rw [hset]; exact sym2_six_orient_iff a₁ a₀ d₁ d₀ x y
  · dsimp only [gadgetK4]; intro b x y
    by_cases hb0 : b ⟨0, Nat.zero_lt_succ 1⟩ = true <;>
    by_cases hb1 : b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = true
    · rw [if_pos hb0, if_pos hb0, if_pos hb1, if_pos hb1]
      exact (hsix a₀ a₁ d₀ d₁ ha₀a₁ hd₀d₁ hd₀a₀_ne ha₀d₁_ne.symm hd₀a₁_ne ha₁d₁_ne.symm).1 x y
    · rw [if_pos hb0, if_pos hb0, if_neg hb1, if_neg hb1]
      exact (hsix a₀ a₁ d₁ d₀ ha₀a₁ hd₀d₁.symm ha₀d₁_ne.symm hd₀a₀_ne ha₁d₁_ne.symm hd₀a₁_ne).1 x y
    · rw [if_neg hb0, if_neg hb0, if_pos hb1, if_pos hb1]
      exact (hsix a₁ a₀ d₀ d₁ ha₀a₁.symm hd₀d₁ hd₀a₁_ne ha₁d₁_ne.symm hd₀a₀_ne ha₀d₁_ne.symm).1 x y
    · rw [if_neg hb0, if_neg hb0, if_neg hb1, if_neg hb1]
      exact (hsix a₁ a₀ d₁ d₀ ha₀a₁.symm hd₀d₁.symm ha₁d₁_ne.symm hd₀a₁_ne ha₀d₁_ne.symm hd₀a₀_ne).1 x y
  · dsimp only [gadgetK4]; intro b x
    rw [portOut_pair, portIn_pair]
    by_cases hb0 : b ⟨0, Nat.zero_lt_succ 1⟩ = true <;>
    by_cases hb1 : b ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = true
    · simp only [gadOut, gadIn, hb0, hb1, ↓reduceIte]
      exact (hsix a₀ a₁ d₀ d₁ ha₀a₁ hd₀d₁ hd₀a₀_ne ha₀d₁_ne.symm hd₀a₁_ne ha₁d₁_ne.symm).2 x
    · simp only [gadOut, gadIn, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      exact (hsix a₀ a₁ d₁ d₀ ha₀a₁ hd₀d₁.symm ha₀d₁_ne.symm hd₀a₀_ne ha₁d₁_ne.symm hd₀a₁_ne).2 x
    · simp only [gadOut, gadIn, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      exact (hsix a₁ a₀ d₀ d₁ ha₀a₁.symm hd₀d₁ hd₀a₁_ne ha₁d₁_ne.symm hd₀a₀_ne ha₀d₁_ne.symm).2 x
    · simp only [gadOut, gadIn, hb0, hb1, Bool.false_eq_true, ↓reduceIte]
      exact (hsix a₁ a₀ d₁ d₀ ha₀a₁.symm hd₀d₁.symm ha₁d₁_ne.symm hd₀a₁_ne ha₀d₁_ne.symm hd₀a₀_ne).2 x

/- Modular cycle arithmetic helpers on `Fin k` (`k ≥ 4`) for closed and open chains -/

lemma mod_add_ne_self {k i s : ℕ} (hi : i < k) (hs1 : 1 ≤ s) (hsk : s < k) :
    (i + s) % k ≠ i := by
  by_cases hlt : i + s < k
  · rw [Nat.mod_eq_of_lt hlt]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

lemma mod_add_mod_cancel {k i s : ℕ} (hi : i < k) (hsk : s ≤ k) :
    ((i + s) % k + (k - s)) % k = i := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + s + (k - s) = i + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]

def cycEquiv (k : ℕ) (hk : 0 < k) (s : ℕ) (hsk : s ≤ k) : Fin k ≃ Fin k where
  toFun i := ⟨(i.1 + s) % k, Nat.mod_lt _ hk⟩
  invFun i := ⟨(i.1 + (k - s)) % k, Nat.mod_lt _ hk⟩
  left_inv i := Fin.ext (mod_add_mod_cancel i.2 hsk)
  right_inv i := Fin.ext (by
    have h := mod_add_mod_cancel i.2 (by omega : k - s ≤ k)
    rwa [show k - (k - s) = s by omega] at h)

lemma side_ne_chord_idx {k i j : ℕ} (hk4 : 4 ≤ k) (hi : i < k) (hj : j < k) :
    ¬ ((i = j ∧ (i + 1) % k = (j + 2) % k) ∨ (i = (j + 2) % k ∧ (i + 1) % k = j)) := by
  rintro (⟨rfl, h2⟩ | ⟨h1, h2⟩)
  · have h3 : ((i + 1) % k + (k - 1)) % k = ((i + 2) % k + (k - 1)) % k := by rw [h2]
    rw [mod_add_mod_cancel hi (by omega)] at h3
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i + 2 + (k - 1) = (i + 1) + k by omega,
        Nat.add_mod_right] at h3
    exact mod_add_ne_self hi (by omega) (by omega) h3.symm
  · have h3 : (j + 3) % k = j := by
      calc (j + 3) % k = ((j + 2) + 1) % k := by congr 1
        _ = ((j + 2) % k + 1) % k := (Nat.mod_add_mod (j + 2) k 1).symm
        _ = (i + 1) % k := by rw [← h1]
        _ = j := h2
    exact mod_add_ne_self hj (by omega) (by omega) h3

lemma side_no_rev_idx {k i j : ℕ} (hk3 : 3 ≤ k) (hj : j < k) :
    ¬ (i = (j + 1) % k ∧ (i + 1) % k = j) := by
  rintro ⟨h1, h2⟩
  have h3 : (j + 2) % k = j := by
    calc (j + 2) % k = ((j + 1) + 1) % k := by congr 1
      _ = ((j + 1) % k + 1) % k := (Nat.mod_add_mod (j + 1) k 1).symm
      _ = (i + 1) % k := by rw [← h1]
      _ = j := h2
  exact mod_add_ne_self hj (by omega) (by omega) h3

lemma chord_no_rev_idx {k i j : ℕ} (hk4 : 4 ≤ k) (hj : j < k)
    (hcond : 5 ≤ k ∨ (i < 2 ∧ j < 2)) :
    ¬ (i = (j + 2) % k ∧ (i + 2) % k = j) := by
  rintro ⟨h1, h2⟩
  rcases hcond with hk5 | ⟨hi2, hj2⟩
  · have h3 : (j + 4) % k = j := by
      calc (j + 4) % k = ((j + 2) + 2) % k := by congr 1
        _ = ((j + 2) % k + 2) % k := (Nat.mod_add_mod (j + 2) k 2).symm
        _ = (i + 2) % k := by rw [← h1]
        _ = j := h2
    exact mod_add_ne_self hj (by omega) (by omega) h3
  · by_cases hk5 : 5 ≤ k
    · have h3 : (j + 4) % k = j := by
        calc (j + 4) % k = ((j + 2) + 2) % k := by congr 1
          _ = ((j + 2) % k + 2) % k := (Nat.mod_add_mod (j + 2) k 2).symm
          _ = (i + 2) % k := by rw [← h1]
          _ = j := h2
      exact mod_add_ne_self hj (by omega) (by omega) h3
    · have hk_eq : k = 4 := by omega
      subst hk_eq
      rw [Nat.mod_eq_of_lt (by omega : j + 2 < 4)] at h1
      omega

lemma mem_image_swap {V : Type*} [DecidableEq V] (S : Finset (V × V)) (x y : V) :
    (x, y) ∈ S.image Prod.swap ↔ (y, x) ∈ S := by
  simp only [Finset.mem_image]
  exact ⟨fun ⟨⟨a, b⟩, h, heq⟩ => by rcases Prod.mk.injEq _ _ _ _ ▸ heq with ⟨rfl, rfl⟩; exact h,
         fun h => ⟨(y, x), h, rfl⟩⟩

lemma card_out_image_swap {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (V × V)) (v : V) :
    (Finset.univ.filter (fun w => (v, w) ∈ S.image Prod.swap)).card =
      (Finset.univ.filter (fun w => (w, v) ∈ S)).card := by
  congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_image_swap]

lemma card_in_image_swap {V : Type*} [Fintype V] [DecidableEq V] (S : Finset (V × V)) (v : V) :
    (Finset.univ.filter (fun w => (w, v) ∈ S.image Prod.swap)).card =
      (Finset.univ.filter (fun w => (v, w) ∈ S)).card := by
  congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_image_swap]

/- 5. `gadgetClosedChain k hk5 c`: closed chain of `k ≥ 5` quasi-trapped triangles (`0` ports) -/
def gadgetClosedChain {V : Type*} [DecidableEq V] (k : ℕ) (hk5 : 5 ≤ k) (c : Fin k → V) :
    Gadget V where
  edges :=
    (Finset.univ : Finset (Fin k)).image (fun i => s(c i, c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∪
    (Finset.univ : Finset (Fin k)).image (fun i => s(c i, c ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩))
  ports := []
  orient _ :=
    (Finset.univ : Finset (Fin k)).image (fun i => (c i, c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∪
    (Finset.univ : Finset (Fin k)).image (fun i => (c ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩, c i))

lemma valid_gadgetClosedChain {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (k : ℕ) (hk5 : 5 ≤ k) (c : Fin k → V)
    (hc_inj : Function.Injective c)
    (hsides : ∀ i : Fin k, H.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hchords : ∀ i : Fin k, H.Adj (c i) (c ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩)) :
    ValidGadget H (gadgetClosedChain k hk5 c) := by
  have hk_pos : 0 < k := by omega
  let S₁ : Finset (V × V) :=
    (Finset.univ : Finset (Fin k)).image (fun i => (c i, c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩))
  let S₂ : Finset (V × V) :=
    (Finset.univ : Finset (Fin k)).image (fun i => (c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩, c i))
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    have heq := hi.trans hj.symm
    have e1 : i.1 = (j.1 + 2) % k := congrArg Fin.val (hc_inj (congrArg Prod.fst heq))
    have e2 : (i.1 + 1) % k = j.1 := congrArg Fin.val (hc_inj (congrArg Prod.snd heq))
    exact side_ne_chord_idx (by omega) i.2 j.2 (Or.inr ⟨e1, e2⟩)
  refine ⟨?_, fun i => Fin.elim0 i, ?_, ?_, ?_⟩
  · intro e he
    simp only [gadgetClosedChain, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hsides i
    · exact hchords i
  · intro b x y
    simp only [gadgetClosedChain, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Sym2.eq_iff, Prod.mk.injEq]
    constructor
    · rintro (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inl ⟨i, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨i, rfl, rfl⟩)
    · rintro ((⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) | (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩))
      · exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  · intro b x y ⟨h1, h2⟩
    simp only [gadgetClosedChain, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.mk.injEq] at h1 h2
    rcases h1 with (⟨i, hi1, hi2⟩ | ⟨i, hi1, hi2⟩) <;>
    rcases h2 with (⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩)
    · have e1 : i.1 = (j.1 + 1) % k := congrArg Fin.val (hc_inj (hi1.trans hj2.symm))
      have e2 : (i.1 + 1) % k = j.1 := congrArg Fin.val (hc_inj (hi2.trans hj1.symm))
      exact side_no_rev_idx (by omega) j.2 ⟨e1, e2⟩
    · have e1 : i.1 = j.1 := congrArg Fin.val (hc_inj (hi1.trans hj2.symm))
      have e2 : (i.1 + 1) % k = (j.1 + 2) % k := congrArg Fin.val (hc_inj (hi2.trans hj1.symm))
      exact side_ne_chord_idx (by omega) i.2 j.2 (Or.inl ⟨e1, e2⟩)
    · have e1 : j.1 = i.1 := congrArg Fin.val (hc_inj (hj1.trans hi2.symm))
      have e2 : (j.1 + 1) % k = (i.1 + 2) % k := congrArg Fin.val (hc_inj (hj2.trans hi1.symm))
      exact side_ne_chord_idx (by omega) j.2 i.2 (Or.inl ⟨e1, e2⟩)
    · have e1 : i.1 = (j.1 + 2) % k := congrArg Fin.val (hc_inj (hi2.trans hj1.symm))
      have e2 : (i.1 + 2) % k = j.1 := congrArg Fin.val (hc_inj (hi1.trans hj2.symm))
      exact chord_no_rev_idx (by omega) j.2 (Or.inl hk5) ⟨e1, e2⟩
  · dsimp only [gadgetClosedChain]; intro b v
    rw [portOut_nil, portIn_nil, Nat.add_zero, Nat.add_zero]
    dsimp only [gadOut, gadIn]
    change (Finset.univ.filter (fun w => (v, w) ∈ S₁ ∪ S₂)).card =
           (Finset.univ.filter (fun w => (w, v) ∈ S₁ ∪ S₂)).card
    have ho : Finset.univ.filter (fun w => (v, w) ∈ S₁ ∪ S₂) =
        Finset.univ.filter (fun w => (v, w) ∈ S₁) ∪ Finset.univ.filter (fun w => (v, w) ∈ S₂) := by
      ext w; simp
    have hi : Finset.univ.filter (fun w => (w, v) ∈ S₁ ∪ S₂) =
        Finset.univ.filter (fun w => (w, v) ∈ S₁) ∪ Finset.univ.filter (fun w => (w, v) ∈ S₂) := by
      ext w; simp
    have hdo : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ S₁))
        (Finset.univ.filter (fun w => (v, w) ∈ S₂)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact Finset.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdi : Disjoint (Finset.univ.filter (fun w => (w, v) ∈ S₁))
        (Finset.univ.filter (fun w => (w, v) ∈ S₂)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact Finset.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [ho, hi, Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdi]
    have hinj1 : Function.Injective (fun i : Fin k => (c i, c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) :=
      fun i j h => hc_inj (congrArg Prod.fst h)
    have hinj2 : Function.Injective (fun i : Fin k => (c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩, c i)) :=
      fun i j h => hc_inj (congrArg Prod.snd h)
    dsimp only [S₁, S₂]
    rw [card_out_image_of_injective hinj1, card_out_image_of_injective hinj2,
        card_in_image_of_injective hinj1, card_in_image_of_injective hinj2]
    let e1 := cycEquiv k hk_pos 1 (by omega)
    let e2 := cycEquiv k hk_pos 2 (by omega)
    have hsh1 : ((Finset.univ : Finset (Fin k)).filter (fun i => c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = v)).card =
        ((Finset.univ : Finset (Fin k)).filter (fun i => c i = v)).card :=
      Finset.card_bij (fun i _ => e1 i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => e1.injective h)
        (fun j hj => ⟨e1.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change c (e1 (e1.symm j)) = v; rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hj).2⟩,
          Equiv.apply_symm_apply e1 j⟩)
    have hsh2 : ((Finset.univ : Finset (Fin k)).filter (fun i => c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩ = v)).card =
        ((Finset.univ : Finset (Fin k)).filter (fun i => c i = v)).card :=
      Finset.card_bij (fun i _ => e2 i)
        (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ _ _ h => e2.injective h)
        (fun j hj => ⟨e2.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          change c (e2 (e2.symm j)) = v; rw [Equiv.apply_symm_apply]; exact (Finset.mem_filter.mp hj).2⟩,
          Equiv.apply_symm_apply e2 j⟩)
    rw [hsh1, hsh2]

/- 6. `gadgetOpenChain k hk4 c r hr2 hr_lt`: open chain of `r ≥ 2` quasi-trapped triangles (`1` port) -/
def openChainPos {V : Type*} [DecidableEq V] (k : ℕ) (hk4 : 4 ≤ k) (c : Fin k → V)
    (r : ℕ) (hr_lt : r < k) : Finset (V × V) :=
  (Finset.univ : Finset (Fin (r + 1))).image
    (fun t => (c ⟨t.1, by omega⟩, c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∪
  (Finset.univ : Finset (Fin r)).image
    (fun t => (c ⟨(t.1 + 2) % k, Nat.mod_lt _ (by omega)⟩, c ⟨t.1, by omega⟩))

def gadgetOpenChain {V : Type*} [DecidableEq V] (k : ℕ) (hk4 : 4 ≤ k) (c : Fin k → V)
    (r : ℕ) (_hr2 : 2 ≤ r) (hr_lt : r < k) : Gadget V where
  edges :=
    (Finset.univ : Finset (Fin (r + 1))).image
      (fun t => s(c ⟨t.1, by omega⟩, c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∪
    (Finset.univ : Finset (Fin r)).image
      (fun t => s(c ⟨t.1, by omega⟩, c ⟨(t.1 + 2) % k, Nat.mod_lt _ (by omega)⟩))
  ports := [(c ⟨r, hr_lt⟩, c ⟨1, by omega⟩)]
  orient b :=
    if b ⟨0, Nat.zero_lt_succ 0⟩ then openChainPos k hk4 c r hr_lt
    else (openChainPos k hk4 c r hr_lt).image Prod.swap

lemma valid_gadgetOpenChain {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (k : ℕ) (hk4 : 4 ≤ k) (c : Fin k → V)
    (hc_inj : Function.Injective c)
    (r : ℕ) (hr2 : 2 ≤ r) (hr_lt : r < k) (hkr : 5 ≤ k ∨ r ≤ 2)
    (hsides : ∀ t : Fin (r + 1), H.Adj (c ⟨t.1, by omega⟩) (c ⟨(t.1 + 1) % k, Nat.mod_lt _ (by omega)⟩))
    (hchords : ∀ t : Fin r, H.Adj (c ⟨t.1, by omega⟩) (c ⟨(t.1 + 2) % k, Nat.mod_lt _ (by omega)⟩)) :
    ValidGadget H (gadgetOpenChain k hk4 c r hr2 hr_lt) := by
  have hk_pos : 0 < k := by omega
  let S₁ : Finset (V × V) := (Finset.univ : Finset (Fin (r + 1))).image
    (fun t => (c ⟨t.1, by omega⟩, c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩))
  let S₂ : Finset (V × V) := (Finset.univ : Finset (Fin r)).image
    (fun t => (c ⟨(t.1 + 2) % k, Nat.mod_lt _ hk_pos⟩, c ⟨t.1, by omega⟩))
  have hdisj12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    have heq := hi.trans hj.symm
    have e1 : i.1 = (j.1 + 2) % k := congrArg Fin.val (hc_inj (congrArg Prod.fst heq))
    have e2 : (i.1 + 1) % k = j.1 := congrArg Fin.val (hc_inj (congrArg Prod.snd heq))
    exact side_ne_chord_idx hk4 (by omega) (by omega) (Or.inr ⟨e1, e2⟩)
  have hpos_iff : ∀ u w : V,
      s(u, w) ∈ (gadgetOpenChain k hk4 c r hr2 hr_lt).edges ↔
        ((u, w) ∈ openChainPos k hk4 c r hr_lt ∨ (w, u) ∈ openChainPos k hk4 c r hr_lt) := by
    intro u w
    simp only [gadgetOpenChain, openChainPos, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and, Sym2.eq_iff, Prod.mk.injEq]
    constructor
    · rintro (⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
      · exact Or.inl (Or.inl ⟨i, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨i, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨i, rfl, rfl⟩)
      · exact Or.inl (Or.inr ⟨i, rfl, rfl⟩)
    · rintro ((⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩) | (⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩))
      · exact Or.inl ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  have hpos_asym : ∀ u w : V,
      ¬ ((u, w) ∈ openChainPos k hk4 c r hr_lt ∧ (w, u) ∈ openChainPos k hk4 c r hr_lt) := by
    rintro u w ⟨h1, h2⟩
    simp only [openChainPos, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Prod.mk.injEq] at h1 h2
    rcases h1 with (⟨i, hi1, hi2⟩ | ⟨i, hi1, hi2⟩) <;>
    rcases h2 with (⟨j, hj1, hj2⟩ | ⟨j, hj1, hj2⟩)
    · have e1 : i.1 = (j.1 + 1) % k := congrArg Fin.val (hc_inj (hi1.trans hj2.symm))
      have e2 : (i.1 + 1) % k = j.1 := congrArg Fin.val (hc_inj (hi2.trans hj1.symm))
      exact side_no_rev_idx (by omega) (by omega) ⟨e1, e2⟩
    · have e1 : i.1 = j.1 := congrArg Fin.val (hc_inj (hi1.trans hj2.symm))
      have e2 : (i.1 + 1) % k = (j.1 + 2) % k := congrArg Fin.val (hc_inj (hi2.trans hj1.symm))
      exact side_ne_chord_idx hk4 (by omega) (by omega) (Or.inl ⟨e1, e2⟩)
    · have e1 : j.1 = i.1 := congrArg Fin.val (hc_inj (hj1.trans hi2.symm))
      have e2 : (j.1 + 1) % k = (i.1 + 2) % k := congrArg Fin.val (hc_inj (hj2.trans hi1.symm))
      exact side_ne_chord_idx hk4 (by omega) (by omega) (Or.inl ⟨e1, e2⟩)
    · have e1 : i.1 = (j.1 + 2) % k := congrArg Fin.val (hc_inj (hi2.trans hj1.symm))
      have e2 : (i.1 + 2) % k = j.1 := congrArg Fin.val (hc_inj (hi1.trans hj2.symm))
      have hcond : 5 ≤ k ∨ (i.1 < 2 ∧ j.1 < 2) := by
        rcases hkr with hk5 | hr_le2
        · exact Or.inl hk5
        · exact Or.inr ⟨by omega, by omega⟩
      exact chord_no_rev_idx hk4 (by omega) hcond ⟨e1, e2⟩
  have hpos_bal : ∀ v : V,
      (Finset.univ.filter (fun w => (v, w) ∈ openChainPos k hk4 c r hr_lt)).card +
        (if c ⟨1, by omega⟩ = v then 1 else 0) =
      (Finset.univ.filter (fun w => (w, v) ∈ openChainPos k hk4 c r hr_lt)).card +
        (if c ⟨r, hr_lt⟩ = v then 1 else 0) := by
    intro v
    change (Finset.univ.filter (fun w => (v, w) ∈ S₁ ∪ S₂)).card + _ =
           (Finset.univ.filter (fun w => (w, v) ∈ S₁ ∪ S₂)).card + _
    have ho : Finset.univ.filter (fun w => (v, w) ∈ S₁ ∪ S₂) =
        Finset.univ.filter (fun w => (v, w) ∈ S₁) ∪ Finset.univ.filter (fun w => (v, w) ∈ S₂) := by
      ext w; simp
    have hi : Finset.univ.filter (fun w => (w, v) ∈ S₁ ∪ S₂) =
        Finset.univ.filter (fun w => (w, v) ∈ S₁) ∪ Finset.univ.filter (fun w => (w, v) ∈ S₂) := by
      ext w; simp
    have hdo : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ S₁))
        (Finset.univ.filter (fun w => (v, w) ∈ S₂)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact Finset.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hdi : Disjoint (Finset.univ.filter (fun w => (w, v) ∈ S₁))
        (Finset.univ.filter (fun w => (w, v) ∈ S₂)) := by
      rw [Finset.disjoint_left]; intro w h1 h2
      exact Finset.disjoint_left.mp hdisj12 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [ho, hi, Finset.card_union_of_disjoint hdo, Finset.card_union_of_disjoint hdi]
    have hinj1 : Function.Injective
        (fun t : Fin (r + 1) => (c ⟨t.1, by omega⟩, c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩)) :=
      fun i j h => Fin.ext (Fin.mk.inj (hc_inj (congrArg Prod.fst h)))
    have hinj2 : Function.Injective
        (fun t : Fin r => (c ⟨(t.1 + 2) % k, Nat.mod_lt _ hk_pos⟩, c ⟨t.1, by omega⟩)) :=
      fun i j h => Fin.ext (Fin.mk.inj (hc_inj (congrArg Prod.snd h)))
    dsimp only [S₁, S₂]
    rw [card_out_image_of_injective hinj1, card_out_image_of_injective hinj2,
        card_in_image_of_injective hinj1, card_in_image_of_injective hinj2]
    -- Convert filter cards on `Fin (r+1)` and `Fin r` to boolean sums via `Finset.card_filter`
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_filter]
    have hcast_sum : ∑ t : Fin (r + 1), (if c ⟨t.1, by omega⟩ = v then 1 else 0) =
        (∑ t : Fin r, (if c ⟨t.1, by omega⟩ = v then 1 else 0)) +
          (if c ⟨r, hr_lt⟩ = v then 1 else 0) := by
      rw [Fin.sum_univ_castSucc]
      rfl
    have hsucc_sum : ∑ t : Fin (r + 1), (if c ⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ = v then 1 else 0) =
        (if c ⟨1, by omega⟩ = v then 1 else 0) +
          ∑ t : Fin r, (if c ⟨(t.1 + 2) % k, Nat.mod_lt _ hk_pos⟩ = v then 1 else 0) := by
      rw [Fin.sum_univ_succ]
      have h0 : (⟨(0 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp; exact Nat.mod_eq_of_lt (by omega))
      rw [show (⟨((0 : Fin (r + 1)).1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨1, by omega⟩ from h0]
      rfl
    rw [hcast_sum, hsucc_sum]
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [gadgetOpenChain, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rw [SimpleGraph.mem_edgeFinset]
    rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact hsides t
    · exact hchords t
  · dsimp only [gadgetOpenChain]; intro i
    fin_cases i
    intro heq
    have : r = 1 := congrArg Fin.val (hc_inj heq)
    omega
  · dsimp only [gadgetOpenChain]; intro b u w
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · simp only [hb, ↓reduceIte]; exact hpos_iff u w
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; rw [mem_image_swap, mem_image_swap, or_comm]; exact hpos_iff u w
  · dsimp only [gadgetOpenChain]; intro b u w
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · simp only [hb, ↓reduceIte]; exact hpos_asym u w
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; rw [mem_image_swap, mem_image_swap, and_comm]; exact hpos_asym u w
  · dsimp only [gadgetOpenChain]; intro b v
    rw [portOut_singleton, portIn_singleton]
    by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
    · simp only [gadOut, gadIn, hb, ↓reduceIte]
      exact hpos_bal v
    · simp only [gadOut, gadIn, hb, Bool.false_eq_true, ↓reduceIte]
      rw [card_out_image_swap, card_in_image_swap]
      exact (hpos_bal v).symm

/- ### Section 2C: Contiguous True Runs and `τ`-Orbit Gadget Extraction -/

def pushRun (P : ℕ → Bool) (i : ℕ) (runs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if P i then
    match runs with
    | [] => [(i, 1)]
    | (a, r) :: rest =>
      if a + r = i then (a, r + 1) :: rest else (i, 1) :: (a, r) :: rest
  else runs

def trueRuns (P : ℕ → Bool) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i + 1 => pushRun P i (trueRuns P i)

lemma trueRuns_spec (P : ℕ → Bool) :
    ∀ m : ℕ,
      (∀ p ∈ trueRuns P m, 1 ≤ p.2 ∧ p.1 + p.2 ≤ m ∧ ∀ t < p.2, P (p.1 + t) = true) ∧
      (trueRuns P m).Pairwise (fun p q => q.1 + q.2 + 1 ≤ p.1) ∧
      (∀ j < m, P j = true → ∃ p ∈ trueRuns P m, p.1 ≤ j ∧ j < p.1 + p.2) := by
  intro m
  induction m with
  | zero =>
    exact ⟨by simp [trueRuns], List.Pairwise.nil, by intro j hj; omega⟩
  | succ i ih =>
    rcases ih with ⟨hvalid, hpair, hcov⟩
    dsimp only [trueRuns, pushRun]
    by_cases hPi : P i = true
    · rw [if_pos hPi]
      match htr : trueRuns P i with
      | [] =>
        refine ⟨?_, List.pairwise_singleton _ _, ?_⟩
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          refine ⟨by omega, by omega, fun t ht => ?_⟩
          have ht0 : t = 0 := by omega
          subst ht0; simpa using hPi
        · intro j hj hPj
          by_cases hji : j = i
          · subst hji; exact ⟨(j, 1), List.mem_singleton_self _, by omega, by omega⟩
          · obtain ⟨p, hp, _⟩ := hcov j (by omega) hPj
            rw [htr] at hp; cases hp
      | (a, r) :: rest =>
        rw [htr] at hvalid hpair hcov
        dsimp only
        have har := hvalid (a, r) List.mem_cons_self
        have hpair_cons := List.pairwise_cons.mp hpair
        by_cases heq : a + r = i
        · rw [if_pos heq]
          refine ⟨?_, List.pairwise_cons.mpr ⟨fun q hq => hpair_cons.1 q hq, hpair_cons.2⟩, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hrest
            · refine ⟨by omega, by omega, fun t ht => ?_⟩
              by_cases htr_lt : t < r
              · exact har.2.2 t htr_lt
              · have htr_eq : t = r := by omega
                rw [htr_eq, heq]; exact hPi
            · have hq := hvalid p (List.mem_cons_of_mem _ hrest)
              exact ⟨hq.1, by omega, hq.2.2⟩
          · intro j hj hPj
            by_cases hji : j = i
            · subst hji
              exact ⟨(a, r + 1), List.mem_cons_self, by omega, by omega⟩
            · obtain ⟨p, hp, h1, h2⟩ := hcov j (by omega) hPj
              rcases List.mem_cons.mp hp with rfl | hrest
              · exact ⟨(a, r + 1), List.mem_cons_self, h1, by omega⟩
              · exact ⟨p, List.mem_cons_of_mem _ hrest, h1, h2⟩
        · rw [if_neg heq]
          have har_lt : a + r + 1 ≤ i := by have := har.2.1; omega
          refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hpair⟩, ?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hold
            · refine ⟨by omega, by omega, fun t ht => ?_⟩
              have ht0 : t = 0 := by omega
              subst ht0; simpa using hPi
            · have hq := hvalid p hold
              exact ⟨hq.1, by omega, hq.2.2⟩
          · intro q hq
            rcases List.mem_cons.mp hq with rfl | hrest
            · exact har_lt
            · have := hpair_cons.1 q hrest; omega
          · intro j hj hPj
            by_cases hji : j = i
            · subst hji
              exact ⟨(j, 1), List.mem_cons_self, by omega, by omega⟩
            · obtain ⟨p, hp, h1, h2⟩ := hcov j (by omega) hPj
              exact ⟨p, List.mem_cons_of_mem _ hp, h1, h2⟩
    · rw [if_neg hPi]
      refine ⟨fun p hp => ?_, hpair, fun j hj hPj => ?_⟩
      · have hq := hvalid p hp
        exact ⟨hq.1, by omega, hq.2.2⟩
      · by_cases hji : j = i
        · subst hji; exact absurd hPj hPi
        · exact hcov j (by omega) hPj

/-- Trapped subgraph `Ht H τ`: edges of `H` linking `(u, τ u)`. -/
def Ht {V : Type*} (H : SimpleGraph V) (τ : V ≃ V) : SimpleGraph V where
  Adj u w := H.Adj u w ∧ (τ u = w ∨ τ w = u)
  symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun u ⟨h1, _⟩ => H.loopless.irrefl u h1⟩

structure GoodEulerianOrientation {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (τ : V ≃ V) (O : Finset (V × V)) : Prop where
  orient_adj : ∀ u w, H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)
  orient_asym : ∀ u w, ¬ ((u, w) ∈ O ∧ (w, u) ∈ O)
  orient_out : ∀ v, (Finset.univ.filter (fun w => (v, w) ∈ O)).card = 2
  orient_in : ∀ v, (Finset.univ.filter (fun w => (w, v) ∈ O)).card = 2
  no_trans_trapped : ∀ u v w,
    (Ht H τ).Adj u v → (Ht H τ).Adj v w → (u, v) ∈ O → (v, w) ∈ O → (u, w) ∉ O
  consistent_p2 : ∀ u v w,
    u ≠ w → (Ht H τ).Adj u v → (Ht H τ).Adj v w → ¬ H.Adj u w → (τ u = w ∨ τ w = u) →
      ((u, v) ∈ O ↔ (v, w) ∈ O)

lemma no_trans_of_directed_3cycle {V : Type*} {O : Finset (V × V)}
    (hasym : ∀ x y, ¬ ((x, y) ∈ O ∧ (y, x) ∈ O))
    {a₀ a₁ a₂ : V}
    (hcyc : ((a₀, a₁) ∈ O ∧ (a₁, a₂) ∈ O ∧ (a₂, a₀) ∈ O) ∨
            ((a₂, a₁) ∈ O ∧ (a₁, a₀) ∈ O ∧ (a₀, a₂) ∈ O))
    {u w : V} (huw : (u = a₀ ∧ w = a₂) ∨ (u = a₂ ∧ w = a₀))
    (h1 : (u, a₁) ∈ O) (_h2 : (a₁, w) ∈ O) :
    (u, w) ∉ O := by
  intro h3
  rcases huw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hcyc with ⟨_, _, c20⟩ | ⟨_, c10, _⟩
  · exact hasym u w ⟨h3, c20⟩
  · exact hasym u a₁ ⟨h1, c10⟩
  · exact hasym a₁ u ⟨by assumption, h1⟩
  · exact hasym u w ⟨h3, by assumption⟩

/-- Geometry of a trapped 2-path `u - v - w` (`u ≠ w`) inside a `τ`-orbit `c : Fin k → V`. -/
lemma orbit_trapped_2path {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {τ : V ≃ V} {k : ℕ} (hk2 : 2 ≤ k) {c : Fin k → V}
    (hc_inj : Function.Injective c)
    (hc_step : ∀ i : Fin k, τ (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
    {u v w : V} (huC : u ∈ Finset.univ.image c) (hvC : v ∈ Finset.univ.image c)
    (hwC : w ∈ Finset.univ.image c)
    (huw_ne : u ≠ w) (huv : (Ht H τ).Adj u v) (hvw : (Ht H τ).Adj v w) :
    ∃ (hk3 : 3 ≤ k) (i : Fin k),
      v = c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩ ∧
      ((u = c i ∧ w = c ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩) ∨
       (u = c ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩ ∧ w = c i)) ∧
      H.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
      H.Adj (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
            (c ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩) ∧
      ((τ u = w ∨ τ w = u) → k = 3) := by
  have hk_pos : 0 < k := by omega
  have huv_ne : u ≠ v := H.ne_of_adj huv.1
  have hvw_ne : v ≠ w := H.ne_of_adj hvw.1
  have hk3 : 3 ≤ k := by
    have hsub : ({u, v, w} : Finset V) ⊆ Finset.univ.image c := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc3 : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
          Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hc3, Finset.card_image_of_injective _ hc_inj, Finset.card_fin] at hle
    exact hle
  obtain ⟨iu, _, rfl⟩ := Finset.mem_image.mp huC
  obtain ⟨iv, _, rfl⟩ := Finset.mem_image.mp hvC
  obtain ⟨iw, _, rfl⟩ := Finset.mem_image.mp hwC
  let prev_v : Fin k := ⟨(iv.1 + (k - 1)) % k, Nat.mod_lt _ hk_pos⟩
  let next_v : Fin k := ⟨(iv.1 + 1) % k, Nat.mod_lt _ hk_pos⟩
  have hprev_next : (⟨(prev_v.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = iv :=
    Fin.ext (by
      dsimp [prev_v]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show iv.1 + (k - 1) + 1 = iv.1 + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt iv.2])
  have hprev_next2 : (⟨(prev_v.1 + 2) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = next_v :=
    Fin.ext (by
      dsimp [prev_v, next_v]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show iv.1 + (k - 1) + 2 = (iv.1 + 1) + k by omega,
          Nat.add_mod_right])
  have hnb_tau : ∀ idx : Fin k, (τ (c idx) = c iv ∨ τ (c iv) = c idx) →
      idx = prev_v ∨ idx = next_v := by
    intro idx hor
    rcases hor with h1 | h2
    · left
      rw [hc_step idx] at h1
      have heq : (idx.1 + 1) % k = iv.1 := congrArg Fin.val (hc_inj h1)
      apply Fin.ext; dsimp [prev_v]
      rw [← heq]
      exact (mod_add_mod_cancel idx.2 (by omega)).symm
    · right
      rw [hc_step iv] at h2
      exact (hc_inj h2).symm
  have hiu := hnb_tau iu huv.2
  have hiw := hnb_tau iw hvw.2.symm
  have huw_idx : (iu = prev_v ∧ iw = next_v) ∨ (iu = next_v ∧ iw = prev_v) := by
    rcases hiu with rfl | rfl <;> rcases hiw with rfl | rfl
    · exact (huw_ne rfl).elim
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact (huw_ne rfl).elim
  refine ⟨hk3, prev_v, hprev_next ▸ rfl, ?_, ?_, ?_, ?_⟩
  · rcases huw_idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, hprev_next2 ▸ rfl⟩
    · exact Or.inr ⟨hprev_next2 ▸ rfl, rfl⟩
  · rcases huw_idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hprev_next]; exact huv.1
    · rw [hprev_next]; exact hvw.1.symm
  · rcases huw_idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hprev_next, hprev_next2]; exact hvw.1
    · rw [hprev_next, hprev_next2]; exact huv.1.symm
  · intro htau_uw
    by_contra hne3
    have hk4 : 4 ≤ k := by omega
    have hstep_prev2 : τ (c prev_v) = c iv := by rw [hc_step prev_v, hprev_next]
    have hstep_next : τ (c next_v) = c ⟨(prev_v.1 + 3) % k, Nat.mod_lt _ hk_pos⟩ := by
      rw [hc_step next_v]; congr 1; apply Fin.ext; dsimp only
      have hv : next_v.1 = (prev_v.1 + 2) % k := congrArg Fin.val hprev_next2.symm
      rw [hv, Nat.mod_add_mod]
    rcases huw_idx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases htau_uw with h1 | h2
    · rw [hstep_prev2] at h1
      exact hvw_ne h1
    · rw [hstep_next] at h2
      exact mod_add_ne_self prev_v.2 (by omega) (by omega) (congrArg Fin.val (hc_inj h2))
    · rw [hstep_next] at h1
      exact mod_add_ne_self prev_v.2 (by omega) (by omega) (congrArg Fin.val (hc_inj h1))
    · rw [hstep_prev2] at h2
      exact huv_ne h2.symm

/-- Build the gadget for a single open-chain run `(a, r)` (`1 ≤ r`, `a + r ≤ m < k`) on `c : Fin k → V`. -/
def runToGadget {V : Type*} [DecidableEq V] (k : ℕ) (hk4 : 4 ≤ k) (c : Fin k → V)
    (a r : ℕ) (_hr1 : 1 ≤ r) (hr_lt : r < k) : Gadget V :=
  let c_a : Fin k → V := fun t => c ⟨(a + t.1) % k, Nat.mod_lt _ (by omega)⟩
  if hr2 : 2 ≤ r then
    gadgetOpenChain k hk4 c_a r hr2 hr_lt
  else
    gadgetK3 (c_a ⟨0, by omega⟩) (c_a ⟨1, by omega⟩) (c_a ⟨2, by omega⟩)

lemma runToGadget_edges_spec {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj]
    (k : ℕ) (hk4 : 4 ≤ k) (c : Fin k → V) (hc_inj : Function.Injective c)
    (a r : ℕ) (hr1 : 1 ≤ r) (har : a + r < k) (hkr : 5 ≤ k ∨ r ≤ 2)
    (hqt : ∀ (t : ℕ) (_ht : t < r),
      H.Adj (c ⟨(a + t) % k, Nat.mod_lt _ (by omega)⟩) (c ⟨(a + t + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
      H.Adj (c ⟨(a + t + 1) % k, Nat.mod_lt _ (by omega)⟩)
            (c ⟨(a + t + 2) % k, Nat.mod_lt _ (by omega)⟩) ∧
      H.Adj (c ⟨(a + t) % k, Nat.mod_lt _ (by omega)⟩) (c ⟨(a + t + 2) % k, Nat.mod_lt _ (by omega)⟩)) :
    let g := runToGadget k hk4 c a r hr1 (by omega)
    ValidGadget H g ∧
    (∀ e ∈ g.edges,
      (∃ t ≤ r, e = s(c ⟨(a + t) % k, Nat.mod_lt _ (by omega)⟩, c ⟨(a + t + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∨
      (∃ t < r, e = s(c ⟨(a + t) % k, Nat.mod_lt _ (by omega)⟩, c ⟨(a + t + 2) % k, Nat.mod_lt _ (by omega)⟩))) ∧
    (∀ (b : Fin g.ports.length → Bool) (t : ℕ) (_ht : t < r),
      let v0 := c ⟨(a + t) % k, Nat.mod_lt _ (by omega)⟩
      let v1 := c ⟨(a + t + 1) % k, Nat.mod_lt _ (by omega)⟩
      let v2 := c ⟨(a + t + 2) % k, Nat.mod_lt _ (by omega)⟩
      s(v0, v1) ∈ g.edges ∧ s(v1, v2) ∈ g.edges ∧ s(v0, v2) ∈ g.edges ∧
      (((v0, v1) ∈ g.orient b ∧ (v1, v2) ∈ g.orient b ∧ (v2, v0) ∈ g.orient b) ∨
       ((v2, v1) ∈ g.orient b ∧ (v1, v0) ∈ g.orient b ∧ (v0, v2) ∈ g.orient b))) := by
  have hk_pos : 0 < k := by omega
  let c_a : Fin k → V := fun t => c ⟨(a + t.1) % k, Nat.mod_lt _ hk_pos⟩
  have hca_inj : Function.Injective c_a := by
    intro i j hij
    have heq : (a + i.1) % k = (a + j.1) % k := congrArg Fin.val (hc_inj hij)
    let e_a := cycEquiv k hk_pos (a % k) (Nat.le_of_lt (Nat.mod_lt a hk_pos))
    have he_i : e_a i = ⟨(a + i.1) % k, Nat.mod_lt _ hk_pos⟩ :=
      Fin.ext (by dsimp [e_a, cycEquiv]; rw [Nat.add_comm i.1, Nat.mod_add_mod])
    have he_j : e_a j = ⟨(a + j.1) % k, Nat.mod_lt _ hk_pos⟩ :=
      Fin.ext (by dsimp [e_a, cycEquiv]; rw [Nat.add_comm j.1, Nat.mod_add_mod])
    exact e_a.injective (he_i.trans ((Fin.ext heq).trans he_j.symm))
  have hca_mod : ∀ (s : ℕ) (hs : s < k), c_a ⟨s, hs⟩ = c ⟨(a + s) % k, Nat.mod_lt _ hk_pos⟩ :=
    fun _ _ => rfl
  have hca_step : ∀ (s d : ℕ),
      c_a ⟨(s + d) % k, Nat.mod_lt _ hk_pos⟩ = c ⟨(a + s + d) % k, Nat.mod_lt _ hk_pos⟩ := by
    intro s d
    dsimp [c_a]; congr 1; apply Fin.ext; dsimp only
    rw [Nat.add_mod_mod, Nat.add_assoc]
  by_cases hr2 : 2 ≤ r
  · have hg_eq : runToGadget k hk4 c a r hr1 (by omega) =
        gadgetOpenChain k hk4 c_a r hr2 (by omega) := by
      dsimp [runToGadget]; rw [dif_pos hr2]
    rw [hg_eq]
    have hsides : ∀ t : Fin (r + 1),
        H.Adj (c_a ⟨t.1, by omega⟩) (c_a ⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) := by
      intro t
      rw [hca_mod t.1 (by omega), hca_step t.1 1]
      by_cases htl : t.1 < r
      · exact (hqt t.1 htl).1
      · have htr : t.1 = r := by omega
        have hprev := (hqt (r - 1) (by omega)).2.1
        have hf1 : (⟨(a + (r - 1) + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(a + t.1) % k, Nat.mod_lt _ hk_pos⟩ :=
          Fin.ext (by dsimp; congr 1; omega)
        have hf2 : (⟨(a + (r - 1) + 2) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
            ⟨(a + t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ :=
          Fin.ext (by dsimp; congr 1; omega)
        rwa [hf1, hf2] at hprev
    have hchords : ∀ t : Fin r,
        H.Adj (c_a ⟨t.1, by omega⟩) (c_a ⟨(t.1 + 2) % k, Nat.mod_lt _ hk_pos⟩) := by
      intro t
      rw [hca_mod t.1 (by omega), hca_step t.1 2]
      exact (hqt t.1 t.2).2.2
    refine ⟨valid_gadgetOpenChain k hk4 c_a hca_inj r hr2 (by omega) hkr hsides hchords, ?_, ?_⟩
    · intro e he
      simp only [gadgetOpenChain, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
      rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · left; exact ⟨t.1, by omega, by rw [hca_mod t.1 (by omega), hca_step t.1 1]⟩
      · right; exact ⟨t.1, t.2, by rw [hca_mod t.1 (by omega), hca_step t.1 2]⟩
    · dsimp only [gadgetOpenChain]
      intro b t ht
      have h0 : c ⟨(a + t) % k, Nat.mod_lt _ hk_pos⟩ = c_a ⟨t, by omega⟩ := (hca_mod t (by omega)).symm
      have h1 : c ⟨(a + t + 1) % k, Nat.mod_lt _ hk_pos⟩ = c_a ⟨(t + 1) % k, Nat.mod_lt _ hk_pos⟩ :=
        (hca_step t 1).symm
      have h2 : c ⟨(a + t + 2) % k, Nat.mod_lt _ hk_pos⟩ = c_a ⟨(t + 2) % k, Nat.mod_lt _ hk_pos⟩ :=
        (hca_step t 2).symm
      have hf1 : (⟨(t + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨t + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have he01 : s(c ⟨(a + t) % k, Nat.mod_lt _ hk_pos⟩, c ⟨(a + t + 1) % k, Nat.mod_lt _ hk_pos⟩) ∈
          (gadgetOpenChain k hk4 c_a r hr2 (by omega)).edges := by
        rw [h0, h1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩)
      have he12 : s(c ⟨(a + t + 1) % k, Nat.mod_lt _ hk_pos⟩, c ⟨(a + t + 2) % k, Nat.mod_lt _ hk_pos⟩) ∈
          (gadgetOpenChain k hk4 c_a r hr2 (by omega)).edges := by
        rw [h1, h2, hf1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨t + 1, by omega⟩, Finset.mem_univ _, rfl⟩)
      have he02 : s(c ⟨(a + t) % k, Nat.mod_lt _ hk_pos⟩, c ⟨(a + t + 2) % k, Nat.mod_lt _ hk_pos⟩) ∈
          (gadgetOpenChain k hk4 c_a r hr2 (by omega)).edges := by
        rw [h0, h2]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩)
      have hp01 : (c ⟨(a + t) % k, Nat.mod_lt _ hk_pos⟩, c ⟨(a + t + 1) % k, Nat.mod_lt _ hk_pos⟩) ∈
          openChainPos k hk4 c_a r (by omega) := by
        rw [h0, h1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨t, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hp12 : (c ⟨(a + t + 1) % k, Nat.mod_lt _ hk_pos⟩, c ⟨(a + t + 2) % k, Nat.mod_lt _ hk_pos⟩) ∈
          openChainPos k hk4 c_a r (by omega) := by
        rw [h1, h2, hf1]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨t + 1, by omega⟩, Finset.mem_univ _, rfl⟩)
      have hp20 : (c ⟨(a + t + 2) % k, Nat.mod_lt _ hk_pos⟩, c ⟨(a + t) % k, Nat.mod_lt _ hk_pos⟩) ∈
          openChainPos k hk4 c_a r (by omega) := by
        rw [h0, h2]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, rfl⟩)
      refine ⟨he01, he12, he02, ?_⟩
      by_cases hb : b ⟨0, Nat.zero_lt_succ 0⟩ = true
      · simp only [hb, ↓reduceIte]
        exact Or.inl ⟨hp01, hp12, hp20⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact Or.inr ⟨(mem_image_swap _ _ _).mpr hp12, (mem_image_swap _ _ _).mpr hp01,
                      (mem_image_swap _ _ _).mpr hp20⟩
  · have hr_eq1 : r = 1 := by omega
    subst hr_eq1
    have hg_eq : runToGadget k hk4 c a 1 hr1 (by omega) =
        gadgetK3 (c_a ⟨0, by omega⟩) (c_a ⟨1, by omega⟩) (c_a ⟨2, by omega⟩) := rfl
    rw [hg_eq]
    have h0 : c_a ⟨0, by omega⟩ = c ⟨(a + 0) % k, Nat.mod_lt _ hk_pos⟩ := rfl
    have h1 : c_a ⟨1, by omega⟩ = c ⟨(a + 0 + 1) % k, Nat.mod_lt _ hk_pos⟩ := rfl
    have h2 : c_a ⟨2, by omega⟩ = c ⟨(a + 0 + 2) % k, Nat.mod_lt _ hk_pos⟩ := rfl
    have hq0 := hqt 0 (by omega)
    refine ⟨valid_gadgetK3 (by rw [h0, h1]; exact hq0.1) (by rw [h1, h2]; exact hq0.2.1)
              (by rw [h2, h0]; exact hq0.2.2.symm), ?_, ?_⟩
    · intro e he
      simp only [gadgetK3, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact Or.inl ⟨0, by omega, by rw [h0, h1]⟩
      · refine Or.inl ⟨1, by omega, ?_⟩
        rw [h1, h2]
      · exact Or.inr ⟨0, by omega, by rw [Sym2.eq_swap, h0, h2]⟩
    · intro b t ht
      have ht0 : t = 0 := by omega
      subst ht0
      rw [← h0, ← h1, ← h2]
      refine ⟨by simp [gadgetK3], by simp [gadgetK3], by simp [gadgetK3, Sym2.eq_swap], ?_⟩
      exact Or.inl ⟨by simp [gadgetK3], by simp [gadgetK3], by simp [gadgetK3]⟩

lemma list_attach_pairwise {α : Type*} {R : α → α → Prop} {L : List α}
    (h : L.Pairwise R) : L.attach.Pairwise (fun a b => R a.1 b.1) := by
  rw [List.pairwise_iff_get] at h ⊢
  intro i j hij
  have hi : (L.attach.get i).1 = L.get ⟨i.1, by simpa using i.2⟩ := by simp
  have hj : (L.attach.get j).1 = L.get ⟨j.1, by simpa using j.2⟩ := by simp
  rw [hi, hj]
  exact h ⟨i.1, by simpa using i.2⟩ ⟨j.1, by simpa using j.2⟩ hij

/-- Open-chain run list on `c : Fin k → V` (`4 ≤ k`) over prefix `m ≤ k - 1` (`m ≤ 2` if `k = 4`). -/
lemma openRuns_gadgets_spec {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {τ : V ≃ V}
    (k : ℕ) (hk4 : 4 ≤ k) (c : Fin k → V)
    (hc_inj : Function.Injective c)
    (hc_step : ∀ i : Fin k, τ (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
    (m : ℕ) (hm_lt : m < k) (hkm : 5 ≤ k ∨ m ≤ 2)
    (hm_tail : ∀ i : Fin k, m ≤ i.1 →
      ¬ (H.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) ∧
         H.Adj (c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩)
               (c ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩) ∧
         H.Adj (c i) (c ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩))) :
    ∃ gs : List (Gadget V),
      (∀ g ∈ gs, ValidGadget H g) ∧
      (∀ g ∈ gs, ∀ e ∈ g.edges, ∀ x ∈ e, x ∈ Finset.univ.image c) ∧
      gs.Pairwise (fun g₁ g₂ => Disjoint g₁.edges g₂.edges) ∧
      (∀ (O : Finset (V × V)),
        (∀ u w, H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)) →
        (∀ u w, ¬ ((u, w) ∈ O ∧ (w, u) ∈ O)) →
        (∀ g ∈ gs, ∃ bg : Fin g.ports.length → Bool,
          ∀ u w, s(u, w) ∈ g.edges → ((u, w) ∈ O ↔ (u, w) ∈ g.orient bg)) →
        ∀ u v w, u ∈ Finset.univ.image c → v ∈ Finset.univ.image c → w ∈ Finset.univ.image c →
          (Ht H τ).Adj u v → (Ht H τ).Adj v w → (u, v) ∈ O → (v, w) ∈ O → (u, w) ∉ O) := by
  have hk_pos : 0 < k := by omega
  let P : ℕ → Bool := fun j =>
    if hj : j < k then
      decide (H.Adj (c ⟨j, hj⟩) (c ⟨(j + 1) % k, Nat.mod_lt _ hk_pos⟩) ∧
              H.Adj (c ⟨(j + 1) % k, Nat.mod_lt _ hk_pos⟩) (c ⟨(j + 2) % k, Nat.mod_lt _ hk_pos⟩) ∧
              H.Adj (c ⟨j, hj⟩) (c ⟨(j + 2) % k, Nat.mod_lt _ hk_pos⟩))
    else false
  obtain ⟨hruns_val, hruns_pair, hruns_cov⟩ := trueRuns_spec P m
  let runs := trueRuns P m
  let gs : List (Gadget V) := runs.attach.map (fun ⟨p, hp⟩ =>
    have h1 := (hruns_val p hp).1
    have h2 : p.2 < k := by have := (hruns_val p hp).2.1; omega
    runToGadget k hk4 c p.1 p.2 h1 h2)
  have hP_iff : ∀ (j : ℕ) (hj : j < k), P j = true ↔
      (H.Adj (c ⟨j, hj⟩) (c ⟨(j + 1) % k, Nat.mod_lt _ hk_pos⟩) ∧
       H.Adj (c ⟨(j + 1) % k, Nat.mod_lt _ hk_pos⟩) (c ⟨(j + 2) % k, Nat.mod_lt _ hk_pos⟩) ∧
       H.Adj (c ⟨j, hj⟩) (c ⟨(j + 2) % k, Nat.mod_lt _ hk_pos⟩)) := by
    intro j hj
    dsimp only [P]
    rw [dif_pos hj, decide_eq_true_iff]
  have hrun_prop : ∀ p (hp : p ∈ runs),
      let h1 := (hruns_val p hp).1
      let h2 : p.2 < k := by have := (hruns_val p hp).2.1; omega
      let g := runToGadget k hk4 c p.1 p.2 h1 h2
      ValidGadget H g ∧
      (∀ e ∈ g.edges,
        (∃ t ≤ p.2, e = s(c ⟨(p.1 + t) % k, Nat.mod_lt _ hk_pos⟩,
                          c ⟨(p.1 + t + 1) % k, Nat.mod_lt _ hk_pos⟩)) ∨
        (∃ t < p.2, e = s(c ⟨(p.1 + t) % k, Nat.mod_lt _ hk_pos⟩,
                          c ⟨(p.1 + t + 2) % k, Nat.mod_lt _ hk_pos⟩))) ∧
      (∀ (b : Fin g.ports.length → Bool) (t : ℕ) (ht : t < p.2),
        let v0 := c ⟨(p.1 + t) % k, Nat.mod_lt _ hk_pos⟩
        let v1 := c ⟨(p.1 + t + 1) % k, Nat.mod_lt _ hk_pos⟩
        let v2 := c ⟨(p.1 + t + 2) % k, Nat.mod_lt _ hk_pos⟩
        s(v0, v1) ∈ g.edges ∧ s(v1, v2) ∈ g.edges ∧ s(v0, v2) ∈ g.edges ∧
        (((v0, v1) ∈ g.orient b ∧ (v1, v2) ∈ g.orient b ∧ (v2, v0) ∈ g.orient b) ∨
         ((v2, v1) ∈ g.orient b ∧ (v1, v0) ∈ g.orient b ∧ (v0, v2) ∈ g.orient b))) := by
    intro p hp
    have har : p.1 + p.2 < k := by have := (hruns_val p hp).2.1; omega
    have hkr : 5 ≤ k ∨ p.2 ≤ 2 := by
      rcases hkm with hk5 | hm2
      · exact Or.inl hk5
      · have := (hruns_val p hp).2.1; exact Or.inr (by omega)
    exact runToGadget_edges_spec k hk4 c hc_inj p.1 p.2 (hruns_val p hp).1 har hkr
      (fun t ht => by
        have hlt : p.1 + t < k := by omega
        have hf : (⟨(p.1 + t) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨p.1 + t, hlt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt hlt)
        rw [hf]
        exact (hP_iff (p.1 + t) hlt).mp ((hruns_val p hp).2.2 t ht))
  refine ⟨gs, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hg
    exact (hrun_prop p hp).1
  · intro g hg e he x hx
    obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hg
    rcases (hrun_prop p hp).2.1 e he with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩ <;>
    (rcases Sym2.mem_iff.mp hx with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
  · -- Pairwise disjointness of `g.edges` across runs
    rw [List.pairwise_map]
    refine (list_attach_pairwise hruns_pair).imp_of_mem ?_
    rintro ⟨p, hp⟩ ⟨q, hq⟩ _ _ hgap
    dsimp only at hgap
    rw [Finset.disjoint_left]
    intro ed hep heq_ed
    have hp_le := (hruns_val p hp).2.1
    have hq_le := (hruns_val q hq).2.1
    rcases (hrun_prop p hp).2.1 ed hep with ⟨tp, htp, rfl⟩ | ⟨tp, htp, rfl⟩ <;>
    rcases (hrun_prop q hq).2.1 _ heq_ed with ⟨tq, htq, hsym⟩ | ⟨tq, htq, hsym⟩
    · have hmod_p : (p.1 + tp) % k = p.1 + tp := Nat.mod_eq_of_lt (by omega)
      have hmod_q : (q.1 + tq) % k = q.1 + tq := Nat.mod_eq_of_lt (by omega)
      rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, e2⟩
      · have h1 := congrArg Fin.val (hc_inj e1); dsimp only at h1; rw [hmod_p, hmod_q] at h1; omega
      · have f1 := congrArg Fin.val (hc_inj e1); dsimp only at f1; rw [hmod_p] at f1
        have f2 := congrArg Fin.val (hc_inj e2); dsimp only at f2; rw [hmod_q] at f2
        exact side_no_rev_idx (by omega) (by omega : q.1 + tq < k) ⟨f1, f2⟩
    · have hmod_p : (p.1 + tp) % k = p.1 + tp := Nat.mod_eq_of_lt (by omega)
      have hmod_q : (q.1 + tq) % k = q.1 + tq := Nat.mod_eq_of_lt (by omega)
      rcases Sym2.eq_iff.mp hsym with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have f1 := congrArg Fin.val (hc_inj e1); dsimp only at f1; rw [hmod_p, hmod_q] at f1
        have f2 := congrArg Fin.val (hc_inj e2); dsimp only at f2
        exact side_ne_chord_idx hk4 (by omega) (by omega) (Or.inl ⟨f1, f2⟩)
      · have f1 := congrArg Fin.val (hc_inj e1); dsimp only at f1; rw [hmod_p] at f1
        have f2 := congrArg Fin.val (hc_inj e2); dsimp only at f2; rw [hmod_q] at f2
        exact side_ne_chord_idx hk4 (by omega) (by omega) (Or.inr ⟨f1, f2⟩)
    · have hmod_p : (p.1 + tp) % k = p.1 + tp := Nat.mod_eq_of_lt (by omega)
      have hmod_q : (q.1 + tq) % k = q.1 + tq := Nat.mod_eq_of_lt (by omega)
      rcases Sym2.eq_iff.mp hsym with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · have f1 := (congrArg Fin.val (hc_inj e1)).symm; dsimp only at f1; rw [hmod_p, hmod_q] at f1
        have f2 := (congrArg Fin.val (hc_inj e2)).symm; dsimp only at f2
        exact side_ne_chord_idx hk4 (by omega) (by omega) (Or.inl ⟨f1, f2⟩)
      · have f1 := (congrArg Fin.val (hc_inj e2)).symm; dsimp only at f1; rw [hmod_q] at f1
        have f2 := (congrArg Fin.val (hc_inj e1)).symm; dsimp only at f2; rw [hmod_p] at f2
        exact side_ne_chord_idx hk4 (by omega) (by omega) (Or.inr ⟨f1, f2⟩)
    · have hmod_p : (p.1 + tp) % k = p.1 + tp := Nat.mod_eq_of_lt (by omega)
      have hmod_q : (q.1 + tq) % k = q.1 + tq := Nat.mod_eq_of_lt (by omega)
      rcases Sym2.eq_iff.mp hsym with ⟨e1, _⟩ | ⟨e1, e2⟩
      · have h1 := congrArg Fin.val (hc_inj e1); dsimp only at h1; rw [hmod_p, hmod_q] at h1; omega
      · have f1 := congrArg Fin.val (hc_inj e1); dsimp only at f1; rw [hmod_p] at f1
        have f2 := congrArg Fin.val (hc_inj e2); dsimp only at f2; rw [hmod_q] at f2
        have hcond : 5 ≤ k ∨ (p.1 + tp < 2 ∧ q.1 + tq < 2) := by
          rcases hkm with hk5 | hm2
          · exact Or.inl hk5
          · exact Or.inr ⟨by omega, by omega⟩
        exact chord_no_rev_idx hk4 (by omega) hcond ⟨f1, f2⟩
  · -- `no_trans_trapped` on `Finset.univ.image c`
    intro O hO_adj hO_asym hO_gad u v w huC hvC hwC huv hvw huvO hvwO huwO
    have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
    have huw_H : H.Adj u w := (hO_adj u w).mpr (Or.inl huwO)
    obtain ⟨_, i, rfl, huw_cases, hside1, hside2, _⟩ :=
      orbit_trapped_2path (by omega) hc_inj hc_step huC hvC hwC huw_ne huv hvw
    have hchord : H.Adj (c i) (c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩) := by
      rcases huw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huw_H
      · exact huw_H.symm
    have hi_lt_m : i.1 < m := by
      by_contra hge
      exact hm_tail i (by omega) ⟨hside1, hside2, hchord⟩
    have hPi : P i.1 = true := (hP_iff i.1 i.2).mpr ⟨hside1, hside2, hchord⟩
    obtain ⟨p, hp, hle_i, hlt_i⟩ := hruns_cov i.1 hi_lt_m hPi
    let t := i.1 - p.1
    have ht_lt : t < p.2 := by omega
    have hpt_eq : p.1 + t = i.1 := by omega
    let g := runToGadget k hk4 c p.1 p.2 (hruns_val p hp).1 (by have := (hruns_val p hp).2.1; omega)
    have hg_mem : g ∈ gs := List.mem_map.mpr ⟨⟨p, hp⟩, List.mem_attach _ _, rfl⟩
    obtain ⟨bg, hbg⟩ := hO_gad g hg_mem
    obtain ⟨he01, he12, he02, hcyc_gad⟩ := (hrun_prop p hp).2.2 bg t ht_lt
    have hf0 : (⟨(p.1 + t) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i :=
      Fin.ext (by dsimp; rw [hpt_eq, Nat.mod_eq_of_lt i.2])
    have hf1 : (⟨(p.1 + t + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
        ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by dsimp; rw [hpt_eq])
    have hf2 : (⟨(p.1 + t + 2) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
        ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by dsimp; rw [hpt_eq])
    rw [hf0, hf1] at he01
    rw [hf1, hf2] at he12
    rw [hf0, hf2] at he02
    rw [hf0, hf1, hf2] at hcyc_gad
    have hcyc_O :
        (((c i, c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) ∈ O ∧
          (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩, c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩) ∈ O ∧
          (c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩, c i) ∈ O) ∨
         ((c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩, c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) ∈ O ∧
          (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩, c i) ∈ O ∧
          (c i, c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩) ∈ O)) := by
      rcases hcyc_gad with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
      · exact Or.inl ⟨(hbg _ _ he01).mpr c1, (hbg _ _ he12).mpr c2,
                      (hbg _ _ (by rwa [Sym2.eq_swap])).mpr c3⟩
      · exact Or.inr ⟨(hbg _ _ (by rwa [Sym2.eq_swap])).mpr c1,
                      (hbg _ _ (by rwa [Sym2.eq_swap])).mpr c2, (hbg _ _ he02).mpr c3⟩
    exact no_trans_of_directed_3cycle hO_asym hcyc_O huw_cases huvO hvwO huwO

/-- Symmetry-friendly 4-cycle 2-path disjunction `Swap4 a a' d d' u v w`. -/
def Swap4 {V : Type*} (a a' d d' u v w : V) : Prop :=
  (u = d ∧ w = d' ∧ (v = a ∨ v = a')) ∨
  (u = d' ∧ w = d ∧ (v = a ∨ v = a')) ∨
  (u = a ∧ w = a' ∧ (v = d ∨ v = d')) ∨
  (u = a' ∧ w = a ∧ (v = d ∨ v = d'))

lemma swap4_swap_a {V : Type*} {a a' d d' u v w : V}
    (h : Swap4 a a' d d' u v w) : Swap4 a' a d d' u v w := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨h1, h2, h3.symm⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3.symm⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))

lemma swap4_swap_d {V : Type*} {a a' d d' u v w : V}
    (h : Swap4 a a' d d' u v w) : Swap4 a a' d' d u v w := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3.symm⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2, h3.symm⟩))

lemma swap4_edges_mem_K4 {V : Type*} [DecidableEq V] {a a' d d' u v w : V}
    (h : Swap4 a a' d d' u v w) :
    s(u, v) ∈ (gadgetK4 d d' a a').edges ∧
    s(v, w) ∈ (gadgetK4 d d' a a').edges ∧
    s(u, w) ∈ (gadgetK4 d d' a a').edges := by
  rcases h with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
                ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
    simp [gadgetK4]

lemma swap2_edges_mem_C4_1 {V : Type*} [DecidableEq V] {a a' d d' u v w : V}
    (h : (u = d ∧ w = d' ∧ (v = a ∨ v = a')) ∨ (u = d' ∧ w = d ∧ (v = a ∨ v = a'))) :
    s(u, v) ∈ (gadgetCycle4_1 d d' a a').edges ∧
    s(v, w) ∈ (gadgetCycle4_1 d d' a a').edges ∧
    s(u, w) ∈ (gadgetCycle4_1 d d' a a').edges := by
  rcases h with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ <;>
    simp [gadgetCycle4_1]

lemma no_trans_six_orient {V : Type*} [DecidableEq V]
    (a a' d d' u v w : V)
    (haa' : a ≠ a') (hdd' : d ≠ d') (hda : d ≠ a) (hd'a : d' ≠ a) (hda' : d ≠ a') (hd'a' : d' ≠ a')
    (hcases : Swap4 a a' d d' u v w)
    (g1 : (u, v) ∈ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)))
    (g2 : (v, w) ∈ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V))) :
    (u, w) ∉ ({(a, a'), (d', d), (d, a), (a, d'), (d, a'), (a', d')} : Finset (V × V)) := by
  intro g3
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at g1 g2 g3
  rcases hcases with ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩ |
                     ⟨rfl, rfl, rfl | rfl⟩ | ⟨rfl, rfl, rfl | rfl⟩
  · rcases g3 with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩
    · exact hda e1
    · exact hdd' e1
    · exact hd'a e2
    · exact hda e1
    · exact hd'a' e2
    · exact hda' e1
  · rcases g3 with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩
    · exact hda e1
    · exact hdd' e1
    · exact hd'a e2
    · exact hda e1
    · exact hd'a' e2
    · exact hda' e1
  · rcases g1 with ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact hd'a e1
    · exact hda e2.symm
    · exact hdd' e1.symm
    · exact hd'a e1
    · exact hdd' e1.symm
    · exact hd'a' e1
  · rcases g1 with ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact hd'a e1
    · exact hda' e2.symm
    · exact hdd' e1.symm
    · exact hd'a e1
    · exact hdd' e1.symm
    · exact hd'a' e1
  · rcases g1 with ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact hda' e2
    · exact hd'a e1.symm
    · exact hda e1.symm
    · exact hdd' e2
    · exact hda e1.symm
    · exact haa' e1
  · rcases g2 with ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact hd'a e1
    · exact hda' e2.symm
    · exact hdd' e1.symm
    · exact hd'a e1
    · exact hdd' e1.symm
    · exact hd'a' e1
  · rcases g1 with ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨_, e2⟩
    · exact haa' e1.symm
    · exact hd'a' e1.symm
    · exact hda' e1.symm
    · exact haa' e1.symm
    · exact hda' e1.symm
    · exact hdd' e2
  · rcases g2 with ⟨e1, _⟩ | ⟨_, e2⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩ | ⟨e1, _⟩
    · exact hd'a e1
    · exact hda e2.symm
    · exact hdd' e1.symm
    · exact hd'a e1
    · exact hdd' e1.symm
    · exact hd'a' e1

/-- Gadget extraction for a `k = 3` `τ`-orbit `c : Fin 3 → V`. -/
lemma single_orbit_k3_spec {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {τ : V ≃ V}
    (c : Fin 3 → V) (hc_inj : Function.Injective c)
    (hc_step : ∀ i : Fin 3, τ (c i) = c ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩) :
    let C := Finset.univ.image c
    ∃ gs : List (Gadget V),
      (∀ g ∈ gs, ValidGadget H g) ∧
      (∀ g ∈ gs, ∀ e ∈ g.edges, ∀ x ∈ e, x ∈ C) ∧
      gs.Pairwise (fun g₁ g₂ => Disjoint g₁.edges g₂.edges) ∧
      (∀ (O : Finset (V × V)),
        (∀ u w, H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)) →
        (∀ u w, ¬ ((u, w) ∈ O ∧ (w, u) ∈ O)) →
        (∀ g ∈ gs, ∃ bg : Fin g.ports.length → Bool,
          ∀ u w, s(u, w) ∈ g.edges → ((u, w) ∈ O ↔ (u, w) ∈ g.orient bg)) →
        (∀ u v w, u ∈ C → v ∈ C → w ∈ C →
          (Ht H τ).Adj u v → (Ht H τ).Adj v w → (u, v) ∈ O → (v, w) ∈ O → (u, w) ∉ O) ∧
        (∀ u v w, u ∈ C → v ∈ C → w ∈ C →
          u ≠ w → (Ht H τ).Adj u v → (Ht H τ).Adj v w → ¬ H.Adj u w → (τ u = w ∨ τ w = u) →
          ((u, v) ∈ O ↔ (v, w) ∈ O))) := by
  intro C
  have hp2_case : ∀ (x y z : V),
      x ∈ C → y ∈ C → z ∈ C → x ≠ z →
      (∀ i : Fin 3, (c i = x ∧ c ⟨(i.1 + 1) % 3, by omega⟩ = y ∧ c ⟨(i.1 + 2) % 3, by omega⟩ = z) ∨
                    (c i = y ∧ c ⟨(i.1 + 1) % 3, by omega⟩ = z ∧ c ⟨(i.1 + 2) % 3, by omega⟩ = x) ∨
                    (c i = z ∧ c ⟨(i.1 + 1) % 3, by omega⟩ = x ∧ c ⟨(i.1 + 2) % 3, by omega⟩ = y)) →
      H.Adj x y → H.Adj y z → ¬ H.Adj x z →
      ∃ gs : List (Gadget V),
        (∀ g ∈ gs, ValidGadget H g) ∧
        (∀ g ∈ gs, ∀ e ∈ g.edges, ∀ a ∈ e, a ∈ C) ∧
        gs.Pairwise (fun g₁ g₂ => Disjoint g₁.edges g₂.edges) ∧
        (∀ (O : Finset (V × V)),
          (∀ u w, H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)) →
          (∀ u w, ¬ ((u, w) ∈ O ∧ (w, u) ∈ O)) →
          (∀ g ∈ gs, ∃ bg : Fin g.ports.length → Bool,
            ∀ u w, s(u, w) ∈ g.edges → ((u, w) ∈ O ↔ (u, w) ∈ g.orient bg)) →
          (∀ u v w, u ∈ C → v ∈ C → w ∈ C →
            (Ht H τ).Adj u v → (Ht H τ).Adj v w → (u, v) ∈ O → (v, w) ∈ O → (u, w) ∉ O) ∧
          (∀ u v w, u ∈ C → v ∈ C → w ∈ C →
            u ≠ w → (Ht H τ).Adj u v → (Ht H τ).Adj v w → ¬ H.Adj u w → (τ u = w ∨ τ w = u) →
            ((u, v) ∈ O ↔ (v, w) ∈ O))) := by
    intro x y z hxC hyC hzC hxz_ne hrot hxy hyz hnot_xz
    refine ⟨[gadgetP2 x y z], ?_, ?_, List.pairwise_singleton _ _, ?_⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; exact valid_gadgetP2 hxy hyz hxz_ne
    · intro g hg e he a ha
      rw [List.mem_singleton] at hg; subst hg
      simp only [gadgetP2, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl <;> rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption
    · intro O hO_adj hO_asym hO_gad
      obtain ⟨bg, hbg⟩ := hO_gad (gadgetP2 x y z) (List.mem_singleton_self _)
      have he_xy : s(x, y) ∈ (gadgetP2 x y z).edges := by simp [gadgetP2]
      have he_yz : s(y, z) ∈ (gadgetP2 x y z).edges := by simp [gadgetP2]
      have hcons_xyz : ((x, y) ∈ O ∧ (y, z) ∈ O) ∨ ((z, y) ∈ O ∧ (y, x) ∈ O) := by
        have hor_xy := hbg x y he_xy
        have hor_yz := hbg y z he_yz
        have hor_zy := hbg z y (by rwa [Sym2.eq_swap])
        have hor_yx := hbg y x (by rwa [Sym2.eq_swap])
        dsimp only [gadgetP2] at bg hor_xy hor_yz hor_zy hor_yx
        by_cases hb : bg ⟨0, Nat.zero_lt_succ 0⟩ = true
        · left; exact ⟨hor_xy.mpr (by rw [if_pos hb]; simp),
                       hor_yz.mpr (by rw [if_pos hb]; simp)⟩
        · right; exact ⟨hor_zy.mpr (by rw [if_neg hb]; simp),
                        hor_yx.mpr (by rw [if_neg hb]; simp)⟩
      refine ⟨?_, ?_⟩
      · intro u v w huC hvC hwC huv hvw huvO hvwO huwO
        have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
        have huw_H : H.Adj u w := (hO_adj u w).mpr (Or.inl huwO)
        obtain ⟨_, i, rfl, huw_c, hs1, hs2, _⟩ :=
          orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
        rcases hrot i with ⟨e0, _, e2⟩ | ⟨_, e1, e2⟩ | ⟨e0, e1, _⟩
        · rcases huw_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [e0, e2] at huw_H; exact hnot_xz huw_H
          · rw [e0, e2] at huw_H; exact hnot_xz huw_H.symm
        · rw [e1, e2] at hs2; exact hnot_xz hs2.symm
        · rw [e0, e1] at hs1; exact hnot_xz hs1.symm
      · intro u v w huC hvC hwC huw_ne huv hvw _ _
        obtain ⟨_, i, rfl, huw_c, hs1, hs2, _⟩ :=
          orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
        rcases hrot i with ⟨e0, e1, e2⟩ | ⟨_, e1, e2⟩ | ⟨e0, e1, _⟩
        · rw [e1]
          rcases huw_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [e0, e2]
            rcases hcons_xyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨fun _ => h2, fun _ => h1⟩
            · exact ⟨fun h => absurd h (fun h' => hO_asym x y ⟨h', h2⟩),
                     fun h => absurd h (fun h' => hO_asym y z ⟨h', h1⟩)⟩
          · rw [e0, e2]
            rcases hcons_xyz with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨fun h => absurd h (fun h' => hO_asym y z ⟨h2, h'⟩),
                     fun h => absurd h (fun h' => hO_asym x y ⟨h1, h'⟩)⟩
            · exact ⟨fun _ => h2, fun _ => h1⟩
        · rw [e1, e2] at hs2; exact (hnot_xz hs2.symm).elim
        · rw [e0, e1] at hs1; exact (hnot_xz hs1.symm).elim
  let c0 := c ⟨0, by decide⟩
  let c1 := c ⟨1, by decide⟩
  let c2 := c ⟨2, by decide⟩
  have h01_ne : c0 ≠ c1 := fun h => absurd (hc_inj h) (by decide)
  have h12_ne : c1 ≠ c2 := fun h => absurd (hc_inj h) (by decide)
  have h20_ne : c2 ≠ c0 := fun h => absurd (hc_inj h) (by decide)
  have hc0_C : c0 ∈ C := Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩
  have hc1_C : c1 ∈ C := Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩
  have hc2_C : c2 ∈ C := Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩
  have hrot012 : ∀ i : Fin 3,
      (c i = c0 ∧ c ⟨(i.1 + 1) % 3, by omega⟩ = c1 ∧ c ⟨(i.1 + 2) % 3, by omega⟩ = c2) ∨
      (c i = c1 ∧ c ⟨(i.1 + 1) % 3, by omega⟩ = c2 ∧ c ⟨(i.1 + 2) % 3, by omega⟩ = c0) ∨
      (c i = c2 ∧ c ⟨(i.1 + 1) % 3, by omega⟩ = c0 ∧ c ⟨(i.1 + 2) % 3, by omega⟩ = c1) := by
    intro i; fin_cases i
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
  by_cases h01 : H.Adj c0 c1 <;> by_cases h12 : H.Adj c1 c2 <;> by_cases h20 : H.Adj c2 c0
  · refine ⟨[gadgetK3 c0 c1 c2], ?_, ?_, List.pairwise_singleton _ _, ?_⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg; exact valid_gadgetK3 h01 h12 h20
    · intro g hg e he a ha
      rw [List.mem_singleton] at hg; subst hg
      simp only [gadgetK3, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption
    · intro O _ hO_asym hO_gad
      obtain ⟨bg, hbg⟩ := hO_gad (gadgetK3 c0 c1 c2) (List.mem_singleton_self _)
      have hc01O : (c0, c1) ∈ O := (hbg c0 c1 (by simp [gadgetK3])).mpr (by simp [gadgetK3])
      have hc12O : (c1, c2) ∈ O := (hbg c1 c2 (by simp [gadgetK3])).mpr (by simp [gadgetK3])
      have hc20O : (c2, c0) ∈ O := (hbg c2 c0 (by simp [gadgetK3])).mpr (by simp [gadgetK3])
      refine ⟨?_, ?_⟩
      · intro u v w huC hvC hwC huv hvw huvO hvwO huwO
        have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
        obtain ⟨_, i, rfl, huw_c, _, _, _⟩ :=
          orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
        rcases hrot012 i with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
        · rw [e1] at huvO hvwO; rw [e0, e2] at huw_c
          exact no_trans_of_directed_3cycle hO_asym (Or.inl ⟨hc01O, hc12O, hc20O⟩) huw_c huvO hvwO huwO
        · rw [e1] at huvO hvwO; rw [e0, e2] at huw_c
          exact no_trans_of_directed_3cycle hO_asym (Or.inl ⟨hc12O, hc20O, hc01O⟩) huw_c huvO hvwO huwO
        · rw [e1] at huvO hvwO; rw [e0, e2] at huw_c
          exact no_trans_of_directed_3cycle hO_asym (Or.inl ⟨hc20O, hc01O, hc12O⟩) huw_c huvO hvwO huwO
      · intro u v w huC hvC hwC huw_ne huv hvw hnot_uw _
        obtain ⟨_, i, rfl, huw_c, _, _, _⟩ :=
          orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
        rcases hrot012 i with ⟨e0, _, e2⟩ | ⟨e0, _, e2⟩ | ⟨e0, _, e2⟩ <;>
        (rcases huw_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e0, e2] at hnot_uw)
        · exact (hnot_uw h20.symm).elim
        · exact (hnot_uw h20).elim
        · exact (hnot_uw h01.symm).elim
        · exact (hnot_uw h01).elim
        · exact (hnot_uw h12.symm).elim
        · exact (hnot_uw h12).elim
  · exact hp2_case c0 c1 c2 hc0_C hc1_C hc2_C h20_ne.symm hrot012 h01 h12 (fun h => h20 h.symm)
  · exact hp2_case c2 c0 c1 hc2_C hc0_C hc1_C h12_ne.symm
      (fun i => by rcases hrot012 i with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
      h20 h01 (fun h => h12 h.symm)
  · refine ⟨[], by simp, by simp, List.Pairwise.nil, fun O _ hO_asym _ => ⟨?_, ?_⟩⟩
    · intro u v w huC hvC hwC huv hvw huvO hvwO _
      have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
      obtain ⟨_, i, _, _, hs1, hs2, _⟩ := orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      rcases hrot012 i with ⟨_, e1, e2⟩ | ⟨e0, e1, _⟩ | ⟨e0, e1, _⟩
      · rw [e1, e2] at hs2; exact h12 hs2
      · rw [e0, e1] at hs1; exact h12 hs1
      · rw [e0, e1] at hs1; exact h20 hs1
    · intro u v w huC hvC hwC huw_ne huv hvw _ _
      obtain ⟨_, i, _, _, hs1, hs2, _⟩ := orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      rcases hrot012 i with ⟨_, e1, e2⟩ | ⟨e0, e1, _⟩ | ⟨e0, e1, _⟩
      · rw [e1, e2] at hs2; exact (h12 hs2).elim
      · rw [e0, e1] at hs1; exact (h12 hs1).elim
      · rw [e0, e1] at hs1; exact (h20 hs1).elim
  · exact hp2_case c1 c2 c0 hc1_C hc2_C hc0_C h01_ne.symm
      (fun i => by rcases hrot012 i with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      h12 h20 (fun h => h01 h.symm)
  · refine ⟨[], by simp, by simp, List.Pairwise.nil, fun O _ hO_asym _ => ⟨?_, ?_⟩⟩
    · intro u v w huC hvC hwC huv hvw huvO hvwO _
      have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
      obtain ⟨_, i, _, _, hs1, hs2, _⟩ := orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      rcases hrot012 i with ⟨e0, e1, _⟩ | ⟨_, e1, e2⟩ | ⟨e0, e1, _⟩
      · rw [e0, e1] at hs1; exact h01 hs1
      · rw [e1, e2] at hs2; exact h20 hs2
      · rw [e0, e1] at hs1; exact h20 hs1
    · intro u v w huC hvC hwC huw_ne huv hvw _ _
      obtain ⟨_, i, _, _, hs1, hs2, _⟩ := orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      rcases hrot012 i with ⟨e0, e1, _⟩ | ⟨_, e1, e2⟩ | ⟨e0, e1, _⟩
      · rw [e0, e1] at hs1; exact (h01 hs1).elim
      · rw [e1, e2] at hs2; exact (h20 hs2).elim
      · rw [e0, e1] at hs1; exact (h20 hs1).elim
  · refine ⟨[], by simp, by simp, List.Pairwise.nil, fun O _ hO_asym _ => ⟨?_, ?_⟩⟩
    · intro u v w huC hvC hwC huv hvw huvO hvwO _
      have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
      obtain ⟨_, i, _, _, hs1, hs2, _⟩ := orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      rcases hrot012 i with ⟨e0, e1, _⟩ | ⟨e0, e1, _⟩ | ⟨_, e1, e2⟩
      · rw [e0, e1] at hs1; exact h01 hs1
      · rw [e0, e1] at hs1; exact h12 hs1
      · rw [e1, e2] at hs2; exact h01 hs2
    · intro u v w huC hvC hwC huw_ne huv hvw _ _
      obtain ⟨_, i, _, _, hs1, hs2, _⟩ := orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      rcases hrot012 i with ⟨e0, e1, _⟩ | ⟨e0, e1, _⟩ | ⟨_, e1, e2⟩
      · rw [e0, e1] at hs1; exact (h01 hs1).elim
      · rw [e0, e1] at hs1; exact (h12 hs1).elim
      · rw [e1, e2] at hs2; exact (h01 hs2).elim
  · refine ⟨[], by simp, by simp, List.Pairwise.nil, fun O _ hO_asym _ => ⟨?_, ?_⟩⟩
    · intro u v w huC hvC hwC huv hvw huvO hvwO _
      have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
      obtain ⟨_, i, _, _, hs1, _, _⟩ := orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      rcases hrot012 i with ⟨e0, e1, _⟩ | ⟨e0, e1, _⟩ | ⟨e0, e1, _⟩
      · rw [e0, e1] at hs1; exact h01 hs1
      · rw [e0, e1] at hs1; exact h12 hs1
      · rw [e0, e1] at hs1; exact h20 hs1
    · intro u v w huC hvC hwC huw_ne huv hvw _ _
      obtain ⟨_, i, _, _, hs1, _, _⟩ := orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      rcases hrot012 i with ⟨e0, e1, _⟩ | ⟨e0, e1, _⟩ | ⟨e0, e1, _⟩
      · rw [e0, e1] at hs1; exact (h01 hs1).elim
      · rw [e0, e1] at hs1; exact (h12 hs1).elim
      · rw [e0, e1] at hs1; exact (h20 hs1).elim

/-- Gadget extraction for a `k = 4` `τ`-orbit `c : Fin 4 → V` when all 4 sides lie in `H`. -/
lemma single_orbit_k4_sides_spec {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {τ : V ≃ V}
    (c : Fin 4 → V) (hc_inj : Function.Injective c)
    (hc_step : ∀ i : Fin 4, τ (c i) = c ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩)
    (hall_sides : ∀ i : Fin 4, H.Adj (c i) (c ⟨(i.1 + 1) % 4, Nat.mod_lt _ (by decide)⟩)) :
    let C := Finset.univ.image c
    ∃ gs : List (Gadget V),
      (∀ g ∈ gs, ValidGadget H g) ∧
      (∀ g ∈ gs, ∀ e ∈ g.edges, ∀ x ∈ e, x ∈ C) ∧
      gs.Pairwise (fun g₁ g₂ => Disjoint g₁.edges g₂.edges) ∧
      (∀ (O : Finset (V × V)),
        (∀ u w, H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)) →
        (∀ u w, ¬ ((u, w) ∈ O ∧ (w, u) ∈ O)) →
        (∀ g ∈ gs, ∃ bg : Fin g.ports.length → Bool,
          ∀ u w, s(u, w) ∈ g.edges → ((u, w) ∈ O ↔ (u, w) ∈ g.orient bg)) →
        ∀ u v w, u ∈ C → v ∈ C → w ∈ C →
          (Ht H τ).Adj u v → (Ht H τ).Adj v w → (u, v) ∈ O → (v, w) ∈ O → (u, w) ∉ O) := by
  intro C
  let c0 := c ⟨0, by decide⟩
  let c1 := c ⟨1, by decide⟩
  let c2 := c ⟨2, by decide⟩
  let c3 := c ⟨3, by decide⟩
  have hs01 : H.Adj c0 c1 := by simpa [c0, c1] using hall_sides ⟨0, by decide⟩
  have hs12 : H.Adj c1 c2 := by simpa [c1, c2] using hall_sides ⟨1, by decide⟩
  have hs23 : H.Adj c2 c3 := by simpa [c2, c3] using hall_sides ⟨2, by decide⟩
  have hs30 : H.Adj c3 c0 := by simpa [c3, c0] using hall_sides ⟨3, by decide⟩
  have hc0_C : c0 ∈ C := Finset.mem_image.mpr ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩
  have hc1_C : c1 ∈ C := Finset.mem_image.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, rfl⟩
  have hc2_C : c2 ∈ C := Finset.mem_image.mpr ⟨⟨2, by decide⟩, Finset.mem_univ _, rfl⟩
  have hc3_C : c3 ∈ C := Finset.mem_image.mpr ⟨⟨3, by decide⟩, Finset.mem_univ _, rfl⟩
  have h13_ne : c1 ≠ c3 := fun h => absurd (hc_inj h) (by decide)
  have h20_ne : c2 ≠ c0 := fun h => absurd (hc_inj h) (by decide)
  have h02_ne : c0 ≠ c2 := h20_ne.symm
  have h01_ne : c0 ≠ c1 := H.ne_of_adj hs01
  have h12_ne : c1 ≠ c2 := H.ne_of_adj hs12
  have h23_ne : c2 ≠ c3 := H.ne_of_adj hs23
  have h30_ne : c3 ≠ c0 := H.ne_of_adj hs30
  have hrot4 : ∀ i : Fin 4,
      (c i = c0 ∧ c ⟨(i.1 + 1) % 4, by omega⟩ = c1 ∧ c ⟨(i.1 + 2) % 4, by omega⟩ = c2) ∨
      (c i = c1 ∧ c ⟨(i.1 + 1) % 4, by omega⟩ = c2 ∧ c ⟨(i.1 + 2) % 4, by omega⟩ = c3) ∨
      (c i = c2 ∧ c ⟨(i.1 + 1) % 4, by omega⟩ = c3 ∧ c ⟨(i.1 + 2) % 4, by omega⟩ = c0) ∨
      (c i = c3 ∧ c ⟨(i.1 + 1) % 4, by omega⟩ = c0 ∧ c ⟨(i.1 + 2) % 4, by omega⟩ = c1) := by
    intro i; fin_cases i
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
  by_cases h02 : H.Adj c0 c2 <;> by_cases h13 : H.Adj c1 c3
  · -- `gadgetK4 c0 c2 c1 c3`
    refine ⟨[gadgetK4 c0 c2 c1 c3], ?_, ?_, List.pairwise_singleton _ _, ?_⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg
      exact valid_gadgetK4 h13 h02 hs01 hs12 hs30.symm hs23.symm
    · intro g hg e he a ha
      rw [List.mem_singleton] at hg; subst hg
      simp only [gadgetK4, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption
    · intro O _ hO_asym hO_gad
      obtain ⟨bg, hbg⟩ := hO_gad (gadgetK4 c0 c2 c1 c3) (List.mem_singleton_self _)
      intro u v w huC hvC hwC huv hvw huvO hvwO huwO
      have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
      obtain ⟨_, i, hv_eq, huw_c, _, _, _⟩ :=
        orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      have huvw_4 : Swap4 c1 c3 c0 c2 u v w := by
        rcases hrot4 i with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
        rcases huw_c with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · exact Or.inl ⟨hu.trans e0, hw.trans e2, Or.inl (hv_eq.trans e1)⟩
        · exact Or.inr (Or.inl ⟨hu.trans e2, hw.trans e0, Or.inl (hv_eq.trans e1)⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hu.trans e0, hw.trans e2, Or.inr (hv_eq.trans e1)⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨hu.trans e2, hw.trans e0, Or.inr (hv_eq.trans e1)⟩))
        · exact Or.inr (Or.inl ⟨hu.trans e0, hw.trans e2, Or.inr (hv_eq.trans e1)⟩)
        · exact Or.inl ⟨hu.trans e2, hw.trans e0, Or.inr (hv_eq.trans e1)⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hu.trans e0, hw.trans e2, Or.inl (hv_eq.trans e1)⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨hu.trans e2, hw.trans e0, Or.inl (hv_eq.trans e1)⟩))
      obtain ⟨he_uv, he_vw, he_uw⟩ := swap4_edges_mem_K4 huvw_4
      have g1 := (hbg u v he_uv).mp huvO
      have g2 := (hbg v w he_vw).mp hvwO
      have g3 := (hbg u w he_uw).mp huwO
      dsimp only [gadgetK4] at bg g1 g2 g3
      by_cases hb0 : bg ⟨0, Nat.zero_lt_succ 1⟩ = true <;>
      by_cases hb1 : bg ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 0)⟩ = true
      · rw [if_pos hb0, if_pos hb0, if_pos hb1, if_pos hb1] at g1 g2 g3
        exact no_trans_six_orient c1 c3 c0 c2 u v w h13_ne h02_ne h01_ne h12_ne.symm h30_ne.symm h23_ne
          huvw_4 g1 g2 g3
      · rw [if_pos hb0, if_pos hb0, if_neg hb1, if_neg hb1] at g1 g2 g3
        exact no_trans_six_orient c1 c3 c2 c0 u v w h13_ne h20_ne h12_ne.symm h01_ne h23_ne h30_ne.symm
          (swap4_swap_d huvw_4) g1 g2 g3
      · rw [if_neg hb0, if_neg hb0, if_pos hb1, if_pos hb1] at g1 g2 g3
        exact no_trans_six_orient c3 c1 c0 c2 u v w h13_ne.symm h02_ne h30_ne.symm h23_ne h01_ne h12_ne.symm
          (swap4_swap_a huvw_4) g1 g2 g3
      · rw [if_neg hb0, if_neg hb0, if_neg hb1, if_neg hb1] at g1 g2 g3
        exact no_trans_six_orient c3 c1 c2 c0 u v w h13_ne.symm h20_ne h23_ne h30_ne.symm h12_ne.symm h01_ne
          (swap4_swap_a (swap4_swap_d huvw_4)) g1 g2 g3
  · -- `h02 ∧ ¬ h13`: `gadgetCycle4_1 c0 c2 c1 c3`
    refine ⟨[gadgetCycle4_1 c0 c2 c1 c3], ?_, ?_, List.pairwise_singleton _ _, ?_⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg
      exact valid_gadgetCycle4_1 h13_ne h02 hs01 hs12 hs30.symm hs23.symm
    · intro g hg e he a ha
      rw [List.mem_singleton] at hg; subst hg
      simp only [gadgetCycle4_1, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption
    · intro O hO_adj hO_asym hO_gad
      obtain ⟨bg, hbg⟩ := hO_gad (gadgetCycle4_1 c0 c2 c1 c3) (List.mem_singleton_self _)
      intro u v w huC hvC hwC huv hvw huvO hvwO huwO
      have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
      have huw_H : H.Adj u w := (hO_adj u w).mpr (Or.inl huwO)
      obtain ⟨_, i, hv_eq, huw_c, _, _, _⟩ :=
        orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      have huvw_02 :
          (u = c0 ∧ w = c2 ∧ (v = c1 ∨ v = c3)) ∨
          (u = c2 ∧ w = c0 ∧ (v = c1 ∨ v = c3)) := by
        rcases hrot4 i with ⟨e0, e1, e2⟩ | ⟨e0, _, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, _, e2⟩ <;>
        rcases huw_c with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · exact Or.inl ⟨hu.trans e0, hw.trans e2, Or.inl (hv_eq.trans e1)⟩
        · exact Or.inr ⟨hu.trans e2, hw.trans e0, Or.inl (hv_eq.trans e1)⟩
        · rw [hu, hw, e0, e2] at huw_H; exact (h13 huw_H).elim
        · rw [hu, hw, e0, e2] at huw_H; exact (h13 huw_H.symm).elim
        · exact Or.inr ⟨hu.trans e0, hw.trans e2, Or.inr (hv_eq.trans e1)⟩
        · exact Or.inl ⟨hu.trans e2, hw.trans e0, Or.inr (hv_eq.trans e1)⟩
        · rw [hu, hw, e0, e2] at huw_H; exact (h13 huw_H.symm).elim
        · rw [hu, hw, e0, e2] at huw_H; exact (h13 huw_H).elim
      have hswap_02 : Swap4 c1 c3 c0 c2 u v w :=
        huvw_02.elim Or.inl (fun h => Or.inr (Or.inl h))
      obtain ⟨he_uv, he_vw, he_uw⟩ := swap2_edges_mem_C4_1 huvw_02
      have g1' := (hbg u v he_uv).mp huvO
      have g2' := (hbg v w he_vw).mp hvwO
      have g3' := (hbg u w he_uw).mp huwO
      dsimp only [gadgetCycle4_1] at bg g1' g2' g3'
      by_cases hb : bg ⟨0, Nat.zero_lt_succ 0⟩ = true
      · rw [if_pos hb, if_pos hb] at g1' g2' g3'
        exact no_trans_six_orient c1 c3 c0 c2 u v w h13_ne h02_ne h01_ne h12_ne.symm h30_ne.symm h23_ne
          hswap_02 (Finset.mem_insert_of_mem g1') (Finset.mem_insert_of_mem g2') (Finset.mem_insert_of_mem g3')
      · rw [if_neg hb, if_neg hb] at g1' g2' g3'
        exact no_trans_six_orient c1 c3 c2 c0 u v w h13_ne h20_ne h12_ne.symm h01_ne h23_ne h30_ne.symm
          (swap4_swap_d hswap_02) (Finset.mem_insert_of_mem g1') (Finset.mem_insert_of_mem g2') (Finset.mem_insert_of_mem g3')
  · -- `¬ h02 ∧ h13`: `gadgetCycle4_1 c1 c3 c2 c0`
    refine ⟨[gadgetCycle4_1 c1 c3 c2 c0], ?_, ?_, List.pairwise_singleton _ _, ?_⟩
    · intro g hg; rw [List.mem_singleton] at hg; subst hg
      exact valid_gadgetCycle4_1 h20_ne h13 hs12 hs23 hs01.symm hs30.symm
    · intro g hg e he a ha
      rw [List.mem_singleton] at hg; subst hg
      simp only [gadgetCycle4_1, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
      rcases Sym2.mem_iff.mp ha with rfl | rfl <;> assumption
    · intro O hO_adj hO_asym hO_gad
      obtain ⟨bg, hbg⟩ := hO_gad (gadgetCycle4_1 c1 c3 c2 c0) (List.mem_singleton_self _)
      intro u v w huC hvC hwC huv hvw huvO hvwO huwO
      have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
      have huw_H : H.Adj u w := (hO_adj u w).mpr (Or.inl huwO)
      obtain ⟨_, i, hv_eq, huw_c, _, _, _⟩ :=
        orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
      have huvw_13 :
          (u = c1 ∧ w = c3 ∧ (v = c2 ∨ v = c0)) ∨
          (u = c3 ∧ w = c1 ∧ (v = c2 ∨ v = c0)) := by
        rcases hrot4 i with ⟨e0, _, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, _, e2⟩ | ⟨e0, e1, e2⟩ <;>
        rcases huw_c with ⟨hu, hw⟩ | ⟨hu, hw⟩
        · rw [hu, hw, e0, e2] at huw_H; exact (h02 huw_H).elim
        · rw [hu, hw, e0, e2] at huw_H; exact (h02 huw_H.symm).elim
        · exact Or.inl ⟨hu.trans e0, hw.trans e2, Or.inl (hv_eq.trans e1)⟩
        · exact Or.inr ⟨hu.trans e2, hw.trans e0, Or.inl (hv_eq.trans e1)⟩
        · rw [hu, hw, e0, e2] at huw_H; exact (h02 huw_H.symm).elim
        · rw [hu, hw, e0, e2] at huw_H; exact (h02 huw_H).elim
        · exact Or.inr ⟨hu.trans e0, hw.trans e2, Or.inr (hv_eq.trans e1)⟩
        · exact Or.inl ⟨hu.trans e2, hw.trans e0, Or.inr (hv_eq.trans e1)⟩
      have hswap_13 : Swap4 c2 c0 c1 c3 u v w :=
        huvw_13.elim Or.inl (fun h => Or.inr (Or.inl h))
      obtain ⟨he_uv, he_vw, he_uw⟩ := swap2_edges_mem_C4_1 huvw_13
      have g1' := (hbg u v he_uv).mp huvO
      have g2' := (hbg v w he_vw).mp hvwO
      have g3' := (hbg u w he_uw).mp huwO
      dsimp only [gadgetCycle4_1] at bg g1' g2' g3'
      by_cases hb : bg ⟨0, Nat.zero_lt_succ 0⟩ = true
      · rw [if_pos hb, if_pos hb] at g1' g2' g3'
        exact no_trans_six_orient c2 c0 c1 c3 u v w h20_ne h13_ne h12_ne h23_ne.symm h01_ne.symm h30_ne
          hswap_13 (Finset.mem_insert_of_mem g1') (Finset.mem_insert_of_mem g2') (Finset.mem_insert_of_mem g3')
      · rw [if_neg hb, if_neg hb] at g1' g2' g3'
        exact no_trans_six_orient c2 c0 c3 c1 u v w h20_ne h13_ne.symm h23_ne.symm h12_ne h30_ne h01_ne.symm
          (swap4_swap_d hswap_13) (Finset.mem_insert_of_mem g1') (Finset.mem_insert_of_mem g2') (Finset.mem_insert_of_mem g3')
  · -- `¬ h02 ∧ ¬ h13`: no diagonal chords -> `[]`!
    refine ⟨[], by simp, by simp, List.Pairwise.nil, fun O hO_adj hO_asym _ => ?_⟩
    intro u v w huC hvC hwC huv hvw huvO hvwO huwO
    have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
    have huw_H : H.Adj u w := (hO_adj u w).mpr (Or.inl huwO)
    obtain ⟨_, i, _, huw_c, _, _, _⟩ :=
      orbit_trapped_2path (by decide) hc_inj hc_step huC hvC hwC huw_ne huv hvw
    rcases hrot4 i with ⟨e0, _, e2⟩ | ⟨e0, _, e2⟩ | ⟨e0, _, e2⟩ | ⟨e0, _, e2⟩ <;>
    rcases huw_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [e0, e2] at huw_H
    · exact h02 huw_H
    · exact h02 huw_H.symm
    · exact h13 huw_H
    · exact h13 huw_H.symm
    · exact h02 huw_H.symm
    · exact h02 huw_H
    · exact h13 huw_H.symm
    · exact h13 huw_H

/-- Complete gadget extraction for a single `τ`-orbit `c : Fin k → V` (`2 ≤ k`). -/
lemma single_orbit_gadgets_spec {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {τ : V ≃ V}
    (k : ℕ) (hk2 : 2 ≤ k) (c : Fin k → V)
    (hc_inj : Function.Injective c)
    (hc_step : ∀ i : Fin k, τ (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩) :
    let C := Finset.univ.image c
    ∃ gs : List (Gadget V),
      (∀ g ∈ gs, ValidGadget H g) ∧
      (∀ g ∈ gs, ∀ e ∈ g.edges, ∀ x ∈ e, x ∈ C) ∧
      gs.Pairwise (fun g₁ g₂ => Disjoint g₁.edges g₂.edges) ∧
      (∀ (O : Finset (V × V)),
        (∀ u w, H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)) →
        (∀ u w, ¬ ((u, w) ∈ O ∧ (w, u) ∈ O)) →
        (∀ g ∈ gs, ∃ bg : Fin g.ports.length → Bool,
          ∀ u w, s(u, w) ∈ g.edges → ((u, w) ∈ O ↔ (u, w) ∈ g.orient bg)) →
        (∀ u v w, u ∈ C → v ∈ C → w ∈ C →
          (Ht H τ).Adj u v → (Ht H τ).Adj v w → (u, v) ∈ O → (v, w) ∈ O → (u, w) ∉ O) ∧
        (∀ u v w, u ∈ C → v ∈ C → w ∈ C →
          u ≠ w → (Ht H τ).Adj u v → (Ht H τ).Adj v w → ¬ H.Adj u w → (τ u = w ∨ τ w = u) →
          ((u, v) ∈ O ↔ (v, w) ∈ O))) := by
  intro C
  have hk_pos : 0 < k := by omega
  by_cases hk_eq2 : k = 2
  · refine ⟨[], by simp, by simp, List.Pairwise.nil, fun O _ hO_asym _ => ⟨?_, ?_⟩⟩
    · intro u v w huC hvC hwC huv hvw huvO hvwO huwO
      have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
      obtain ⟨hk3, _⟩ := orbit_trapped_2path hk2 hc_inj hc_step huC hvC hwC huw_ne huv hvw
      omega
    · intro u v w huC hvC hwC huw_ne huv hvw _ _
      obtain ⟨hk3, _⟩ := orbit_trapped_2path hk2 hc_inj hc_step huC hvC hwC huw_ne huv hvw
      omega
  · by_cases hk_eq3 : k = 3
    · subst hk_eq3
      exact single_orbit_k3_spec c hc_inj hc_step
    · have hk4 : 4 ≤ k := by omega
      have hcons_vac : ∀ (O : Finset (V × V)) u v w,
          u ∈ C → v ∈ C → w ∈ C →
          u ≠ w → (Ht H τ).Adj u v → (Ht H τ).Adj v w → ¬ H.Adj u w → (τ u = w ∨ τ w = u) →
          ((u, v) ∈ O ↔ (v, w) ∈ O) := by
        intro O u v w huC hvC hwC huw_ne huv hvw _ htau_uw
        obtain ⟨_, _, _, _, _, _, hk_eq3'⟩ :=
          orbit_trapped_2path hk2 hc_inj hc_step huC hvC hwC huw_ne huv hvw
        exact absurd (hk_eq3' htau_uw) hk_eq3
      have hrot_orbit : ∀ shift : ℕ,
          let c' : Fin k → V := fun t => c ⟨(shift + t.1) % k, Nat.mod_lt _ hk_pos⟩
          Function.Injective c' ∧
          (∀ t : Fin k, τ (c' t) = c' ⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) ∧
          Finset.univ.image c' = C := by
        intro shift
        let e_s := cycEquiv k hk_pos (shift % k) (Nat.le_of_lt (Nat.mod_lt shift hk_pos))
        have hc'_eq : (fun t : Fin k => c ⟨(shift + t.1) % k, Nat.mod_lt _ hk_pos⟩) = fun t => c (e_s t) := by
          funext t; congr 1; apply Fin.ext; dsimp [e_s, cycEquiv]
          rw [Nat.add_comm t.1, Nat.mod_add_mod]
        refine ⟨?_, ?_, ?_⟩
        · rw [hc'_eq]; exact hc_inj.comp e_s.injective
        · intro t; dsimp only; rw [hc_step]; congr 1; apply Fin.ext; dsimp only
          rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
        · rw [hc'_eq]; ext x; simp only [C, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨t, ht⟩ => ⟨e_s t, ht⟩, fun ⟨i, hi⟩ => ⟨e_s.symm i, by simpa using hi⟩⟩
      by_cases hk_eq4 : k = 4
      · subst hk_eq4
        by_cases hall_sides : ∀ i : Fin 4, H.Adj (c i) (c ⟨(i.1 + 1) % 4, by omega⟩)
        · obtain ⟨gs, hval, hsub, hdisj, hnt⟩ := single_orbit_k4_sides_spec c hc_inj hc_step hall_sides
          exact ⟨gs, hval, hsub, hdisj, fun O h1 h2 h3 => ⟨hnt O h1 h2 h3, hcons_vac O⟩⟩
        · -- `k = 4`, some side `s` is NOT in `H`: rotate so side `3` is NOT in `H` (`m = 2`)
          obtain ⟨s, hs_not⟩ := not_forall.mp hall_sides
          let shift := s.1 + 1
          let c' : Fin 4 → V := fun t => c ⟨(shift + t.1) % 4, by omega⟩
          obtain ⟨hc'_inj, hc'_step, hc'_C⟩ := hrot_orbit shift
          have hs3_not : ¬ H.Adj (c' ⟨3, by decide⟩) (c' ⟨0, by decide⟩) := by
            dsimp only [c', shift]
            have hf3 : (⟨(s.1 + 1 + 3) % 4, by omega⟩ : Fin 4) = s := Fin.ext (by
              dsimp; rw [show s.1 + 1 + 3 = s.1 + 4 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt s.2])
            have hf0 : (⟨(s.1 + 1 + 0) % 4, by omega⟩ : Fin 4) = ⟨(s.1 + 1) % 4, by omega⟩ :=
              Fin.ext (by dsimp)
            rwa [hf3, hf0]
          have htail2 : ∀ i : Fin 4, 2 ≤ i.1 →
              ¬ (H.Adj (c' i) (c' ⟨(i.1 + 1) % 4, by omega⟩) ∧
                 H.Adj (c' ⟨(i.1 + 1) % 4, by omega⟩) (c' ⟨(i.1 + 2) % 4, by omega⟩) ∧
                 H.Adj (c' i) (c' ⟨(i.1 + 2) % 4, by omega⟩)) := by
            intro i hi ⟨h1, h2, _⟩
            fin_cases i
            · simp at hi
            · simp at hi
            · exact hs3_not h2
            · exact hs3_not h1
          obtain ⟨gs, hval, gsub, hdisj, hnt⟩ :=
            openRuns_gadgets_spec 4 (by decide) c' hc'_inj hc'_step 2 (by decide) (Or.inr le_rfl) htail2
          rw [hc'_C] at gsub hnt
          exact ⟨gs, hval, gsub, hdisj, fun O h1 h2 h3 => ⟨hnt O h1 h2 h3, hcons_vac O⟩⟩
      · -- `5 ≤ k`!
        have hk5 : 5 ≤ k := by omega
        by_cases hall_qt : ∀ i : Fin k,
            H.Adj (c i) (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) ∧
            H.Adj (c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) (c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩) ∧
            H.Adj (c i) (c ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩)
        · -- Closed chain of `k ≥ 5` quasi-trapped triangles
          refine ⟨[gadgetClosedChain k hk5 c], ?_, ?_, List.pairwise_singleton _ _, ?_⟩
          · intro g hg; rw [List.mem_singleton] at hg; subst hg
            exact valid_gadgetClosedChain k hk5 c hc_inj (fun i => (hall_qt i).1) (fun i => (hall_qt i).2.2)
          · intro g hg e he a ha
            rw [List.mem_singleton] at hg; subst hg
            simp only [gadgetClosedChain, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
            rcases he with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
            (rcases Sym2.mem_iff.mp ha with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · intro O _ hO_asym hO_gad
            refine ⟨?_, hcons_vac O⟩
            obtain ⟨bg, hbg⟩ := hO_gad (gadgetClosedChain k hk5 c) (List.mem_singleton_self _)
            intro u v w huC hvC hwC huv hvw huvO hvwO huwO
            have huw_ne : u ≠ w := fun h => by subst h; exact hO_asym u v ⟨huvO, hvwO⟩
            obtain ⟨_, i, rfl, huw_c, _, _, _⟩ :=
              orbit_trapped_2path hk2 hc_inj hc_step huC hvC hwC huw_ne huv hvw
            let i1 : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩
            let i2 : Fin k := ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩
            have hi1_next : (⟨(i1.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i2 :=
              Fin.ext (by dsimp [i1, i2]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
            have c1 : (c i, c i1) ∈ O :=
              (hbg _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))).mpr
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
            have c2 : (c i1, c i2) ∈ O :=
              (hbg _ _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i1, Finset.mem_univ _, by rw [hi1_next]⟩))).mpr
                (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i1, Finset.mem_univ _, by rw [hi1_next]⟩))
            have c3 : (c i2, c i) ∈ O :=
              (hbg _ _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Sym2.eq_swap⟩))).mpr
                (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
            exact no_trans_of_directed_3cycle hO_asym (Or.inl ⟨c1, c2, c3⟩) huw_c huvO hvwO huwO
        · -- `5 ≤ k`, some `s : Fin k` fails `qtTri`: rotate so `k - 1` fails `qtTri` (`m = k - 1`)
          obtain ⟨s, hs_not⟩ := not_forall.mp hall_qt
          let shift := s.1 + 1
          let c' : Fin k → V := fun t => c ⟨(shift + t.1) % k, Nat.mod_lt _ hk_pos⟩
          obtain ⟨hc'_inj, hc'_step, hc'_C⟩ := hrot_orbit shift
          have htail : ∀ i : Fin k, k - 1 ≤ i.1 →
              ¬ (H.Adj (c' i) (c' ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) ∧
                 H.Adj (c' ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩) (c' ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩) ∧
                 H.Adj (c' i) (c' ⟨(i.1 + 2) % k, Nat.mod_lt _ hk_pos⟩)) := by
            intro i hi
            have hi_eq : i.1 = k - 1 := by omega
            have hf0 : (⟨(shift + i.1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = s := Fin.ext (by
              dsimp [shift]; rw [hi_eq, show s.1 + 1 + (k - 1) = s.1 + k by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt s.2])
            have hf1 : (⟨(shift + ((i.1 + 1) % k)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                ⟨(s.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by
              dsimp [shift]; rw [hi_eq, show k - 1 + 1 = k by omega, Nat.mod_self, Nat.add_zero])
            have hf2 : (⟨(shift + ((i.1 + 2) % k)) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                ⟨(s.1 + 2) % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by
              dsimp [shift]; rw [hi_eq, show k - 1 + 2 = 1 + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : 1 < k), show s.1 + 1 + 1 = s.1 + 2 by omega])
            dsimp only [c']
            rwa [hf0, hf1, hf2]
          obtain ⟨gs, hval, gsub, hdisj, hnt⟩ :=
            openRuns_gadgets_spec k hk4 c' hc'_inj hc'_step (k - 1) (by omega) (Or.inl hk5) htail
          rw [hc'_C] at gsub hnt
          exact ⟨gs, hval, gsub, hdisj, fun O h1 h2 h3 => ⟨hnt O h1 h2 h3, hcons_vac O⟩⟩

/- ### Section 2D: Global `τ`-Orbit Assembly (Lemma 2.7) and 8-Regular `(D, H)` Split -/

theorem exists_good_eulerian_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj]
    (hH_reg : ∀ v : V, H.degree v = 4)
    (τ : V ≃ V) (hτ_nofix : ∀ u : V, τ u ≠ u) :
    ∃ O : Finset (V × V), GoodEulerianOrientation H τ O := by
  -- Collect disjoint `τ`-orbit gadgets across a `τ`-invariant subset `U ⊆ V` by induction on `U.card`
  have horbits : ∀ (n : ℕ) (U : Finset V), U.card ≤ n → (∀ v, v ∈ U ↔ τ v ∈ U) →
      ∃ gs : List (Gadget V),
        (∀ g ∈ gs, ValidGadget H g) ∧
        (∀ g ∈ gs, ∀ e ∈ g.edges, ∀ x ∈ e, x ∈ U) ∧
        gs.Pairwise (fun g₁ g₂ => Disjoint g₁.edges g₂.edges) ∧
        (∀ (O : Finset (V × V)),
          (∀ u w, H.Adj u w ↔ ((u, w) ∈ O ∨ (w, u) ∈ O)) →
          (∀ u w, ¬ ((u, w) ∈ O ∧ (w, u) ∈ O)) →
          (∀ g ∈ gs, ∃ bg : Fin g.ports.length → Bool,
            ∀ u w, s(u, w) ∈ g.edges → ((u, w) ∈ O ↔ (u, w) ∈ g.orient bg)) →
          (∀ u v w, u ∈ U → v ∈ U → w ∈ U →
            (Ht H τ).Adj u v → (Ht H τ).Adj v w → (u, v) ∈ O → (v, w) ∈ O → (u, w) ∉ O) ∧
          (∀ u v w, u ∈ U → v ∈ U → w ∈ U →
            u ≠ w → (Ht H τ).Adj u v → (Ht H τ).Adj v w → ¬ H.Adj u w → (τ u = w ∨ τ w = u) →
            ((u, v) ∈ O ↔ (v, w) ∈ O))) := by
    intro n
    induction n with
    | zero =>
      intro U hcard _
      have hU : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hU
      exact ⟨[], by simp, by simp, List.Pairwise.nil,
             fun _ _ _ _ => ⟨fun _ _ _ hu => by simp at hu, fun _ _ _ hu => by simp at hu⟩⟩
    | succ n ih =>
      intro U hcard hinv
      rcases U.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
      · exact ⟨[], by simp, by simp, List.Pairwise.nil,
               fun _ _ _ _ => ⟨fun _ _ _ hu => by simp at hu, fun _ _ _ hu => by simp at hu⟩⟩
      · have hex_per : ∃ m : ℕ, 0 < m ∧ (τ^[m]) u₀ = u₀ := by
          obtain ⟨i, _, j, _, hij, heq⟩ :=
            Finset.exists_ne_map_eq_of_card_lt_of_maps_to
              (s := Finset.range (Fintype.card V + 1)) (t := Finset.univ)
              (f := fun m => (τ^[m]) u₀) (by simp) (fun _ _ => Finset.mem_univ _)
          rcases lt_or_gt_of_ne hij with hlt_ij | hlt_ji
          · refine ⟨j - i, by omega, (τ.injective.iterate i) ?_⟩
            rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
          · refine ⟨i - j, by omega, (τ.injective.iterate j) ?_⟩
            rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq
        classical
        let k := Nat.find hex_per
        have hk_spec := Nat.find_spec hex_per
        have hk_pos : 0 < k := hk_spec.1
        have hk_eq : (τ^[k]) u₀ = u₀ := hk_spec.2
        have hk2 : 2 ≤ k := by
          by_contra hlt2
          have hk1 : k = 1 := by omega
          rw [hk1, Function.iterate_one] at hk_eq
          exact hτ_nofix u₀ hk_eq
        let c : Fin k → V := fun i => (τ^[i.1]) u₀
        have hc_inj : Function.Injective c := by
          intro i j hij
          by_contra hne
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt_ij | hlt_ji
          · have h1 : (τ^[i.1]) ((τ^[j.1 - i.1]) u₀) = (τ^[i.1]) u₀ := by
              rw [← Function.iterate_add_apply, show i.1 + (j.1 - i.1) = j.1 by omega]; exact hij.symm
            exact Nat.find_min hex_per (by omega : j.1 - i.1 < k) ⟨by omega, (τ.injective.iterate i.1) h1⟩
          · have h1 : (τ^[j.1]) ((τ^[i.1 - j.1]) u₀) = (τ^[j.1]) u₀ := by
              rw [← Function.iterate_add_apply, show j.1 + (i.1 - j.1) = i.1 by omega]; exact hij
            exact Nat.find_min hex_per (by omega : i.1 - j.1 < k) ⟨by omega, (τ.injective.iterate j.1) h1⟩
        have hc_step : ∀ i : Fin k, τ (c i) = c ⟨(i.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ := by
          intro i; dsimp only [c]; rw [← Function.iterate_succ_apply' τ i.1 u₀]
          change (τ^[i.1 + 1]) u₀ = (τ^[(i.1 + 1) % k]) u₀
          by_cases hlast : i.1 + 1 = k
          · rw [hlast, Nat.mod_self]; simpa using hk_eq
          · rw [Nat.mod_eq_of_lt (by omega)]
        let C : Finset V := Finset.univ.image c
        have hC_sub : C ⊆ U := by
          intro v hv
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          dsimp only [c]
          induction i.1 with
          | zero => exact hu₀
          | succ m ihm => rw [Function.iterate_succ_apply']; exact (hinv _).mp ihm
        have hu₀_C : u₀ ∈ C := Finset.mem_image.mpr ⟨⟨0, hk_pos⟩, Finset.mem_univ _, rfl⟩
        have hC_inv : ∀ v, v ∈ C ↔ τ v ∈ C := by
          intro v
          constructor
          · intro hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
            rw [hc_step i]; exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
          · intro hv; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
            let j : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk_pos⟩
            have hj : τ (c j) = c i := by
              rw [hc_step j]; congr 1; apply Fin.ext; dsimp only [j]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.1 + k - 1 + 1 = i.1 + k by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
            have hvc : v = c j := τ.injective (hi.symm.trans hj.symm)
            rw [hvc]; exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
        have hHt_C : ∀ x y, (Ht H τ).Adj x y → (x ∈ C ↔ y ∈ C) := by
          intro x y hxy
          rcases hxy.2 with rfl | rfl
          · exact hC_inv x
          · exact (hC_inv y).symm
        let U' := U \ C
        have hU'_inv : ∀ v, v ∈ U' ↔ τ v ∈ U' := fun v => by
          simp only [U', Finset.mem_sdiff, hinv v, hC_inv v]
        have hU'_card : U'.card ≤ n := by
          have hC_pos : 0 < C.card := Finset.card_pos.mpr ⟨u₀, hu₀_C⟩
          have hsd : U'.card = U.card - C.card := by
            dsimp only [U']; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub]
          omega
        obtain ⟨gs_C, hval_C, hsub_C, hdisj_C, hgood_C⟩ :=
          single_orbit_gadgets_spec (H := H) (τ := τ) k hk2 c hc_inj hc_step
        obtain ⟨gs_rest, hval_r, hsub_r, hdisj_r, hgood_r⟩ := ih U' hU'_card hU'_inv
        refine ⟨gs_C ++ gs_rest, ?_, ?_, ?_, ?_⟩
        · intro g hg
          rcases List.mem_append.mp hg with h1 | h2
          · exact hval_C g h1
          · exact hval_r g h2
        · intro g hg e he x hx
          rcases List.mem_append.mp hg with h1 | h2
          · exact hC_sub (hsub_C g h1 e he x hx)
          · exact (Finset.mem_sdiff.mp (hsub_r g h2 e he x hx)).1
        · rw [List.pairwise_append]
          refine ⟨hdisj_C, hdisj_r, fun g₁ hg₁ g₂ hg₂ => ?_⟩
          rw [Finset.disjoint_left]
          intro e he1 he2
          induction e using Sym2.ind with
          | _ x y =>
            have hx : x ∈ s(x, y) := Sym2.mem_mk_left x y
            have hxC : x ∈ C := hsub_C g₁ hg₁ s(x, y) he1 x hx
            have hxU' : x ∈ U' := hsub_r g₂ hg₂ s(x, y) he2 x hx
            exact (Finset.mem_sdiff.mp hxU').2 hxC
        · intro O hO_adj hO_asym hO_gad
          have hgC := hgood_C O hO_adj hO_asym (fun g hg => hO_gad g (List.mem_append_left _ hg))
          have hgr := hgood_r O hO_adj hO_asym (fun g hg => hO_gad g (List.mem_append_right _ hg))
          refine ⟨?_, ?_⟩
          · intro u v w huU hvU hwU huv hvw
            by_cases hvC : v ∈ C
            · have huC : u ∈ C := (hHt_C u v huv).mpr hvC
              have hwC : w ∈ C := (hHt_C v w hvw).mp hvC
              exact hgC.1 u v w huC hvC hwC huv hvw
            · have huC : u ∉ C := fun h => hvC ((hHt_C u v huv).mp h)
              have hwC : w ∉ C := fun h => hvC ((hHt_C v w hvw).mpr h)
              exact hgr.1 u v w (Finset.mem_sdiff.mpr ⟨huU, huC⟩) (Finset.mem_sdiff.mpr ⟨hvU, hvC⟩)
                (Finset.mem_sdiff.mpr ⟨hwU, hwC⟩) huv hvw
          · intro u v w huU hvU hwU huw_ne huv hvw
            by_cases hvC : v ∈ C
            · have huC : u ∈ C := (hHt_C u v huv).mpr hvC
              have hwC : w ∈ C := (hHt_C v w hvw).mp hvC
              exact hgC.2 u v w huC hvC hwC huw_ne huv hvw
            · have huC : u ∉ C := fun h => hvC ((hHt_C u v huv).mp h)
              have hwC : w ∉ C := fun h => hvC ((hHt_C v w hvw).mpr h)
              exact hgr.2 u v w (Finset.mem_sdiff.mpr ⟨huU, huC⟩) (Finset.mem_sdiff.mpr ⟨hvU, hvC⟩)
                (Finset.mem_sdiff.mpr ⟨hwU, hwC⟩) huw_ne huv hvw
  obtain ⟨gs, hval, _, hdisj, hgood⟩ :=
    horbits (Fintype.card V) Finset.univ (by simp) (fun _ => by simp)
  have heven_H : ∀ v : V, Even (H.degree v) := fun v => ⟨2, by rw [hH_reg v]⟩
  obtain ⟨b, O, hO_adj, hO_asym, hO_bal, hO_loc⟩ :=
    orient_from_disjoint_gadgets H heven_H gs hval hdisj
  have hO_gad : ∀ g ∈ gs, ∃ bg : Fin g.ports.length → Bool,
      ∀ u w, s(u, w) ∈ g.edges → ((u, w) ∈ O ↔ (u, w) ∈ g.orient bg) := by
    intro g hg
    obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hg
    exact ⟨b idx, hO_loc idx⟩
  obtain ⟨hno_trans, hcons_p2⟩ := hgood O hO_adj hO_asym hO_gad
  have hdeg_split : ∀ v : V,
      H.degree v =
        (Finset.univ.filter (fun w => (v, w) ∈ O)).card +
        (Finset.univ.filter (fun w => (w, v) ∈ O)).card := by
    intro v
    have hpart : H.neighborFinset v =
        Finset.univ.filter (fun w => (v, w) ∈ O) ∪ Finset.univ.filter (fun w => (w, v) ∈ O) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact hO_adj v w
    have hdo : Disjoint (Finset.univ.filter (fun w => (v, w) ∈ O))
        (Finset.univ.filter (fun w => (w, v) ∈ O)) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      exact hO_asym v w ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hpart, Finset.card_union_of_disjoint hdo]
  refine ⟨O, hO_adj, hO_asym, ?_, ?_, ?_, ?_⟩
  · intro v; have h1 := hdeg_split v; have h2 := hO_bal v; rw [hH_reg v] at h1; omega
  · intro v; have h1 := hdeg_split v; have h2 := hO_bal v; rw [hH_reg v] at h1; omega
  · intro u v w; exact hno_trans u v w (Finset.mem_univ u) (Finset.mem_univ v) (Finset.mem_univ w)
  · intro u v w; exact hcons_p2 u v w (Finset.mem_univ u) (Finset.mem_univ v) (Finset.mem_univ w)

def twoPermGraph {V : Type*} (σ₂ σ₃ : V ≃ V)
    (h2 : ∀ u, σ₂ u ≠ u) (h3 : ∀ u, σ₃ u ≠ u) : SimpleGraph V where
  Adj u w := σ₂ u = w ∨ σ₃ u = w ∨ σ₂ w = u ∨ σ₃ w = u
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by rcases h with h | h | h | h <;> [exact h2 u h; exact h3 u h; exact h2 u h; exact h3 u h]⟩

instance instDecidableRelTwoPermGraph {V : Type*} [DecidableEq V] (σ₂ σ₃ : V ≃ V)
    (h2 : ∀ u, σ₂ u ≠ u) (h3 : ∀ u, σ₃ u ≠ u) :
    DecidableRel (twoPermGraph σ₂ σ₃ h2 h3).Adj := fun u w =>
  show Decidable (σ₂ u = w ∨ σ₃ u = w ∨ σ₂ w = u ∨ σ₃ w = u) from inferInstance

/-- Split any finite 8-regular simple graph `G` into two 1-factor bijections `σ₀, σ₁ : V ≃ V`
(defining the balanced `P₂`-decomposition `{(σ₀ v, v, σ₁ v)}`) and a complementary 4-regular
simple graph `H` equipped with a `GoodEulerianOrientation H (σ₀.symm.trans σ₁) O`. -/
lemma split_eight_regular_good_orientation {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_reg : ∀ v : V, G.degree v = 8) :
    ∃ (σ₀ σ₁ : V ≃ V) (H : SimpleGraph V) (_ : DecidableRel H.Adj) (O : Finset (V × V)),
      (∀ v, σ₀ v ≠ v) ∧ (∀ v, σ₁ v ≠ v) ∧ (∀ v, σ₀ v ≠ σ₁ v) ∧
      (∀ u w, ¬ ((σ₀ u = w ∨ σ₁ u = w) ∧ (σ₀ w = u ∨ σ₁ w = u))) ∧
      (∀ u w, G.Adj u w ↔ ((σ₀ u = w ∨ σ₁ u = w ∨ σ₀ w = u ∨ σ₁ w = u) ∨ H.Adj u w)) ∧
      (∀ u w, ¬ ((σ₀ u = w ∨ σ₁ u = w ∨ σ₀ w = u ∨ σ₁ w = u) ∧ H.Adj u w)) ∧
      GoodEulerianOrientation H (σ₀.symm.trans σ₁) O := by
  obtain ⟨D, hD_adj, hD_asym, hD_out, hD_in⟩ :=
    eulerian_regular_orientation G 4 (fun v => by rw [hG_reg v])
  obtain ⟨σ, hσ_mem, hσ_inj, hσ_cov⟩ := one_factorization 4 D hD_out hD_in
  let σ₀ := σ 0
  let σ₁ := σ 1
  let σ₂ := σ 2
  let σ₃ := σ 3
  have hmem01 : ∀ u w, (σ₀ u = w ∨ σ₁ u = w) → (u, w) ∈ D := by
    rintro u w (rfl | rfl)
    · exact hσ_mem 0 u
    · exact hσ_mem 1 u
  have hmem23 : ∀ u w, (σ₂ u = w ∨ σ₃ u = w) → (u, w) ∈ D := by
    rintro u w (rfl | rfl)
    · exact hσ_mem 2 u
    · exact hσ_mem 3 u
  have h2_irrefl : ∀ u, σ₂ u ≠ u := fun u h => by
    have hm : (u, σ₂ u) ∈ D := hσ_mem 2 u; rw [h] at hm
    exact G.loopless.irrefl u ((hD_adj u u).mpr (Or.inl hm))
  have h3_irrefl : ∀ u, σ₃ u ≠ u := fun u h => by
    have hm : (u, σ₃ u) ∈ D := hσ_mem 3 u; rw [h] at hm
    exact G.loopless.irrefl u ((hD_adj u u).mpr (Or.inl hm))
  let H : SimpleGraph V := twoPermGraph σ₂ σ₃ h2_irrefl h3_irrefl
  have hH_reg : ∀ v : V, H.degree v = 4 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb_eq : H.neighborFinset v =
        {σ₂ v, σ₃ v, σ₂.symm v, σ₃.symm v} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset]
      simp only [H, twoPermGraph, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (by simp)))
        · exact Or.inr (Or.inr (Or.inr (by simp))),
        fun h => by
        rcases h with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl (Equiv.apply_symm_apply _ _)))
        · exact Or.inr (Or.inr (Or.inr (Equiv.apply_symm_apply _ _)))⟩
    have h23 : σ₂ v ≠ σ₃ v := fun h => absurd (hσ_inj 2 3 v h) (by decide)
    have h2_2s : σ₂ v ≠ σ₂.symm v := fun h => by
      have hm : (σ₂.symm v, σ₂ (σ₂.symm v)) ∈ D := hσ_mem 2 (σ₂.symm v)
      rw [σ₂.apply_symm_apply, ← h] at hm
      exact hD_asym v (σ₂ v) ⟨hσ_mem 2 v, hm⟩
    have h2_3s : σ₂ v ≠ σ₃.symm v := fun h => by
      have hm : (σ₃.symm v, σ₃ (σ₃.symm v)) ∈ D := hσ_mem 3 (σ₃.symm v)
      rw [σ₃.apply_symm_apply, ← h] at hm
      exact hD_asym v (σ₂ v) ⟨hσ_mem 2 v, hm⟩
    have h3_2s : σ₃ v ≠ σ₂.symm v := fun h => by
      have hm : (σ₂.symm v, σ₂ (σ₂.symm v)) ∈ D := hσ_mem 2 (σ₂.symm v)
      rw [σ₂.apply_symm_apply, ← h] at hm
      exact hD_asym v (σ₃ v) ⟨hσ_mem 3 v, hm⟩
    have h3_3s : σ₃ v ≠ σ₃.symm v := fun h => by
      have hm : (σ₃.symm v, σ₃ (σ₃.symm v)) ∈ D := hσ_mem 3 (σ₃.symm v)
      rw [σ₃.apply_symm_apply, ← h] at hm
      exact hD_asym v (σ₃ v) ⟨hσ_mem 3 v, hm⟩
    have h2s_3s : σ₂.symm v ≠ σ₃.symm v := fun h => by
      have : σ₂ (σ₂.symm v) = σ₃ (σ₂.symm v) := by
        rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]
      exact absurd (hσ_inj 2 3 _ this) (by decide)
    rw [hnb_eq,
        Finset.card_insert_of_notMem (by simp [h23, h2_2s, h2_3s]),
        Finset.card_insert_of_notMem (by simp [h3_2s, h3_3s]),
        Finset.card_insert_of_notMem (by simp [h2s_3s]),
        Finset.card_singleton]
  let τ : V ≃ V := σ₀.symm.trans σ₁
  have hτ_nofix : ∀ u : V, τ u ≠ u := by
    intro u h
    have : σ₁ (σ₀.symm u) = σ₀ (σ₀.symm u) := by simpa [τ] using h
    exact absurd (hσ_inj 1 0 (σ₀.symm u) this) (by decide)
  obtain ⟨O, hgood⟩ := exists_good_eulerian_orientation H hH_reg τ hτ_nofix
  refine ⟨σ₀, σ₁, H, inferInstance, O, ?_, ?_, ?_, ?_, ?_, ?_, hgood⟩
  · intro v h; have hm : (v, σ₀ v) ∈ D := hσ_mem 0 v; rw [h] at hm
    exact G.loopless.irrefl v ((hD_adj v v).mpr (Or.inl hm))
  · intro v h; have hm : (v, σ₁ v) ∈ D := hσ_mem 1 v; rw [h] at hm
    exact G.loopless.irrefl v ((hD_adj v v).mpr (Or.inl hm))
  · intro v h; exact absurd (hσ_inj 0 1 v h) (by decide)
  · rintro u w ⟨h1, h2⟩
    exact hD_asym u w ⟨hmem01 u w h1, hmem01 w u h2⟩
  · intro u w
    rw [hD_adj u w]
    constructor
    · rintro (hD | hD)
      · obtain ⟨i, hi⟩ := hσ_cov u w hD
        fin_cases i
        · exact Or.inl (Or.inl hi)
        · exact Or.inl (Or.inr (Or.inl hi))
        · exact Or.inr (Or.inl hi)
        · exact Or.inr (Or.inr (Or.inl hi))
      · obtain ⟨i, hi⟩ := hσ_cov w u hD
        fin_cases i
        · exact Or.inl (Or.inr (Or.inr (Or.inl hi)))
        · exact Or.inl (Or.inr (Or.inr (Or.inr hi)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hi)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr hi)))
    · rintro ((h | h | h | h) | (h | h | h | h))
      · exact Or.inl (by rw [← h]; exact hσ_mem 0 u)
      · exact Or.inl (by rw [← h]; exact hσ_mem 1 u)
      · exact Or.inr (by rw [← h]; exact hσ_mem 0 w)
      · exact Or.inr (by rw [← h]; exact hσ_mem 1 w)
      · exact Or.inl (by rw [← h]; exact hσ_mem 2 u)
      · exact Or.inl (by rw [← h]; exact hσ_mem 3 u)
      · exact Or.inr (by rw [← h]; exact hσ_mem 2 w)
      · exact Or.inr (by rw [← h]; exact hσ_mem 3 w)
  · rintro u w ⟨hF, hH⟩
    have h01_ne_23 : ∀ x y : V, ¬ ((σ₀ x = y ∨ σ₁ x = y) ∧ (σ₂ x = y ∨ σ₃ x = y)) := by
      rintro x y ⟨h0 | h1, h2 | h3⟩
      · exact absurd (hσ_inj 0 2 x (h0.trans h2.symm)) (by decide)
      · exact absurd (hσ_inj 0 3 x (h0.trans h3.symm)) (by decide)
      · exact absurd (hσ_inj 1 2 x (h1.trans h2.symm)) (by decide)
      · exact absurd (hσ_inj 1 3 x (h1.trans h3.symm)) (by decide)
    have hF' : (σ₀ u = w ∨ σ₁ u = w) ∨ (σ₀ w = u ∨ σ₁ w = u) := by tauto
    have hH' : (σ₂ u = w ∨ σ₃ u = w) ∨ (σ₂ w = u ∨ σ₃ w = u) := by dsimp [H, twoPermGraph] at hH; tauto
    rcases hF' with hFu | hFw <;> rcases hH' with hHu | hHw
    · exact h01_ne_23 u w ⟨hFu, hHu⟩
    · exact hD_asym u w ⟨hmem01 u w hFu, hmem23 w u hHw⟩
    · exact hD_asym w u ⟨hmem01 w u hFw, hmem23 u w hHu⟩
    · exact h01_ne_23 w u ⟨hFw, hHw⟩

/- ## Module 3: Part3_ExceptionalDecomp.lean -/

/- ### Section 3A: 5-Vertex Walk Primitives (`mkWalk5`, `revWalk`) -/

def mkWalk5 {V : Type*} (x₀ x₁ x₂ x₃ x₄ : V) : Fin 5 → V
  | ⟨0, _⟩ => x₀
  | ⟨1, _⟩ => x₁
  | ⟨2, _⟩ => x₂
  | ⟨3, _⟩ => x₃
  | ⟨4, _⟩ => x₄

@[simp] lemma mkWalk5_0 {V : Type*} (x₀ x₁ x₂ x₃ x₄ : V) : mkWalk5 x₀ x₁ x₂ x₃ x₄ 0 = x₀ := rfl
@[simp] lemma mkWalk5_1 {V : Type*} (x₀ x₁ x₂ x₃ x₄ : V) : mkWalk5 x₀ x₁ x₂ x₃ x₄ 1 = x₁ := rfl
@[simp] lemma mkWalk5_2 {V : Type*} (x₀ x₁ x₂ x₃ x₄ : V) : mkWalk5 x₀ x₁ x₂ x₃ x₄ 2 = x₂ := rfl
@[simp] lemma mkWalk5_3 {V : Type*} (x₀ x₁ x₂ x₃ x₄ : V) : mkWalk5 x₀ x₁ x₂ x₃ x₄ 3 = x₃ := rfl
@[simp] lemma mkWalk5_4 {V : Type*} (x₀ x₁ x₂ x₃ x₄ : V) : mkWalk5 x₀ x₁ x₂ x₃ x₄ 4 = x₄ := rfl

def revWalk {V : Type*} (w : Fin 5 → V) : Fin 5 → V :=
  fun s => w (Fin.rev s)

@[simp] lemma revWalk_0 {V : Type*} (w : Fin 5 → V) : revWalk w 0 = w 4 := rfl
@[simp] lemma revWalk_1 {V : Type*} (w : Fin 5 → V) : revWalk w 1 = w 3 := rfl
@[simp] lemma revWalk_2 {V : Type*} (w : Fin 5 → V) : revWalk w 2 = w 2 := rfl
@[simp] lemma revWalk_3 {V : Type*} (w : Fin 5 → V) : revWalk w 3 = w 1 := rfl
@[simp] lemma revWalk_4 {V : Type*} (w : Fin 5 → V) : revWalk w 4 = w 0 := rfl

@[simp] lemma revWalk_revWalk {V : Type*} (w : Fin 5 → V) : revWalk (revWalk w) = w := by
  funext s; dsimp [revWalk]; rw [Fin.rev_rev]

lemma revWalk_mkWalk5 {V : Type*} (x₀ x₁ x₂ x₃ x₄ : V) :
    revWalk (mkWalk5 x₀ x₁ x₂ x₃ x₄) = mkWalk5 x₄ x₃ x₂ x₁ x₀ := by
  funext s; fin_cases s <;> rfl

lemma revWalk_injective_iff {V : Type*} {w : Fin 5 → V} :
    Function.Injective (revWalk w) ↔ Function.Injective w :=
  ⟨fun h i j hij => Fin.rev_injective (h (by simpa [revWalk] using hij)),
   fun h i j hij => Fin.rev_injective (h hij)⟩

lemma mkWalk5_injective_iff {V : Type*} {x₀ x₁ x₂ x₃ x₄ : V} :
    Function.Injective (mkWalk5 x₀ x₁ x₂ x₃ x₄) ↔
      (x₀ ≠ x₁ ∧ x₀ ≠ x₂ ∧ x₀ ≠ x₃ ∧ x₀ ≠ x₄ ∧
       x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₁ ≠ x₄ ∧
       x₂ ≠ x₃ ∧ x₂ ≠ x₄ ∧ x₃ ≠ x₄) := by
  constructor
  · intro hinj
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact absurd (@hinj 0 1 h) (by decide)
    · intro h; exact absurd (@hinj 0 2 h) (by decide)
    · intro h; exact absurd (@hinj 0 3 h) (by decide)
    · intro h; exact absurd (@hinj 0 4 h) (by decide)
    · intro h; exact absurd (@hinj 1 2 h) (by decide)
    · intro h; exact absurd (@hinj 1 3 h) (by decide)
    · intro h; exact absurd (@hinj 1 4 h) (by decide)
    · intro h; exact absurd (@hinj 2 3 h) (by decide)
    · intro h; exact absurd (@hinj 2 4 h) (by decide)
    · intro h; exact absurd (@hinj 3 4 h) (by decide)
  · rintro ⟨h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩ i j
    fin_cases i <;> fin_cases j <;> intro hij <;> dsimp [mkWalk5] at hij
    · rfl
    · exact (h01 hij).elim
    · exact (h02 hij).elim
    · exact (h03 hij).elim
    · exact (h04 hij).elim
    · exact (h01 hij.symm).elim
    · rfl
    · exact (h12 hij).elim
    · exact (h13 hij).elim
    · exact (h14 hij).elim
    · exact (h02 hij.symm).elim
    · exact (h12 hij.symm).elim
    · rfl
    · exact (h23 hij).elim
    · exact (h24 hij).elim
    · exact (h03 hij.symm).elim
    · exact (h13 hij.symm).elim
    · exact (h23 hij.symm).elim
    · rfl
    · exact (h34 hij).elim
    · exact (h04 hij.symm).elim
    · exact (h14 hij.symm).elim
    · exact (h24 hij.symm).elim
    · exact (h34 hij.symm).elim
    · rfl

lemma mem_range_mkWalk5 {V : Type*} {x₀ x₁ x₂ x₃ x₄ z : V} :
    (∃ s : Fin 5, mkWalk5 x₀ x₁ x₂ x₃ x₄ s = z) ↔
      (z = x₀ ∨ z = x₁ ∨ z = x₂ ∨ z = x₃ ∨ z = x₄) := by
  constructor
  · rintro ⟨s, rfl⟩
    fin_cases s <;> simp
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩

/- ### Section 3B: `(D, O)`-Extension Context and `σ₀ ↔ σ₁` Duality -/

structure ExtCtx (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph V
  σ₀ : V ≃ V
  σ₁ : V ≃ V
  H : SimpleGraph V
  O : Finset (V × V)
  out₀ : V → V
  out₁ : V → V
  h0_irrefl : ∀ v, σ₀ v ≠ v
  h1_irrefl : ∀ v, σ₁ v ≠ v
  h01_ne : ∀ v, σ₀ v ≠ σ₁ v
  hF_asym : ∀ u w, ¬ ((σ₀ u = w ∨ σ₁ u = w) ∧ (σ₀ w = u ∨ σ₁ w = u))
  hG_split : ∀ u w, G.Adj u w ↔ ((σ₀ u = w ∨ σ₁ u = w ∨ σ₀ w = u ∨ σ₁ w = u) ∨ H.Adj u w)
  hFH_disj : ∀ u w, ¬ ((σ₀ u = w ∨ σ₁ u = w ∨ σ₀ w = u ∨ σ₁ w = u) ∧ H.Adj u w)
  hGood : GoodEulerianOrientation H (σ₀.symm.trans σ₁) O
  hout_ne : ∀ u, out₀ u ≠ out₁ u
  hout_iff : ∀ u w, (u, w) ∈ O ↔ (w = out₀ u ∨ w = out₁ u)

lemma nonempty_extCtx_of_eight_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_reg : ∀ v : V, G.degree v = 8) :
    ∃ ctx : ExtCtx V, ctx.G = G := by
  obtain ⟨σ₀, σ₁, H, _, O, h0, h1, h01, hFas, hGs, hFH, hGood⟩ :=
    split_eight_regular_good_orientation G hG_reg
  have htwo : ∀ u : V, ∃ a b : V, a ≠ b ∧
      Finset.univ.filter (fun w => (u, w) ∈ O) = {a, b} :=
    fun u => Finset.card_eq_two.mp (hGood.orient_out u)
  let out₀ : V → V := fun u => Classical.choose (htwo u)
  let out₁ : V → V := fun u => Classical.choose (Classical.choose_spec (htwo u))
  have hout_spec : ∀ u : V, out₀ u ≠ out₁ u ∧
      Finset.univ.filter (fun w => (u, w) ∈ O) = {out₀ u, out₁ u} :=
    fun u => Classical.choose_spec (Classical.choose_spec (htwo u))
  refine ⟨{
    G := G, σ₀ := σ₀, σ₁ := σ₁, H := H, O := O, out₀ := out₀, out₁ := out₁,
    h0_irrefl := h0, h1_irrefl := h1, h01_ne := h01,
    hF_asym := hFas, hG_split := hGs, hFH_disj := hFH, hGood := hGood,
    hout_ne := fun u => (hout_spec u).1,
    hout_iff := fun u w => by
      have hmem : w ∈ Finset.univ.filter (fun z => (u, z) ∈ O) ↔ w ∈ ({out₀ u, out₁ u} : Finset V) := by
        rw [(hout_spec u).2]
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_insert, Finset.mem_singleton] using hmem }, rfl⟩

namespace ExtCtx

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma Ht_dual_adj (ctx : ExtCtx V) (u w : V) :
    (Ht ctx.H (ctx.σ₁.symm.trans ctx.σ₀)).Adj u w ↔
      (Ht ctx.H (ctx.σ₀.symm.trans ctx.σ₁)).Adj u w := by
  dsimp [Ht]
  constructor
  · rintro ⟨hadj, h1 | h2⟩
    · refine ⟨hadj, Or.inr ?_⟩
      change ctx.σ₁ (ctx.σ₀.symm w) = u
      rw [← h1]; simp
    · refine ⟨hadj, Or.inl ?_⟩
      change ctx.σ₁ (ctx.σ₀.symm u) = w
      rw [← h2]; simp
  · rintro ⟨hadj, h1 | h2⟩
    · refine ⟨hadj, Or.inr ?_⟩
      change ctx.σ₀ (ctx.σ₁.symm w) = u
      rw [← h1]; simp
    · refine ⟨hadj, Or.inl ?_⟩
      change ctx.σ₀ (ctx.σ₁.symm u) = w
      rw [← h2]; simp

def dual (ctx : ExtCtx V) : ExtCtx V where
  G := ctx.G
  σ₀ := ctx.σ₁
  σ₁ := ctx.σ₀
  H := ctx.H
  O := ctx.O
  out₀ := ctx.out₀
  out₁ := ctx.out₁
  h0_irrefl := ctx.h1_irrefl
  h1_irrefl := ctx.h0_irrefl
  h01_ne := fun v => (ctx.h01_ne v).symm
  hF_asym := fun u w ⟨h1, h2⟩ => ctx.hF_asym u w ⟨h1.symm, h2.symm⟩
  hG_split := fun u w => by
    rw [ctx.hG_split u w]; tauto
  hFH_disj := fun u w ⟨hF, hH⟩ => ctx.hFH_disj u w ⟨by tauto, hH⟩
  hGood := {
    orient_adj := ctx.hGood.orient_adj
    orient_asym := ctx.hGood.orient_asym
    orient_out := ctx.hGood.orient_out
    orient_in := ctx.hGood.orient_in
    no_trans_trapped := fun u v w huv hvw =>
      ctx.hGood.no_trans_trapped u v w ((ctx.Ht_dual_adj u v).mp huv) ((ctx.Ht_dual_adj v w).mp hvw)
    consistent_p2 := fun u v w hne huv hvw hnot htau => by
      have htau' : (ctx.σ₀.symm.trans ctx.σ₁) u = w ∨ (ctx.σ₀.symm.trans ctx.σ₁) w = u := by
        rcases htau with h1 | h2
        · right; change ctx.σ₁ (ctx.σ₀.symm w) = u; rw [← h1]; simp
        · left; change ctx.σ₁ (ctx.σ₀.symm u) = w; rw [← h2]; simp
      exact ctx.hGood.consistent_p2 u v w hne ((ctx.Ht_dual_adj u v).mp huv)
        ((ctx.Ht_dual_adj v w).mp hvw) hnot htau' }
  hout_ne := ctx.hout_ne
  hout_iff := ctx.hout_iff

def extL (ctx : ExtCtx V) (ch : V → Bool) (v : V) : V :=
  if ch (ctx.σ₀ v) then ctx.out₁ (ctx.σ₀ v) else ctx.out₀ (ctx.σ₀ v)

def extR (ctx : ExtCtx V) (ch : V → Bool) (v : V) : V :=
  if ch (ctx.σ₁ v) then ctx.out₀ (ctx.σ₁ v) else ctx.out₁ (ctx.σ₁ v)

def extWalk (ctx : ExtCtx V) (ch : V → Bool) (v : V) : Fin 5 → V :=
  mkWalk5 (ctx.extL ch v) (ctx.σ₀ v) v (ctx.σ₁ v) (ctx.extR ch v)

def dualCh (ch : V → Bool) : V → Bool := fun u => !ch u

lemma dual_extL (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    ctx.dual.extL (dualCh ch) v = ctx.extR ch v := by
  dsimp [dual, extL, extR, dualCh]
  by_cases h : ch (ctx.σ₁ v) = true <;> simp [h]

lemma dual_extR (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    ctx.dual.extR (dualCh ch) v = ctx.extL ch v := by
  dsimp [dual, extL, extR, dualCh]
  by_cases h : ch (ctx.σ₀ v) = true <;> simp [h]

lemma dual_extWalk (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    ctx.dual.extWalk (dualCh ch) v = revWalk (ctx.extWalk ch v) := by
  dsimp [extWalk]
  rw [ctx.dual_extL, ctx.dual_extR, revWalk_mkWalk5]
  rfl

lemma symm0_ne_symm1 (ctx : ExtCtx V) (u : V) : ctx.σ₀.symm u ≠ ctx.σ₁.symm u := by
  intro h
  have : ctx.σ₀ (ctx.σ₀.symm u) = ctx.σ₁ (ctx.σ₀.symm u) := by
    rw [ctx.σ₀.apply_symm_apply, h, ctx.σ₁.apply_symm_apply]
  exact ctx.h01_ne _ this

lemma extL_mem_O (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    (ctx.σ₀ v, ctx.extL ch v) ∈ ctx.O := by
  rw [ctx.hout_iff]; dsimp [extL]
  cases ch (ctx.σ₀ v) <;> simp

lemma extR_mem_O (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    (ctx.σ₁ v, ctx.extR ch v) ∈ ctx.O := by
  rw [ctx.hout_iff]; dsimp [extR]
  cases ch (ctx.σ₁ v) <;> simp

lemma extL_ne_extR_at (ctx : ExtCtx V) (ch : V → Bool) (u : V) :
    ctx.extL ch (ctx.σ₀.symm u) ≠ ctx.extR ch (ctx.σ₁.symm u) := by
  dsimp [extL, extR]
  rw [ctx.σ₀.apply_symm_apply, ctx.σ₁.apply_symm_apply]
  cases ch u
  · exact ctx.hout_ne u
  · exact (ctx.hout_ne u).symm

lemma mem_O_iff_ext (ctx : ExtCtx V) (ch : V → Bool) (u w : V) :
    (u, w) ∈ ctx.O ↔
      (w = ctx.extL ch (ctx.σ₀.symm u) ∨ w = ctx.extR ch (ctx.σ₁.symm u)) := by
  rw [ctx.hout_iff]
  dsimp [extL, extR]
  rw [ctx.σ₀.apply_symm_apply, ctx.σ₁.apply_symm_apply]
  cases ch u <;> simp [or_comm]

lemma three_in_O_false (ctx : ExtCtx V) {y u₁ u₂ u₃ : V}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (m1 : (u₁, y) ∈ ctx.O) (m2 : (u₂, y) ∈ ctx.O) (m3 : (u₃, y) ∈ ctx.O) : False := by
  have hsub : ({u₁, u₂, u₃} : Finset V) ⊆ Finset.univ.filter (fun w => (w, y) ∈ ctx.O) := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_filter]
    rcases hw with rfl | rfl | rfl
    · exact ⟨Finset.mem_univ _, m1⟩
    · exact ⟨Finset.mem_univ _, m2⟩
    · exact ⟨Finset.mem_univ _, m3⟩
  have hle := Finset.card_le_card hsub
  rw [ctx.hGood.orient_in y,
      Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]),
      Finset.card_singleton] at hle
  omega

lemma extL_ne_sigma0 (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    ctx.extL ch v ≠ ctx.σ₀ v := by
  intro h
  have hadj : ctx.H.Adj (ctx.σ₀ v) (ctx.extL ch v) :=
    (ctx.hGood.orient_adj _ _).mpr (Or.inl (ctx.extL_mem_O ch v))
  rw [h] at hadj
  exact ctx.H.loopless.irrefl _ hadj

lemma extR_ne_sigma1 (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    ctx.extR ch v ≠ ctx.σ₁ v := by
  intro h
  have hadj : ctx.H.Adj (ctx.σ₁ v) (ctx.extR ch v) :=
    (ctx.hGood.orient_adj _ _).mpr (Or.inl (ctx.extR_mem_O ch v))
  rw [h] at hadj
  exact ctx.H.loopless.irrefl _ hadj

lemma extL_ne_center (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    ctx.extL ch v ≠ v := by
  intro h
  have hm := ctx.extL_mem_O ch v
  rw [h] at hm
  have hadj : ctx.H.Adj (ctx.σ₀ v) v := (ctx.hGood.orient_adj _ _).mpr (Or.inl hm)
  exact ctx.hFH_disj v (ctx.σ₀ v) ⟨Or.inl rfl, hadj.symm⟩

lemma extR_ne_center (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    ctx.extR ch v ≠ v := by
  intro h
  have hm := ctx.extR_mem_O ch v
  rw [h] at hm
  have hadj : ctx.H.Adj (ctx.σ₁ v) v := (ctx.hGood.orient_adj _ _).mpr (Or.inl hm)
  exact ctx.hFH_disj v (ctx.σ₁ v) ⟨Or.inr (Or.inl rfl), hadj.symm⟩

lemma not_both_tri (ctx : ExtCtx V) (ch : V → Bool) (v : V)
    (hL : ctx.extL ch v = ctx.σ₁ v) (hR : ctx.extR ch v = ctx.σ₀ v) : False := by
  have mL := ctx.extL_mem_O ch v
  have mR := ctx.extR_mem_O ch v
  rw [hL] at mL; rw [hR] at mR
  exact ctx.hGood.orient_asym (ctx.σ₀ v) (ctx.σ₁ v) ⟨mL, mR⟩

lemma extWalk_injective_iff (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    Function.Injective (ctx.extWalk ch v) ↔
      (ctx.extL ch v ≠ ctx.extR ch v ∧
       ctx.extL ch v ≠ ctx.σ₁ v ∧
       ctx.extR ch v ≠ ctx.σ₀ v) := by
  dsimp [extWalk]
  rw [mkWalk5_injective_iff]
  refine ⟨fun ⟨_, _, h03, h04, _, _, h14, _, _, _⟩ => ⟨h04, h03, Ne.symm h14⟩, ?_⟩
  rintro ⟨h04, h03, h41⟩
  exact ⟨ctx.extL_ne_sigma0 ch v, ctx.extL_ne_center ch v, h03, h04,
         ctx.h0_irrefl v, ctx.h01_ne v, Ne.symm h41,
         Ne.symm (ctx.h1_irrefl v), Ne.symm (ctx.extR_ne_center ch v), Ne.symm (ctx.extR_ne_sigma1 ch v)⟩

def flipAt (ch : V → Bool) (u : V) : V → Bool :=
  Function.update ch u (!ch u)

lemma extL_flipAt_eq (ctx : ExtCtx V) (ch : V → Bool) (u : V) :
    ctx.extL (flipAt ch u) (ctx.σ₀.symm u) = ctx.extR ch (ctx.σ₁.symm u) := by
  dsimp [extL, extR, flipAt]
  rw [ctx.σ₀.apply_symm_apply, ctx.σ₁.apply_symm_apply, Function.update_self]
  cases ch u <;> rfl

lemma extL_flipAt_ne (ctx : ExtCtx V) (ch : V → Bool) (u v : V) (h : ctx.σ₀ v ≠ u) :
    ctx.extL (flipAt ch u) v = ctx.extL ch v := by
  dsimp [extL, flipAt]
  rw [Function.update_of_ne h]

lemma extR_flipAt_eq (ctx : ExtCtx V) (ch : V → Bool) (u : V) :
    ctx.extR (flipAt ch u) (ctx.σ₁.symm u) = ctx.extL ch (ctx.σ₀.symm u) := by
  dsimp [extL, extR, flipAt]
  rw [ctx.σ₁.apply_symm_apply, ctx.σ₀.apply_symm_apply, Function.update_self]
  cases ch u <;> rfl

lemma extR_flipAt_ne (ctx : ExtCtx V) (ch : V → Bool) (u v : V) (h : ctx.σ₁ v ≠ u) :
    ctx.extR (flipAt ch u) v = ctx.extR ch v := by
  dsimp [extR, flipAt]
  rw [Function.update_of_ne h]

/- ### Section 3C: Lemma 2.3 — Eliminating All 4-Cycles (`exists_cycleFree_choice`) -/

def cycSet (ctx : ExtCtx V) (ch : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => ctx.extL ch v = ctx.extR ch v)

lemma improve_cycle4_step (ctx : ExtCtx V) (ch : V → Bool) {v : V}
    (hv : ctx.extL ch v = ctx.extR ch v) :
    ∃ ch' : V → Bool, (ctx.cycSet ch').card < (ctx.cycSet ch).card := by
  let u := ctx.σ₀ v
  let q := ctx.σ₁.symm u
  let ch' := flipAt ch u
  have hv_sym : ctx.σ₀.symm u = v := ctx.σ₀.symm_apply_apply v
  have hqv_ne : q ≠ v := by
    rw [← hv_sym]; exact (ctx.symm0_ne_symm1 u).symm
  have hv_in : v ∈ ctx.cycSet ch := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
  have hv_not_in' : v ∉ ctx.cycSet ch' := by
    rw [cycSet, Finset.mem_filter]
    rintro ⟨_, heq⟩
    have hL : ctx.extL ch' v = ctx.extR ch q := by
      rw [← hv_sym]; exact ctx.extL_flipAt_eq ch u
    have hR : ctx.extR ch' v = ctx.extR ch v :=
      ctx.extR_flipAt_ne ch u v (ctx.h01_ne v).symm
    rw [hL, hR, ← hv] at heq
    have hne := ctx.extL_ne_extR_at ch u
    rw [hv_sym] at hne
    exact hne heq.symm
  have hq_not_in' : q ∉ ctx.cycSet ch' := by
    rw [cycSet, Finset.mem_filter]
    rintro ⟨_, heq⟩
    have hL : ctx.extL ch' q = ctx.extL ch q :=
      ctx.extL_flipAt_ne ch u q (fun h => hqv_ne (ctx.σ₀.injective h))
    have hR : ctx.extR ch' q = ctx.extL ch v := by
      have := ctx.extR_flipAt_eq ch u
      rwa [hv_sym] at this
    rw [hL, hR] at heq
    -- Either `σ₀ q = σ₁ v` (contradicting `extL_ne_extR_at`) or 3 distinct vertices enter `extL ch v`!
    by_cases hsq : ctx.σ₀ q = ctx.σ₁ v
    · have hne := ctx.extL_ne_extR_at ch (ctx.σ₁ v)
      have hq_eq : ctx.σ₀.symm (ctx.σ₁ v) = q := by rw [← hsq, ctx.σ₀.symm_apply_apply]
      rw [hq_eq, ctx.σ₁.symm_apply_apply, ← hv] at hne
      exact hne heq
    · have m1 : (ctx.σ₀ v, ctx.extL ch v) ∈ ctx.O := ctx.extL_mem_O ch v
      have m2 : (ctx.σ₁ v, ctx.extL ch v) ∈ ctx.O := by rw [hv]; exact ctx.extR_mem_O ch v
      have m3 : (ctx.σ₀ q, ctx.extL ch v) ∈ ctx.O := by rw [← heq]; exact ctx.extL_mem_O ch q
      exact ctx.three_in_O_false (ctx.h01_ne v)
        (fun h => hqv_ne (ctx.σ₀.injective h.symm)) (Ne.symm hsq) m1 m2 m3
  refine ⟨ch', Finset.card_lt_card ⟨?_, fun hsub => hv_not_in' (hsub hv_in)⟩⟩
  intro w hw
  by_cases hwv : w = v
  · subst hwv; exact (hv_not_in' hw).elim
  · by_cases hwq : w = q
    · subst hwq; exact (hq_not_in' hw).elim
    · have h0 : ctx.σ₀ w ≠ u := fun h => hwv (ctx.σ₀.injective h)
      have h1 : ctx.σ₁ w ≠ u := fun h => hwq (by dsimp [q]; rw [← h, ctx.σ₁.symm_apply_apply])
      have hw_eq := (Finset.mem_filter.mp hw).2
      rw [ctx.extL_flipAt_ne ch u w h0, ctx.extR_flipAt_ne ch u w h1] at hw_eq
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq⟩

lemma exists_cycleFree_choice (ctx : ExtCtx V) :
    ∃ ch : V → Bool, ∀ v : V, ctx.extL ch v ≠ ctx.extR ch v := by
  have hrec : ∀ k : ℕ, ∀ ch : V → Bool, (ctx.cycSet ch).card ≤ k →
      ∃ ch' : V → Bool, ∀ v : V, ctx.extL ch' v ≠ ctx.extR ch' v := by
    intro k
    induction k with
    | zero =>
      intro ch hle
      refine ⟨ch, fun v hv => ?_⟩
      have hmem : v ∈ ctx.cycSet ch := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      have hpos : 0 < (ctx.cycSet ch).card := Finset.card_pos.mpr ⟨v, hmem⟩
      omega
    | succ k ih =>
      intro ch hle
      by_cases hemp : (ctx.cycSet ch).Nonempty
      · obtain ⟨v, hv⟩ := hemp
        obtain ⟨ch₁, hlt⟩ := ctx.improve_cycle4_step ch (Finset.mem_filter.mp hv).2
        exact ih ch₁ (by omega)
      · refine ⟨ch, fun v hv => hemp ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩⟩
  exact hrec (Fintype.card V) (fun _ => false) (Finset.card_le_univ _)

/- ### Section 3D: Lemma 2.8 — Eliminating Non-Double-Trapped Triangles (`exists_exceptional_choice`) -/

def pathSet (ctx : ExtCtx V) (ch : V → Bool) : Finset V :=
  Finset.univ.filter (fun v => Function.Injective (ctx.extWalk ch v))

lemma dual_pathSet (ctx : ExtCtx V) (ch : V → Bool) :
    ctx.dual.pathSet (dualCh ch) = ctx.pathSet ch := by
  ext v
  simp only [pathSet, Finset.mem_filter, Finset.mem_univ, true_and,
             ctx.dual_extWalk, revWalk_injective_iff]

lemma improve_rightTri_step (ctx : ExtCtx V) (ch : V → Bool)
    (hcf : ∀ w : V, ctx.extL ch w ≠ ctx.extR ch w)
    {v : V} (hR_v : ctx.extR ch v = ctx.σ₀ v)
    (hnot_dt : ctx.σ₁ (ctx.σ₀.symm (ctx.σ₁ v)) ≠ ctx.σ₀ v) :
    ∃ ch' : V → Bool,
      (∀ w : V, ctx.extL ch' w ≠ ctx.extR ch' w) ∧
      (ctx.pathSet ch).card < (ctx.pathSet ch').card := by
  let x₁ := ctx.σ₀ v
  let x₃ := ctx.σ₁ v
  let x₀ := ctx.extL ch v
  let q := ctx.σ₀.symm x₃
  let y₁ := ctx.σ₁ q
  let y₄ := ctx.extL ch q
  let y₀ := ctx.extR ch q
  have hx13_ne : x₁ ≠ x₃ := ctx.h01_ne v
  have hx01_ne : x₀ ≠ x₁ := ctx.extL_ne_sigma0 ch v
  have hx03_ne : x₀ ≠ x₃ := fun h => ctx.not_both_tri ch v h hR_v
  have hy1_ne_x1 : y₁ ≠ x₁ := hnot_dt
  have hsq0 : ctx.σ₀ q = x₃ := ctx.σ₀.apply_symm_apply x₃
  have hy1_ne_x3 : y₁ ≠ x₃ := by
    have h := (ctx.h01_ne q).symm; dsimp [y₁]; rwa [hsq0] at h
  have hqv_ne : q ≠ v := fun h => hx13_ne (by rw [← hsq0, h])
  have hy4_ne_x1 : y₄ ≠ x₁ := by
    have hne := ctx.extL_ne_extR_at ch x₃
    have hv1 : ctx.σ₁.symm x₃ = v := ctx.σ₁.symm_apply_apply v
    dsimp [y₄, q]; rw [hv1, hR_v] at hne; exact hne
  have hm_x1x0 : (x₁, x₀) ∈ ctx.O := ctx.extL_mem_O ch v
  have hm_x3x1 : (x₃, x₁) ∈ ctx.O := by
    have := ctx.extR_mem_O ch v; rwa [hR_v] at this
  have hm_x3y4 : (x₃, y₄) ∈ ctx.O := by
    have := ctx.extL_mem_O ch q; rwa [hsq0] at this
  have hm_y1y0 : (y₁, y₀) ∈ ctx.O := ctx.extR_mem_O ch q
  have hv_not_path : v ∉ ctx.pathSet ch := by
    rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff]
    rintro ⟨_, _, _, h3⟩
    exact h3 hR_v
  have hHt_x1x3 : (Ht ctx.H (ctx.σ₀.symm.trans ctx.σ₁)).Adj x₁ x₃ := by
    refine ⟨(ctx.hGood.orient_adj x₁ x₃).mpr (Or.inr hm_x3x1), Or.inl ?_⟩
    change ctx.σ₁ (ctx.σ₀.symm x₁) = x₃
    dsimp [x₁, x₃]; rw [ctx.σ₀.symm_apply_apply]
  have hHt_x3y1 : ctx.H.Adj x₃ y₁ → (Ht ctx.H (ctx.σ₀.symm.trans ctx.σ₁)).Adj x₃ y₁ := by
    intro hadj
    exact ⟨hadj, Or.inl rfl⟩
  -- Split into the 4 Botler–Talon cases on `x₀ = y₄` and `y₀ = x₁`
  by_cases hT_cyc : x₀ = y₄ <;> by_cases hQ_cyc : y₀ = x₁
  · -- Case 3: `x₀ = y₄` AND `y₀ = x₁` (flip at `x₃`, `x₁`, `y₁`)
    let r := ctx.σ₁.symm x₁
    let z₃ := ctx.σ₀ r
    let z₀ := ctx.extR ch r
    let z₄ := ctx.extL ch r
    let u_ctr := ctx.σ₀.symm y₁
    let w₃ := ctx.σ₁ u_ctr
    let w₀ := ctx.extL ch u_ctr
    let w₄ := ctx.extR ch u_ctr
    have hsr1 : ctx.σ₁ r = x₁ := ctx.σ₁.apply_symm_apply x₁
    have hrv_ne : r ≠ v := fun h => hx13_ne (by rw [← hsr1, h])
    have hrq_ne : r ≠ q := fun h => hy1_ne_x1 (by dsimp [y₁]; rw [← h, hsr1])
    have hz3_ne_x1 : z₃ ≠ x₁ := by have := ctx.h01_ne r; rwa [hsr1] at this
    have hz3_ne_x3 : z₃ ≠ x₃ := fun h => hrq_ne (ctx.σ₀.injective (h.trans hsq0.symm))
    have hz0_ne_x0 : z₀ ≠ x₀ := by
      have hne := (ctx.extL_ne_extR_at ch x₁).symm
      have hv0 : ctx.σ₀.symm x₁ = v := ctx.σ₀.symm_apply_apply v
      dsimp [z₀, r]; rwa [hv0] at hne
    have hz0_ne_x3 : z₀ ≠ x₃ := by
      intro h
      have hm : (x₁, x₃) ∈ ctx.O := by
        have h1 : (ctx.σ₁ r, z₀) ∈ ctx.O := ctx.extR_mem_O ch r
        rwa [hsr1, h] at h1
      exact ctx.hGood.orient_asym x₁ x₃ ⟨hm, hm_x3x1⟩
    have hz4_ne_x0 : z₄ ≠ x₀ := by
      intro h
      have hm_z3 : (z₃, x₀) ∈ ctx.O := by rw [← h]; exact ctx.extL_mem_O ch r
      have hm_x3x0 : (x₃, x₀) ∈ ctx.O := by rwa [← hT_cyc] at hm_x3y4
      exact ctx.three_in_O_false hx13_ne hz3_ne_x1.symm hz3_ne_x3.symm hm_x1x0 hm_x3x0 hm_z3
    have hx0_ne_z3 : x₀ ≠ z₃ := by
      intro h
      have hHt_x1x0 : (Ht ctx.H (ctx.σ₀.symm.trans ctx.σ₁)).Adj x₁ x₀ := by
        refine ⟨(ctx.hGood.orient_adj x₁ x₀).mpr (Or.inl hm_x1x0), Or.inr ?_⟩
        rw [h]; change ctx.σ₁ (ctx.σ₀.symm (ctx.σ₀ r)) = x₁
        rw [ctx.σ₀.symm_apply_apply, hsr1]
      have hm_x3x0 : (x₃, x₀) ∈ ctx.O := by rwa [← hT_cyc] at hm_x3y4
      exact ctx.hGood.no_trans_trapped x₃ x₁ x₀ hHt_x1x3.symm hHt_x1x0 hm_x3x1 hm_x1x0 hm_x3x0
    have hsu0 : ctx.σ₀ u_ctr = y₁ := ctx.σ₀.apply_symm_apply y₁
    have huv_ne : u_ctr ≠ v := fun h => hy1_ne_x1 (by rw [← hsu0, h])
    have huq_ne : u_ctr ≠ q := fun h => hy1_ne_x3 (by rw [← hsu0, h, hsq0])
    have hw3_ne_y1 : w₃ ≠ y₁ := by have := (ctx.h01_ne u_ctr).symm; rwa [hsu0] at this
    have hw3_ne_x3 : w₃ ≠ x₃ := fun h => huv_ne (ctx.σ₁.injective h)
    have hm_y1x1 : (y₁, x₁) ∈ ctx.O := by rwa [hQ_cyc] at hm_y1y0
    have hw3_ne_x1 : w₃ ≠ x₁ := by
      intro h
      have hHt_y1x1 : (Ht ctx.H (ctx.σ₀.symm.trans ctx.σ₁)).Adj y₁ x₁ := by
        refine ⟨(ctx.hGood.orient_adj y₁ x₁).mpr (Or.inl hm_y1x1), Or.inl ?_⟩
        change ctx.σ₁ (ctx.σ₀.symm y₁) = x₁
        exact h
      by_cases hadj_y1x3 : ctx.H.Adj y₁ x₃
      · rcases (ctx.hGood.orient_adj y₁ x₃).mp hadj_y1x3 with hm1 | hm2
        · exact ctx.hGood.no_trans_trapped y₁ x₃ x₁ (hHt_x3y1 hadj_y1x3.symm).symm
            hHt_x1x3.symm hm1 hm_x3x1 hm_y1x1
        · exact ctx.hGood.no_trans_trapped x₃ y₁ x₁ (hHt_x3y1 hadj_y1x3.symm)
            hHt_y1x1 hm2 hm_y1x1 hm_x3x1
      · have hiff := ctx.hGood.consistent_p2 y₁ x₁ x₃ hy1_ne_x3 hHt_y1x1 hHt_x1x3
          hadj_y1x3 (Or.inr rfl)
        exact ctx.hGood.orient_asym x₁ x₃ ⟨hiff.mp hm_y1x1, hm_x3x1⟩
    have hur_ne : u_ctr ≠ r := fun h => hw3_ne_x1 (by dsimp [w₃]; rw [h, hsr1])
    have hz3_ne_y1 : z₃ ≠ y₁ := fun h => hur_ne.symm (ctx.σ₀.injective (h.trans hsu0.symm))
    have hw0_ne_x1 : w₀ ≠ x₁ := by
      have hne := ctx.extL_ne_extR_at ch y₁
      have hq1 : ctx.σ₁.symm y₁ = q := ctx.σ₁.symm_apply_apply q
      dsimp [w₀, u_ctr]; rwa [hq1, show ctx.extR ch q = x₁ from hQ_cyc] at hne
    have hw0_ne_x3 : w₀ ≠ x₃ := by
      intro h
      have hm_y1x3 : (y₁, x₃) ∈ ctx.O := by
        have h1 : (ctx.σ₀ u_ctr, w₀) ∈ ctx.O := ctx.extL_mem_O ch u_ctr
        rwa [hsu0, h] at h1
      have hadj : ctx.H.Adj x₃ y₁ := (ctx.hGood.orient_adj x₃ y₁).mpr (Or.inr hm_y1x3)
      exact ctx.hGood.no_trans_trapped y₁ x₃ x₁ (hHt_x3y1 hadj).symm hHt_x1x3.symm
        hm_y1x3 hm_x3x1 hm_y1x1
    have hw4_ne_x1 : w₄ ≠ x₁ := by
      intro h
      have hm_w3x1 : (w₃, x₁) ∈ ctx.O := by rw [← h]; exact ctx.extR_mem_O ch u_ctr
      exact ctx.three_in_O_false hy1_ne_x3.symm hw3_ne_x3.symm hw3_ne_y1.symm hm_x3x1 hm_y1x1 hm_w3x1
    let ch₁ := flipAt ch x₃
    let ch₂ := flipAt ch₁ x₁
    let ch₃ := flipAt ch₂ y₁
    -- Compute `extL ch₃` and `extR ch₃` at `v`, `q`, `r`, `u_ctr`, and all other vertices
    have hvL : ctx.extL ch₃ v = z₀ := by
      rw [ctx.extL_flipAt_ne ch₂ y₁ v hy1_ne_x1.symm]
      have hv0 : v = ctx.σ₀.symm x₁ := (ctx.σ₀.symm_apply_apply v).symm
      rw [hv0, ctx.extL_flipAt_eq ch₁ x₁, ctx.extR_flipAt_ne ch x₃ r (by rw [hsr1]; exact hx13_ne)]
    have hvR : ctx.extR ch₃ v = x₀ := by
      rw [ctx.extR_flipAt_ne ch₂ y₁ v hy1_ne_x3.symm, ctx.extR_flipAt_ne ch₁ x₁ v hx13_ne.symm]
      have hv1 : v = ctx.σ₁.symm x₃ := (ctx.σ₁.symm_apply_apply v).symm
      rw [hv1, ctx.extR_flipAt_eq ch x₃]; exact hT_cyc.symm
    have hqL : ctx.extL ch₃ q = x₁ := by
      rw [ctx.extL_flipAt_ne ch₂ y₁ q (by rw [hsq0]; exact hy1_ne_x3.symm),
          ctx.extL_flipAt_ne ch₁ x₁ q (by rw [hsq0]; exact hx13_ne.symm),
          ctx.extL_flipAt_eq ch x₃]
      have hv1 : ctx.σ₁.symm x₃ = v := ctx.σ₁.symm_apply_apply v
      rw [hv1]; exact hR_v
    have hqR : ctx.extR ch₃ q = w₀ := by
      have hq1 : q = ctx.σ₁.symm y₁ := (ctx.σ₁.symm_apply_apply q).symm
      rw [hq1, ctx.extR_flipAt_eq ch₂ y₁,
          ctx.extL_flipAt_ne ch₁ x₁ u_ctr (by rw [hsu0]; exact hy1_ne_x1),
          ctx.extL_flipAt_ne ch x₃ u_ctr (by rw [hsu0]; exact hy1_ne_x3)]
    have hrL : ctx.extL ch₃ r = z₄ := by
      rw [ctx.extL_flipAt_ne ch₂ y₁ r hz3_ne_y1,
          ctx.extL_flipAt_ne ch₁ x₁ r hz3_ne_x1,
          ctx.extL_flipAt_ne ch x₃ r hz3_ne_x3]
    have hrR : ctx.extR ch₃ r = x₀ := by
      rw [ctx.extR_flipAt_ne ch₂ y₁ r (by rw [hsr1]; exact hy1_ne_x1.symm),
          ctx.extR_flipAt_eq ch₁ x₁]
      have hv0 : ctx.σ₀.symm x₁ = v := ctx.σ₀.symm_apply_apply v
      rw [hv0, ctx.extL_flipAt_ne ch x₃ v hx13_ne]
    have huL : ctx.extL ch₃ u_ctr = x₁ := by
      rw [ctx.extL_flipAt_eq ch₂ y₁]
      have hq1 : ctx.σ₁.symm y₁ = q := ctx.σ₁.symm_apply_apply q
      rw [hq1, ctx.extR_flipAt_ne ch₁ x₁ q hy1_ne_x1,
          ctx.extR_flipAt_ne ch x₃ q hy1_ne_x3]
      exact hQ_cyc
    have huR : ctx.extR ch₃ u_ctr = w₄ := by
      rw [ctx.extR_flipAt_ne ch₂ y₁ u_ctr hw3_ne_y1,
          ctx.extR_flipAt_ne ch₁ x₁ u_ctr hw3_ne_x1,
          ctx.extR_flipAt_ne ch x₃ u_ctr hw3_ne_x3]
    have hother : ∀ w : V, w ≠ v → w ≠ q → w ≠ r → w ≠ u_ctr →
        ctx.extL ch₃ w = ctx.extL ch w ∧ ctx.extR ch₃ w = ctx.extR ch w := by
      intro w hwv hwq hwr hwu
      have h0_y1 : ctx.σ₀ w ≠ y₁ := fun h => hwu (ctx.σ₀.injective (h.trans hsu0.symm))
      have h0_x1 : ctx.σ₀ w ≠ x₁ := fun h => hwv (ctx.σ₀.injective h)
      have h0_x3 : ctx.σ₀ w ≠ x₃ := fun h => hwq (ctx.σ₀.injective (h.trans hsq0.symm))
      have h1_y1 : ctx.σ₁ w ≠ y₁ := fun h => hwq (ctx.σ₁.injective h)
      have h1_x1 : ctx.σ₁ w ≠ x₁ := fun h => hwr (ctx.σ₁.injective (h.trans hsr1.symm))
      have h1_x3 : ctx.σ₁ w ≠ x₃ := fun h => hwv (ctx.σ₁.injective h)
      exact ⟨by rw [ctx.extL_flipAt_ne ch₂ y₁ w h0_y1, ctx.extL_flipAt_ne ch₁ x₁ w h0_x1,
                    ctx.extL_flipAt_ne ch x₃ w h0_x3],
             by rw [ctx.extR_flipAt_ne ch₂ y₁ w h1_y1, ctx.extR_flipAt_ne ch₁ x₁ w h1_x1,
                    ctx.extR_flipAt_ne ch x₃ w h1_x3]⟩
    have hcf₃ : ∀ w : V, ctx.extL ch₃ w ≠ ctx.extR ch₃ w := by
      intro w
      by_cases hwv : w = v
      · subst hwv; rw [hvL, hvR]; exact hz0_ne_x0
      · by_cases hwq : w = q
        · subst hwq; rw [hqL, hqR]; exact hw0_ne_x1.symm
        · by_cases hwr : w = r
          · subst hwr; rw [hrL, hrR]; exact hz4_ne_x0
          · by_cases hwu : w = u_ctr
            · subst hwu; rw [huL, huR]; exact hw4_ne_x1.symm
            · obtain ⟨eL, eR⟩ := hother w hwv hwq hwr hwu
              rw [eL, eR]; exact hcf w
    have hv_in₃ : v ∈ ctx.pathSet ch₃ := by
      rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff, hvL, hvR]
      exact ⟨Finset.mem_univ _, hz0_ne_x0, hz0_ne_x3, hx01_ne⟩
    refine ⟨ch₃, hcf₃, Finset.card_lt_card ⟨?_, fun hsub => hv_not_path (hsub hv_in₃)⟩⟩
    intro w hw
    have hw_inj := (ctx.extWalk_injective_iff ch w).mp (Finset.mem_filter.mp hw).2
    rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff]
    refine ⟨Finset.mem_univ _, hcf₃ w, ?_⟩
    by_cases hwv : w = v
    · subst hwv; exact (hv_not_path hw).elim
    · by_cases hwq : w = q
      · subst hwq; rw [hqL, hqR, hsq0]; exact ⟨hy1_ne_x1.symm, hw0_ne_x3⟩
      · by_cases hwr : w = r
        · subst hwr; rw [hrL, hrR]; exact ⟨hw_inj.2.1, hx0_ne_z3⟩
        · by_cases hwu : w = u_ctr
          · subst hwu; rw [huL, huR]; exact ⟨hw3_ne_x1.symm, hw_inj.2.2⟩
          · obtain ⟨eL, eR⟩ := hother w hwv hwq hwr hwu
            rw [eL, eR]; exact hw_inj.2
  · -- Case 1: `x₀ = y₄` AND `y₀ ≠ x₁` (flip at `x₃` and `x₁`)
    let r := ctx.σ₁.symm x₁
    let z₃ := ctx.σ₀ r
    let z₀ := ctx.extR ch r
    let z₄ := ctx.extL ch r
    have hsr1 : ctx.σ₁ r = x₁ := ctx.σ₁.apply_symm_apply x₁
    have hrv_ne : r ≠ v := fun h => hx13_ne (by rw [← hsr1, h])
    have hrq_ne : r ≠ q := fun h => hy1_ne_x1 (by dsimp [y₁]; rw [← h, hsr1])
    have hz3_ne_x1 : z₃ ≠ x₁ := by have := ctx.h01_ne r; rwa [hsr1] at this
    have hz3_ne_x3 : z₃ ≠ x₃ := fun h => hrq_ne (ctx.σ₀.injective (h.trans hsq0.symm))
    have hz0_ne_x0 : z₀ ≠ x₀ := by
      have hne := (ctx.extL_ne_extR_at ch x₁).symm
      have hv0 : ctx.σ₀.symm x₁ = v := ctx.σ₀.symm_apply_apply v
      dsimp [z₀, r]; rwa [hv0] at hne
    have hz0_ne_x3 : z₀ ≠ x₃ := by
      intro h
      have hm : (x₁, x₃) ∈ ctx.O := by
        have h1 : (ctx.σ₁ r, z₀) ∈ ctx.O := ctx.extR_mem_O ch r
        rwa [hsr1, h] at h1
      exact ctx.hGood.orient_asym x₁ x₃ ⟨hm, hm_x3x1⟩
    have hz4_ne_x0 : z₄ ≠ x₀ := by
      intro h
      have hm_z3 : (z₃, x₀) ∈ ctx.O := by rw [← h]; exact ctx.extL_mem_O ch r
      have hm_x3x0 : (x₃, x₀) ∈ ctx.O := by rwa [← hT_cyc] at hm_x3y4
      exact ctx.three_in_O_false hx13_ne hz3_ne_x1.symm hz3_ne_x3.symm hm_x1x0 hm_x3x0 hm_z3
    have hx0_ne_z3 : x₀ ≠ z₃ := by
      intro h
      have hHt_x1x0 : (Ht ctx.H (ctx.σ₀.symm.trans ctx.σ₁)).Adj x₁ x₀ := by
        refine ⟨(ctx.hGood.orient_adj x₁ x₀).mpr (Or.inl hm_x1x0), Or.inr ?_⟩
        rw [h]; change ctx.σ₁ (ctx.σ₀.symm (ctx.σ₀ r)) = x₁
        rw [ctx.σ₀.symm_apply_apply, hsr1]
      have hm_x3x0 : (x₃, x₀) ∈ ctx.O := by rwa [← hT_cyc] at hm_x3y4
      exact ctx.hGood.no_trans_trapped x₃ x₁ x₀ hHt_x1x3.symm hHt_x1x0 hm_x3x1 hm_x1x0 hm_x3x0
    let ch₁ := flipAt ch x₃
    let ch₂ := flipAt ch₁ x₁
    have hvL : ctx.extL ch₂ v = z₀ := by
      have hv0 : v = ctx.σ₀.symm x₁ := (ctx.σ₀.symm_apply_apply v).symm
      rw [hv0, ctx.extL_flipAt_eq ch₁ x₁, ctx.extR_flipAt_ne ch x₃ r (by rw [hsr1]; exact hx13_ne)]
    have hvR : ctx.extR ch₂ v = x₀ := by
      rw [ctx.extR_flipAt_ne ch₁ x₁ v hx13_ne.symm]
      have hv1 : v = ctx.σ₁.symm x₃ := (ctx.σ₁.symm_apply_apply v).symm
      rw [hv1, ctx.extR_flipAt_eq ch x₃]; exact hT_cyc.symm
    have hqL : ctx.extL ch₂ q = x₁ := by
      rw [ctx.extL_flipAt_ne ch₁ x₁ q (by rw [hsq0]; exact hx13_ne.symm),
          ctx.extL_flipAt_eq ch x₃]
      have hv1 : ctx.σ₁.symm x₃ = v := ctx.σ₁.symm_apply_apply v
      rw [hv1]; exact hR_v
    have hqR : ctx.extR ch₂ q = y₀ := by
      rw [ctx.extR_flipAt_ne ch₁ x₁ q hy1_ne_x1, ctx.extR_flipAt_ne ch x₃ q hy1_ne_x3]
    have hrL : ctx.extL ch₂ r = z₄ := by
      rw [ctx.extL_flipAt_ne ch₁ x₁ r hz3_ne_x1, ctx.extL_flipAt_ne ch x₃ r hz3_ne_x3]
    have hrR : ctx.extR ch₂ r = x₀ := by
      rw [ctx.extR_flipAt_eq ch₁ x₁]
      have hv0 : ctx.σ₀.symm x₁ = v := ctx.σ₀.symm_apply_apply v
      rw [hv0, ctx.extL_flipAt_ne ch x₃ v hx13_ne]
    have hother : ∀ w : V, w ≠ v → w ≠ q → w ≠ r →
        ctx.extL ch₂ w = ctx.extL ch w ∧ ctx.extR ch₂ w = ctx.extR ch w := by
      intro w hwv hwq hwr
      have h0_x1 : ctx.σ₀ w ≠ x₁ := fun h => hwv (ctx.σ₀.injective h)
      have h0_x3 : ctx.σ₀ w ≠ x₃ := fun h => hwq (ctx.σ₀.injective (h.trans hsq0.symm))
      have h1_x1 : ctx.σ₁ w ≠ x₁ := fun h => hwr (ctx.σ₁.injective (h.trans hsr1.symm))
      have h1_x3 : ctx.σ₁ w ≠ x₃ := fun h => hwv (ctx.σ₁.injective h)
      exact ⟨by rw [ctx.extL_flipAt_ne ch₁ x₁ w h0_x1, ctx.extL_flipAt_ne ch x₃ w h0_x3],
             by rw [ctx.extR_flipAt_ne ch₁ x₁ w h1_x1, ctx.extR_flipAt_ne ch x₃ w h1_x3]⟩
    have hcf₂ : ∀ w : V, ctx.extL ch₂ w ≠ ctx.extR ch₂ w := by
      intro w
      by_cases hwv : w = v
      · subst hwv; rw [hvL, hvR]; exact hz0_ne_x0
      · by_cases hwq : w = q
        · subst hwq; rw [hqL, hqR]; exact Ne.symm hQ_cyc
        · by_cases hwr : w = r
          · subst hwr; rw [hrL, hrR]; exact hz4_ne_x0
          · obtain ⟨eL, eR⟩ := hother w hwv hwq hwr
            rw [eL, eR]; exact hcf w
    have hv_in₂ : v ∈ ctx.pathSet ch₂ := by
      rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff, hvL, hvR]
      exact ⟨Finset.mem_univ _, hz0_ne_x0, hz0_ne_x3, hx01_ne⟩
    refine ⟨ch₂, hcf₂, Finset.card_lt_card ⟨?_, fun hsub => hv_not_path (hsub hv_in₂)⟩⟩
    intro w hw
    have hw_inj := (ctx.extWalk_injective_iff ch w).mp (Finset.mem_filter.mp hw).2
    rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff]
    refine ⟨Finset.mem_univ _, hcf₂ w, ?_⟩
    by_cases hwv : w = v
    · subst hwv; exact (hv_not_path hw).elim
    · by_cases hwq : w = q
      · subst hwq; rw [hqL, hqR]; exact ⟨hy1_ne_x1.symm, hw_inj.2.2⟩
      · by_cases hwr : w = r
        · subst hwr; rw [hrL, hrR]; exact ⟨hw_inj.2.1, hx0_ne_z3⟩
        · obtain ⟨eL, eR⟩ := hother w hwv hwq hwr
          rw [eL, eR]; exact hw_inj.2
  · -- Case 2: `x₀ ≠ y₄` AND `y₀ = x₁` (flip at `x₃` and `y₁`)
    let u_ctr := ctx.σ₀.symm y₁
    let w₃ := ctx.σ₁ u_ctr
    let w₀ := ctx.extL ch u_ctr
    let w₄ := ctx.extR ch u_ctr
    have hsu0 : ctx.σ₀ u_ctr = y₁ := ctx.σ₀.apply_symm_apply y₁
    have huv_ne : u_ctr ≠ v := fun h => hy1_ne_x1 (by rw [← hsu0, h])
    have huq_ne : u_ctr ≠ q := fun h => hy1_ne_x3 (by rw [← hsu0, h, hsq0])
    have hw3_ne_y1 : w₃ ≠ y₁ := by have := (ctx.h01_ne u_ctr).symm; rwa [hsu0] at this
    have hw3_ne_x3 : w₃ ≠ x₃ := fun h => huv_ne (ctx.σ₁.injective h)
    have hm_y1x1 : (y₁, x₁) ∈ ctx.O := by rwa [hQ_cyc] at hm_y1y0
    have hw3_ne_x1 : w₃ ≠ x₁ := by
      intro h
      have hHt_y1x1 : (Ht ctx.H (ctx.σ₀.symm.trans ctx.σ₁)).Adj y₁ x₁ := by
        refine ⟨(ctx.hGood.orient_adj y₁ x₁).mpr (Or.inl hm_y1x1), Or.inl ?_⟩
        change ctx.σ₁ (ctx.σ₀.symm y₁) = x₁
        exact h
      by_cases hadj_y1x3 : ctx.H.Adj y₁ x₃
      · rcases (ctx.hGood.orient_adj y₁ x₃).mp hadj_y1x3 with hm1 | hm2
        · exact ctx.hGood.no_trans_trapped y₁ x₃ x₁ (hHt_x3y1 hadj_y1x3.symm).symm
            hHt_x1x3.symm hm1 hm_x3x1 hm_y1x1
        · exact ctx.hGood.no_trans_trapped x₃ y₁ x₁ (hHt_x3y1 hadj_y1x3.symm)
            hHt_y1x1 hm2 hm_y1x1 hm_x3x1
      · have hiff := ctx.hGood.consistent_p2 y₁ x₁ x₃ hy1_ne_x3 hHt_y1x1 hHt_x1x3
          hadj_y1x3 (Or.inr rfl)
        exact ctx.hGood.orient_asym x₁ x₃ ⟨hiff.mp hm_y1x1, hm_x3x1⟩
    have hw0_ne_x1 : w₀ ≠ x₁ := by
      have hne := ctx.extL_ne_extR_at ch y₁
      have hq1 : ctx.σ₁.symm y₁ = q := ctx.σ₁.symm_apply_apply q
      dsimp [w₀, u_ctr]; rwa [hq1, show ctx.extR ch q = x₁ from hQ_cyc] at hne
    have hw0_ne_x3 : w₀ ≠ x₃ := by
      intro h
      have hm_y1x3 : (y₁, x₃) ∈ ctx.O := by
        have h1 : (ctx.σ₀ u_ctr, w₀) ∈ ctx.O := ctx.extL_mem_O ch u_ctr
        rwa [hsu0, h] at h1
      have hadj : ctx.H.Adj x₃ y₁ := (ctx.hGood.orient_adj x₃ y₁).mpr (Or.inr hm_y1x3)
      exact ctx.hGood.no_trans_trapped y₁ x₃ x₁ (hHt_x3y1 hadj).symm hHt_x1x3.symm
        hm_y1x3 hm_x3x1 hm_y1x1
    have hw4_ne_x1 : w₄ ≠ x₁ := by
      intro h
      have hm_w3x1 : (w₃, x₁) ∈ ctx.O := by rw [← h]; exact ctx.extR_mem_O ch u_ctr
      exact ctx.three_in_O_false hy1_ne_x3.symm hw3_ne_x3.symm hw3_ne_y1.symm hm_x3x1 hm_y1x1 hm_w3x1
    let ch₁ := flipAt ch x₃
    let ch₂ := flipAt ch₁ y₁
    have hvL : ctx.extL ch₂ v = x₀ := by
      rw [ctx.extL_flipAt_ne ch₁ y₁ v hy1_ne_x1.symm, ctx.extL_flipAt_ne ch x₃ v hx13_ne]
    have hvR : ctx.extR ch₂ v = y₄ := by
      rw [ctx.extR_flipAt_ne ch₁ y₁ v hy1_ne_x3.symm]
      have hv1 : v = ctx.σ₁.symm x₃ := (ctx.σ₁.symm_apply_apply v).symm
      rw [hv1, ctx.extR_flipAt_eq ch x₃]
    have hqL : ctx.extL ch₂ q = x₁ := by
      rw [ctx.extL_flipAt_ne ch₁ y₁ q (by rw [hsq0]; exact hy1_ne_x3.symm),
          ctx.extL_flipAt_eq ch x₃]
      have hv1 : ctx.σ₁.symm x₃ = v := ctx.σ₁.symm_apply_apply v
      rw [hv1]; exact hR_v
    have hqR : ctx.extR ch₂ q = w₀ := by
      have hq1 : q = ctx.σ₁.symm y₁ := (ctx.σ₁.symm_apply_apply q).symm
      rw [hq1, ctx.extR_flipAt_eq ch₁ y₁,
          ctx.extL_flipAt_ne ch x₃ u_ctr (by rw [hsu0]; exact hy1_ne_x3)]
    have huL : ctx.extL ch₂ u_ctr = x₁ := by
      rw [ctx.extL_flipAt_eq ch₁ y₁]
      have hq1 : ctx.σ₁.symm y₁ = q := ctx.σ₁.symm_apply_apply q
      rw [hq1, ctx.extR_flipAt_ne ch x₃ q hy1_ne_x3]
      exact hQ_cyc
    have huR : ctx.extR ch₂ u_ctr = w₄ := by
      rw [ctx.extR_flipAt_ne ch₁ y₁ u_ctr hw3_ne_y1, ctx.extR_flipAt_ne ch x₃ u_ctr hw3_ne_x3]
    have hother : ∀ w : V, w ≠ v → w ≠ q → w ≠ u_ctr →
        ctx.extL ch₂ w = ctx.extL ch w ∧ ctx.extR ch₂ w = ctx.extR ch w := by
      intro w hwv hwq hwu
      have h0_y1 : ctx.σ₀ w ≠ y₁ := fun h => hwu (ctx.σ₀.injective (h.trans hsu0.symm))
      have h0_x3 : ctx.σ₀ w ≠ x₃ := fun h => hwq (ctx.σ₀.injective (h.trans hsq0.symm))
      have h1_y1 : ctx.σ₁ w ≠ y₁ := fun h => hwq (ctx.σ₁.injective h)
      have h1_x3 : ctx.σ₁ w ≠ x₃ := fun h => hwv (ctx.σ₁.injective h)
      exact ⟨by rw [ctx.extL_flipAt_ne ch₁ y₁ w h0_y1, ctx.extL_flipAt_ne ch x₃ w h0_x3],
             by rw [ctx.extR_flipAt_ne ch₁ y₁ w h1_y1, ctx.extR_flipAt_ne ch x₃ w h1_x3]⟩
    have hcf₂ : ∀ w : V, ctx.extL ch₂ w ≠ ctx.extR ch₂ w := by
      intro w
      by_cases hwv : w = v
      · subst hwv; rw [hvL, hvR]; exact hT_cyc
      · by_cases hwq : w = q
        · subst hwq; rw [hqL, hqR]; exact hw0_ne_x1.symm
        · by_cases hwu : w = u_ctr
          · subst hwu; rw [huL, huR]; exact hw4_ne_x1.symm
          · obtain ⟨eL, eR⟩ := hother w hwv hwq hwu
            rw [eL, eR]; exact hcf w
    have hv_in₂ : v ∈ ctx.pathSet ch₂ := by
      rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff, hvL, hvR]
      exact ⟨Finset.mem_univ _, hT_cyc, hx03_ne, hy4_ne_x1⟩
    refine ⟨ch₂, hcf₂, Finset.card_lt_card ⟨?_, fun hsub => hv_not_path (hsub hv_in₂)⟩⟩
    intro w hw
    have hw_inj := (ctx.extWalk_injective_iff ch w).mp (Finset.mem_filter.mp hw).2
    rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff]
    refine ⟨Finset.mem_univ _, hcf₂ w, ?_⟩
    by_cases hwv : w = v
    · subst hwv; exact (hv_not_path hw).elim
    · by_cases hwq : w = q
      · subst hwq; rw [hqL, hqR, hsq0]; exact ⟨hy1_ne_x1.symm, hw0_ne_x3⟩
      · by_cases hwu : w = u_ctr
        · subst hwu; rw [huL, huR]; exact ⟨hw3_ne_x1.symm, hw_inj.2.2⟩
        · obtain ⟨eL, eR⟩ := hother w hwv hwq hwu
          rw [eL, eR]; exact hw_inj.2
  · -- Case 0: `x₀ ≠ y₄` AND `y₀ ≠ x₁` (flip at `x₃` alone!)
    let ch₁ := flipAt ch x₃
    have hvL : ctx.extL ch₁ v = x₀ := ctx.extL_flipAt_ne ch x₃ v hx13_ne
    have hvR : ctx.extR ch₁ v = y₄ := by
      have hv1 : v = ctx.σ₁.symm x₃ := (ctx.σ₁.symm_apply_apply v).symm
      rw [hv1, ctx.extR_flipAt_eq ch x₃]
    have hqL : ctx.extL ch₁ q = x₁ := by
      rw [ctx.extL_flipAt_eq ch x₃]
      have hv1 : ctx.σ₁.symm x₃ = v := ctx.σ₁.symm_apply_apply v
      rw [hv1]; exact hR_v
    have hqR : ctx.extR ch₁ q = y₀ := ctx.extR_flipAt_ne ch x₃ q hy1_ne_x3
    have hother : ∀ w : V, w ≠ v → w ≠ q →
        ctx.extL ch₁ w = ctx.extL ch w ∧ ctx.extR ch₁ w = ctx.extR ch w := by
      intro w hwv hwq
      exact ⟨ctx.extL_flipAt_ne ch x₃ w (fun h => hwq (ctx.σ₀.injective (h.trans hsq0.symm))),
             ctx.extR_flipAt_ne ch x₃ w (fun h => hwv (ctx.σ₁.injective h))⟩
    have hcf₁ : ∀ w : V, ctx.extL ch₁ w ≠ ctx.extR ch₁ w := by
      intro w
      by_cases hwv : w = v
      · subst hwv; rw [hvL, hvR]; exact hT_cyc
      · by_cases hwq : w = q
        · subst hwq; rw [hqL, hqR]; exact Ne.symm hQ_cyc
        · obtain ⟨eL, eR⟩ := hother w hwv hwq
          rw [eL, eR]; exact hcf w
    have hv_in₁ : v ∈ ctx.pathSet ch₁ := by
      rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff, hvL, hvR]
      exact ⟨Finset.mem_univ _, hT_cyc, hx03_ne, hy4_ne_x1⟩
    refine ⟨ch₁, hcf₁, Finset.card_lt_card ⟨?_, fun hsub => hv_not_path (hsub hv_in₁)⟩⟩
    intro w hw
    have hw_inj := (ctx.extWalk_injective_iff ch w).mp (Finset.mem_filter.mp hw).2
    rw [pathSet, Finset.mem_filter, ctx.extWalk_injective_iff]
    refine ⟨Finset.mem_univ _, hcf₁ w, ?_⟩
    by_cases hwv : w = v
    · subst hwv; exact (hv_not_path hw).elim
    · by_cases hwq : w = q
      · subst hwq; rw [hqL, hqR]; exact ⟨hy1_ne_x1.symm, hw_inj.2.2⟩
      · obtain ⟨eL, eR⟩ := hother w hwv hwq
        rw [eL, eR]; exact hw_inj.2

lemma improve_leftTri_step (ctx : ExtCtx V) (ch : V → Bool)
    (hcf : ∀ w : V, ctx.extL ch w ≠ ctx.extR ch w)
    {v : V} (hL_v : ctx.extL ch v = ctx.σ₁ v)
    (hnot_dt : ctx.σ₀ (ctx.σ₁.symm (ctx.σ₀ v)) ≠ ctx.σ₁ v) :
    ∃ ch' : V → Bool,
      (∀ w : V, ctx.extL ch' w ≠ ctx.extR ch' w) ∧
      (ctx.pathSet ch).card < (ctx.pathSet ch').card := by
  have hcf_d : ∀ w : V, ctx.dual.extL (dualCh ch) w ≠ ctx.dual.extR (dualCh ch) w := by
    intro w; rw [ctx.dual_extL, ctx.dual_extR]; exact (hcf w).symm
  have hR_d : ctx.dual.extR (dualCh ch) v = ctx.dual.σ₀ v := by
    rw [ctx.dual_extR]; exact hL_v
  obtain ⟨ch_d', hcf_d', hlt_d⟩ := ctx.dual.improve_rightTri_step (dualCh ch) hcf_d hR_d hnot_dt
  let ch' := dualCh ch_d'
  have hd_inv : dualCh ch' = ch_d' := by
    funext u; dsimp [ch', dualCh]; simp
  refine ⟨ch', fun w => ?_, ?_⟩
  · have h := hcf_d' w
    rw [← hd_inv, ctx.dual_extL, ctx.dual_extR] at h
    exact h.symm
  · rw [← ctx.dual_pathSet ch, ← ctx.dual_pathSet ch', hd_inv]
    exact hlt_d

lemma exists_exceptional_choice (ctx : ExtCtx V) :
    ∃ ch : V → Bool,
      (∀ v : V, ctx.extL ch v ≠ ctx.extR ch v) ∧
      (∀ v : V, ctx.extR ch v = ctx.σ₀ v → ctx.σ₁ (ctx.σ₀.symm (ctx.σ₁ v)) = ctx.σ₀ v) ∧
      (∀ v : V, ctx.extL ch v = ctx.σ₁ v → ctx.σ₀ (ctx.σ₁.symm (ctx.σ₀ v)) = ctx.σ₁ v) := by
  have hrec : ∀ k : ℕ, ∀ ch : V → Bool,
      (∀ v : V, ctx.extL ch v ≠ ctx.extR ch v) →
      Fintype.card V - (ctx.pathSet ch).card ≤ k →
      ∃ ch' : V → Bool,
        (∀ v : V, ctx.extL ch' v ≠ ctx.extR ch' v) ∧
        (∀ v : V, ctx.extR ch' v = ctx.σ₀ v → ctx.σ₁ (ctx.σ₀.symm (ctx.σ₁ v)) = ctx.σ₀ v) ∧
        (∀ v : V, ctx.extL ch' v = ctx.σ₁ v → ctx.σ₀ (ctx.σ₁.symm (ctx.σ₀ v)) = ctx.σ₁ v) := by
    intro k
    induction k with
    | zero =>
      intro ch hcf hle
      have hle_u : (ctx.pathSet ch).card ≤ Fintype.card V := Finset.card_le_univ _
      have heq : (ctx.pathSet ch).card = Fintype.card V := by omega
      have huniv : ctx.pathSet ch = Finset.univ := Finset.eq_univ_of_card _ heq
      refine ⟨ch, hcf, fun v hR => ?_, fun v hL => ?_⟩
      · have hmem : v ∈ ctx.pathSet ch := by rw [huniv]; exact Finset.mem_univ _
        exact absurd hR ((ctx.extWalk_injective_iff ch v).mp (Finset.mem_filter.mp hmem).2).2.2
      · have hmem : v ∈ ctx.pathSet ch := by rw [huniv]; exact Finset.mem_univ _
        exact absurd hL ((ctx.extWalk_injective_iff ch v).mp (Finset.mem_filter.mp hmem).2).2.1
    | succ k ih =>
      intro ch hcf hle
      by_cases hbadR : ∃ v : V, ctx.extR ch v = ctx.σ₀ v ∧ ctx.σ₁ (ctx.σ₀.symm (ctx.σ₁ v)) ≠ ctx.σ₀ v
      · obtain ⟨v, hR, hndt⟩ := hbadR
        obtain ⟨ch₁, hcf₁, hlt⟩ := ctx.improve_rightTri_step ch hcf hR hndt
        have hle₁ : (ctx.pathSet ch₁).card ≤ Fintype.card V := Finset.card_le_univ _
        exact ih ch₁ hcf₁ (by omega)
      · by_cases hbadL : ∃ v : V, ctx.extL ch v = ctx.σ₁ v ∧ ctx.σ₀ (ctx.σ₁.symm (ctx.σ₀ v)) ≠ ctx.σ₁ v
        · obtain ⟨v, hL, hndt⟩ := hbadL
          obtain ⟨ch₁, hcf₁, hlt⟩ := ctx.improve_leftTri_step ch hcf hL hndt
          have hle₁ : (ctx.pathSet ch₁).card ≤ Fintype.card V := Finset.card_le_univ _
          exact ih ch₁ hcf₁ (by omega)
        · refine ⟨ch, hcf, fun v hR => ?_, fun v hL => ?_⟩
          · by_contra hne; exact hbadR ⟨v, hR, hne⟩
          · by_contra hne; exact hbadL ⟨v, hL, hne⟩
  obtain ⟨ch₀, hcf₀⟩ := ctx.exists_cycleFree_choice
  exact hrec (Fintype.card V) ch₀ hcf₀ (Nat.sub_le _ _)

/- ### Section 3E: Edge Partition, Balanced Ends, and `CompleteDecomp` (Lemma 3.2) -/

lemma extWalk_adj_step (ctx : ExtCtx V) (ch : V → Bool) (i : V) (s : Fin 4) :
    ctx.G.Adj (ctx.extWalk ch i s.castSucc) (ctx.extWalk ch i s.succ) := by
  fin_cases s <;> dsimp [extWalk] <;> rw [ctx.hG_split]
  · exact Or.inr ((ctx.hGood.orient_adj _ _).mpr (Or.inr (ctx.extL_mem_O ch i)))
  · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inr ((ctx.hGood.orient_adj _ _).mpr (Or.inl (ctx.extR_mem_O ch i)))

lemma extWalk_edge_partition (ctx : ExtCtx V) (ch : V → Bool) :
    ∀ e ∈ ctx.G.edgeSet,
      ∃! p : V × Fin 4, s(ctx.extWalk ch p.1 p.2.castSucc, ctx.extWalk ch p.1 p.2.succ) = e := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have hab : ctx.G.Adj a b := he
    -- Classify each step `(i, s)` into `F`-steps (`s = 1, 2`) vs `H`-steps (`s = 0, 3`)
    have hstep_char : ∀ (i : V) (s : Fin 4),
        s(ctx.extWalk ch i s.castSucc, ctx.extWalk ch i s.succ) = s(a, b) ↔
          ((s = 0 ∧ ((ctx.σ₀ i = a ∧ ctx.extL ch i = b) ∨ (ctx.σ₀ i = b ∧ ctx.extL ch i = a))) ∨
           (s = 1 ∧ ((i = a ∧ ctx.σ₀ i = b) ∨ (i = b ∧ ctx.σ₀ i = a))) ∨
           (s = 2 ∧ ((i = a ∧ ctx.σ₁ i = b) ∨ (i = b ∧ ctx.σ₁ i = a))) ∨
           (s = 3 ∧ ((ctx.σ₁ i = a ∧ ctx.extR ch i = b) ∨ (ctx.σ₁ i = b ∧ ctx.extR ch i = a)))) := by
      intro i s
      fin_cases s <;> dsimp [extWalk] <;> rw [Sym2.eq_iff]
      · exact ⟨fun h => Or.inl ⟨rfl, by tauto⟩, fun h => by rcases h with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩; tauto; nomatch h; nomatch h; nomatch h⟩
      · exact ⟨fun h => Or.inr (Or.inl ⟨rfl, by tauto⟩), fun h => by rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩; nomatch h; tauto; nomatch h; nomatch h⟩
      · exact ⟨fun h => Or.inr (Or.inr (Or.inl ⟨rfl, by tauto⟩)), fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩; nomatch h; nomatch h; tauto; nomatch h⟩
      · exact ⟨fun h => Or.inr (Or.inr (Or.inr ⟨rfl, by tauto⟩)), fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩; nomatch h; nomatch h; nomatch h; tauto⟩
    rcases (ctx.hG_split a b).mp hab with hF | hH
    · -- Edge `s(a, b)` belongs to `F` (`s = 1` or `s = 2`)
      have hnot_H : ¬ ctx.H.Adj a b := fun h => ctx.hFH_disj a b ⟨hF, h⟩
      have hno_03 : ∀ i : V,
          ¬ ((ctx.σ₀ i = a ∧ ctx.extL ch i = b) ∨ (ctx.σ₀ i = b ∧ ctx.extL ch i = a)) ∧
          ¬ ((ctx.σ₁ i = a ∧ ctx.extR ch i = b) ∨ (ctx.σ₁ i = b ∧ ctx.extR ch i = a)) := by
        intro i
        refine ⟨?_, ?_⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hm := ctx.extL_mem_O ch i; rw [h1, h2] at hm
            exact hnot_H ((ctx.hGood.orient_adj a b).mpr (Or.inl hm))
          · have hm := ctx.extL_mem_O ch i; rw [h1, h2] at hm
            exact hnot_H ((ctx.hGood.orient_adj a b).mpr (Or.inr hm))
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · have hm := ctx.extR_mem_O ch i; rw [h1, h2] at hm
            exact hnot_H ((ctx.hGood.orient_adj a b).mpr (Or.inl hm))
          · have hm := ctx.extR_mem_O ch i; rw [h1, h2] at hm
            exact hnot_H ((ctx.hGood.orient_adj a b).mpr (Or.inr hm))
      rcases hF with h0ab | h1ab | h0ba | h1ba
      · refine ⟨(a, 1), (hstep_char a 1).mpr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, h0ab⟩⟩)), ?_⟩
        rintro ⟨i, s⟩ his
        rcases (hstep_char i s).mp his with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩
        · exact ((hno_03 i).1 h).elim
        · rcases h with ⟨hia, _⟩ | ⟨hib, hbi⟩
          · rw [hia]
          · rw [hib] at hbi; exact (ctx.hF_asym a b ⟨Or.inl h0ab, Or.inl hbi⟩).elim
        · rcases h with ⟨hia, h1⟩ | ⟨hib, h1⟩
          · rw [hia] at h1; exact (ctx.h01_ne a (h0ab.trans h1.symm)).elim
          · rw [hib] at h1; exact (ctx.hF_asym a b ⟨Or.inl h0ab, Or.inr h1⟩).elim
        · exact ((hno_03 i).2 h).elim
      · refine ⟨(a, 2), (hstep_char a 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl ⟨rfl, h1ab⟩⟩))), ?_⟩
        rintro ⟨i, s⟩ his
        rcases (hstep_char i s).mp his with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩
        · exact ((hno_03 i).1 h).elim
        · rcases h with ⟨hia, h0⟩ | ⟨hib, h0⟩
          · rw [hia] at h0; exact (ctx.h01_ne a (h0.trans h1ab.symm)).elim
          · rw [hib] at h0; exact (ctx.hF_asym a b ⟨Or.inr h1ab, Or.inl h0⟩).elim
        · rcases h with ⟨hia, _⟩ | ⟨hib, h1⟩
          · rw [hia]
          · rw [hib] at h1; exact (ctx.hF_asym a b ⟨Or.inr h1ab, Or.inr h1⟩).elim
        · exact ((hno_03 i).2 h).elim
      · refine ⟨(b, 1), (hstep_char b 1).mpr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, h0ba⟩⟩)), ?_⟩
        rintro ⟨i, s⟩ his
        rcases (hstep_char i s).mp his with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩
        · exact ((hno_03 i).1 h).elim
        · rcases h with ⟨hia, h0⟩ | ⟨hib, _⟩
          · rw [hia] at h0; exact (ctx.hF_asym a b ⟨Or.inl h0, Or.inl h0ba⟩).elim
          · rw [hib]
        · rcases h with ⟨hia, h1⟩ | ⟨hib, h1⟩
          · rw [hia] at h1; exact (ctx.hF_asym a b ⟨Or.inr h1, Or.inl h0ba⟩).elim
          · rw [hib] at h1; exact (ctx.h01_ne b (h0ba.trans h1.symm)).elim
        · exact ((hno_03 i).2 h).elim
      · refine ⟨(b, 2), (hstep_char b 2).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, h1ba⟩⟩))), ?_⟩
        rintro ⟨i, s⟩ his
        rcases (hstep_char i s).mp his with ⟨_, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨_, h⟩
        · exact ((hno_03 i).1 h).elim
        · rcases h with ⟨hia, h0⟩ | ⟨hib, h0⟩
          · rw [hia] at h0; exact (ctx.hF_asym a b ⟨Or.inl h0, Or.inr h1ba⟩).elim
          · rw [hib] at h0; exact (ctx.h01_ne b (h0.trans h1ba.symm)).elim
        · rcases h with ⟨hia, h1⟩ | ⟨hib, _⟩
          · rw [hia] at h1; exact (ctx.hF_asym a b ⟨Or.inr h1, Or.inr h1ba⟩).elim
          · rw [hib]
        · exact ((hno_03 i).2 h).elim
    · -- Edge `s(a, b)` belongs to `H` (`s = 0` or `s = 3`)
      have hnot_F : ¬ (ctx.σ₀ a = b ∨ ctx.σ₁ a = b ∨ ctx.σ₀ b = a ∨ ctx.σ₁ b = a) :=
        fun h => ctx.hFH_disj a b ⟨h, hH⟩
      have hno_12 : ∀ i : V,
          ¬ ((i = a ∧ ctx.σ₀ i = b) ∨ (i = b ∧ ctx.σ₀ i = a)) ∧
          ¬ ((i = a ∧ ctx.σ₁ i = b) ∨ (i = b ∧ ctx.σ₁ i = a)) := by
        intro i
        refine ⟨?_, ?_⟩
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact hnot_F (Or.inl h)
          · exact hnot_F (Or.inr (Or.inr (Or.inl h)))
        · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
          · exact hnot_F (Or.inr (Or.inl h))
          · exact hnot_F (Or.inr (Or.inr (Or.inr h)))
      -- Helper when `(u, w) ∈ O` with `{u, w} = {a, b}`
      have hH_dir : ∀ (u w : V), (u, w) ∈ ctx.O → (u = a ∧ w = b ∨ u = b ∧ w = a) →
          ∃! p : V × Fin 4, s(ctx.extWalk ch p.1 p.2.castSucc, ctx.extWalk ch p.1 p.2.succ) = s(a, b) := by
        intro u w huw huw_ab
        have hnot_wu : (w, u) ∉ ctx.O := fun h => ctx.hGood.orient_asym u w ⟨huw, h⟩
        rcases (ctx.mem_O_iff_ext ch u w).mp huw with hwL | hwR
        · refine ⟨(ctx.σ₀.symm u, 0), ?_, ?_⟩
          · dsimp only; rw [hstep_char]; left
            refine ⟨rfl, ?_⟩
            rw [ctx.σ₀.apply_symm_apply, ← hwL]
            rcases huw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          · rintro ⟨i, s⟩ his
            rcases (hstep_char i s).mp his with ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
            · have hi : ctx.σ₀ i = u := by
                rcases huw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h1
                · have hm := ctx.extL_mem_O ch i; rw [h1, h2] at hm; exact (hnot_wu hm).elim
                · have hm := ctx.extL_mem_O ch i; rw [h1, h2] at hm; exact (hnot_wu hm).elim
                · exact h1
              exact Prod.ext (by rw [← hi, ctx.σ₀.symm_apply_apply]) rfl
            · exact ((hno_12 i).1 h).elim
            · exact ((hno_12 i).2 h).elim
            · have hi : ctx.σ₁ i = u ∧ ctx.extR ch i = w := by
                rcases huw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨h1, h2⟩
                · have hm := ctx.extR_mem_O ch i; rw [h1, h2] at hm; exact (hnot_wu hm).elim
                · have hm := ctx.extR_mem_O ch i; rw [h1, h2] at hm; exact (hnot_wu hm).elim
                · exact ⟨h1, h2⟩
              have hi_eq : i = ctx.σ₁.symm u := by rw [← hi.1, ctx.σ₁.symm_apply_apply]
              rw [hi_eq, hwL] at hi
              exact (ctx.extL_ne_extR_at ch u hi.2.symm).elim
        · refine ⟨(ctx.σ₁.symm u, 3), ?_, ?_⟩
          · dsimp only; rw [hstep_char]; right; right; right
            refine ⟨rfl, ?_⟩
            rw [ctx.σ₁.apply_symm_apply, ← hwR]
            rcases huw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto
          · rintro ⟨i, s⟩ his
            rcases (hstep_char i s).mp his with ⟨rfl, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨rfl, h⟩
            · have hi : ctx.σ₀ i = u ∧ ctx.extL ch i = w := by
                rcases huw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact ⟨h1, h2⟩
                · have hm := ctx.extL_mem_O ch i; rw [h1, h2] at hm; exact (hnot_wu hm).elim
                · have hm := ctx.extL_mem_O ch i; rw [h1, h2] at hm; exact (hnot_wu hm).elim
                · exact ⟨h1, h2⟩
              have hi_eq : i = ctx.σ₀.symm u := by rw [← hi.1, ctx.σ₀.symm_apply_apply]
              rw [hi_eq, hwR] at hi
              exact (ctx.extL_ne_extR_at ch u hi.2).elim
            · exact ((hno_12 i).1 h).elim
            · exact ((hno_12 i).2 h).elim
            · have hi : ctx.σ₁ i = u := by
                rcases huw_ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · exact h1
                · have hm := ctx.extR_mem_O ch i; rw [h1, h2] at hm; exact (hnot_wu hm).elim
                · have hm := ctx.extR_mem_O ch i; rw [h1, h2] at hm; exact (hnot_wu hm).elim
                · exact h1
              exact Prod.ext (by rw [← hi, ctx.σ₁.symm_apply_apply]) rfl
      rcases (ctx.hGood.orient_adj a b).mp hH with habO | hbaO
      · exact hH_dir a b habO (Or.inl ⟨rfl, rfl⟩)
      · exact hH_dir b a hbaO (Or.inr ⟨rfl, rfl⟩)

lemma extWalk_balanced_ends (ctx : ExtCtx V) (ch : V → Bool) (v : V) :
    ((Finset.univ : Finset (V × Bool)).filter
      (fun p => (if p.2 then ctx.extWalk ch p.1 4 else ctx.extWalk ch p.1 0) = v)).card = 2 := by
  rw [← ctx.hGood.orient_in v]
  refine Finset.card_bij
    (fun p _ => if p.2 then ctx.σ₁ p.1 else ctx.σ₀ p.1)
    (fun p hp => ?_)
    (fun p₁ hp₁ p₂ hp₂ heq => ?_)
    (fun u hu => ?_)
  · have h := (Finset.mem_filter.mp hp).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases p with ⟨i, side⟩
    cases side
    · dsimp [extWalk] at h ⊢; rw [← h]; exact ctx.extL_mem_O ch i
    · dsimp [extWalk] at h ⊢; rw [← h]; exact ctx.extR_mem_O ch i
  · have h1 := (Finset.mem_filter.mp hp₁).2
    have h2 := (Finset.mem_filter.mp hp₂).2
    rcases p₁ with ⟨i₁, b₁⟩
    rcases p₂ with ⟨i₂, b₂⟩
    cases b₁ <;> cases b₂
    · dsimp at heq; exact Prod.ext (ctx.σ₀.injective heq) rfl
    · dsimp [extWalk] at heq h1 h2
      have hi1 : i₁ = ctx.σ₀.symm (ctx.σ₁ i₂) := by rw [← heq, ctx.σ₀.symm_apply_apply]
      have hi2 : i₂ = ctx.σ₁.symm (ctx.σ₁ i₂) := (ctx.σ₁.symm_apply_apply i₂).symm
      have hne := ctx.extL_ne_extR_at ch (ctx.σ₁ i₂)
      rw [← hi1, h1] at hne
      nth_rw 1 [← hi2] at hne
      exact (hne h2.symm).elim
    · dsimp [extWalk] at heq h1 h2
      have hi2 : i₂ = ctx.σ₀.symm (ctx.σ₁ i₁) := by rw [heq, ctx.σ₀.symm_apply_apply]
      have hi1 : i₁ = ctx.σ₁.symm (ctx.σ₁ i₁) := (ctx.σ₁.symm_apply_apply i₁).symm
      have hne := ctx.extL_ne_extR_at ch (ctx.σ₁ i₁)
      rw [← hi2, h2] at hne
      nth_rw 1 [← hi1] at hne
      exact (hne h1.symm).elim
    · dsimp at heq; exact Prod.ext (ctx.σ₁.injective heq) rfl
  · have huO := (Finset.mem_filter.mp hu).2
    rcases (ctx.mem_O_iff_ext ch u v).mp huO with hvL | hvR
    · refine ⟨(ctx.σ₀.symm u, false), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp [extWalk]; exact hvL.symm
      · dsimp; exact ctx.σ₀.apply_symm_apply u
    · refine ⟨(ctx.σ₁.symm u, true), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · dsimp [extWalk]; exact hvR.symm
      · dsimp; exact ctx.σ₁.apply_symm_apply u

end ExtCtx

/- ### Section 3F: `IsCompleteDecomp` Definition and Existence Theorem (Lemma 3.2) -/

def OrientOf {V : Type*} (W : V → Fin 5 → V) (i : V) (X : Fin 5 → V) : Prop :=
  X = W i ∨ X = revWalk (W i)

/-- Exceptional pair `X = {X₁, X₂}` (`X₁ ∈ {W i₁, (W i₁)⁻}`, `X₂ ∈ {W i₂, (W i₂)⁻}`, `i₁ ≠ i₂`)
with `X₂ 4 = X₂ 1 = X₁ 1` (central vertex `b := X₂ 1`) and `X₁ 3 = X₂ 3` (`d := X₂ 3`). -/
def IsExcPair {V : Type*} (W : V → Fin 5 → V) (i₁ i₂ : V) (X₁ X₂ : Fin 5 → V) : Prop :=
  i₁ ≠ i₂ ∧ OrientOf W i₁ X₁ ∧ OrientOf W i₂ X₂ ∧
    X₂ 4 = X₂ 1 ∧ X₁ 1 = X₂ 1 ∧ X₁ 3 = X₂ 3

/-- Botler–Talon Definition 3.1: Complete 4-tracking decomposition of an 8-regular graph `G`. -/
structure IsCompleteDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (W : V → Fin 5 → V) : Prop where
  adj_step : ∀ i : V, ∀ s : Fin 4, G.Adj (W i s.castSucc) (W i s.succ)
  edge_partition : ∀ e ∈ G.edgeSet, ∃! p : V × Fin 4, s(W p.1 p.2.castSucc, W p.1 p.2.succ) = e
  no_4cycle : ∀ i : V, W i 0 ≠ W i 4
  balanced_ends : ∀ v : V,
    ((Finset.univ : Finset (V × Bool)).filter
      (fun p => (if p.2 then W p.1 4 else W p.1 0) = v)).card = 2
  hang_pos : ∀ v : V, ∃ p : V × Bool, (if p.2 then W p.1 3 else W p.1 1) = v
  tri_in_exc : ∀ i : V, ¬ Function.Injective (W i) → ∃ i₁ X₁ X₂, IsExcPair W i₁ i X₁ X₂
  center_end_of_hang : ∀ i₁ i₂ X₁ X₂, IsExcPair W i₁ i₂ X₁ X₂ →
    ∀ j : V, (W j 1 = X₁ 2 ∨ W j 3 = X₁ 2 ∨ W j 1 = X₂ 2 ∨ W j 3 = X₂ 2) →
      (∃ s : Fin 5, W j s = X₂ 1) → (W j 0 = X₂ 1 ∨ W j 4 = X₂ 1)

lemma orientOf_step_mem {V : Type*} {G : SimpleGraph V} {W : V → Fin 5 → V}
    (hadj : ∀ (i : V) (s : Fin 4), G.Adj (W i s.castSucc) (W i s.succ))
    {i : V} {X : Fin 5 → V} (hX : OrientOf W i X) (s : Fin 4) :
    ∃ t : Fin 4, s(W i t.castSucc, W i t.succ) = s(X s.castSucc, X s.succ) ∧
      G.Adj (X s.castSucc) (X s.succ) := by
  rcases hX with rfl | rfl
  · exact ⟨s, rfl, hadj i s⟩
  · fin_cases s
    · exact ⟨3, Sym2.eq_swap, (hadj i 3).symm⟩
    · exact ⟨2, Sym2.eq_swap, (hadj i 2).symm⟩
    · exact ⟨1, Sym2.eq_swap, (hadj i 1).symm⟩
    · exact ⟨0, Sym2.eq_swap, (hadj i 0).symm⟩

/-- Lemma 3.2 of Botler–Talon: Every finite 8-regular simple graph admits a complete decomposition. -/
theorem exists_completeDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_reg : ∀ v : V, G.degree v = 8) :
    ∃ W : V → Fin 5 → V, IsCompleteDecomp G W := by
  obtain ⟨ctx, hG_eq⟩ := nonempty_extCtx_of_eight_regular G hG_reg
  subst hG_eq
  obtain ⟨ch, hcf, hdtR, hdtL⟩ := ctx.exists_exceptional_choice
  let W : V → Fin 5 → V := ctx.extWalk ch
  have hadj := ctx.extWalk_adj_step ch
  have hpart := ctx.extWalk_edge_partition ch
  refine ⟨W, hadj, hpart, hcf, ctx.extWalk_balanced_ends ch, ?_, ?_, ?_⟩
  · -- `hang_pos`
    intro v
    refine ⟨(ctx.σ₀.symm v, false), ?_⟩
    dsimp [W, ExtCtx.extWalk]
    exact ctx.σ₀.apply_symm_apply v
  · -- `tri_in_exc`
    intro i₂ hnot_inj
    have htri : ctx.extL ch i₂ = ctx.σ₁ i₂ ∨ ctx.extR ch i₂ = ctx.σ₀ i₂ := by
      by_contra hnone
      push Not at hnone
      exact hnot_inj ((ctx.extWalk_injective_iff ch i₂).mpr ⟨hcf i₂, hnone.1, hnone.2⟩)
    rcases htri with hL | hR
    · -- Left triangle at `i₂`: `X₂ = revWalk (W i₂)`, `i₁ = σ₁.symm (σ₀ i₂)`, `X₁ = W i₁`
      let d := ctx.σ₀ i₂
      let b := ctx.σ₁ i₂
      let i₁ := ctx.σ₁.symm d
      have hs1_i1 : ctx.σ₁ i₁ = d := ctx.σ₁.apply_symm_apply d
      have hs0_i1 : ctx.σ₀ i₁ = b := hdtL i₂ hL
      have hne12 : i₁ ≠ i₂ := fun h => ctx.h01_ne i₂ (by change d = ctx.σ₁ i₂; rw [← hs1_i1, h])
      refine ⟨i₁, W i₁, revWalk (W i₂), hne12, Or.inl rfl, Or.inr rfl, ?_, ?_, ?_⟩
      · dsimp [W, ExtCtx.extWalk]; exact hL
      · dsimp [W, ExtCtx.extWalk]; exact hs0_i1
      · dsimp [W, ExtCtx.extWalk]; exact hs1_i1
    · -- Right triangle at `i₂`: `X₂ = W i₂`, `i₁ = σ₀.symm (σ₁ i₂)`, `X₁ = revWalk (W i₁)`
      let b := ctx.σ₀ i₂
      let d := ctx.σ₁ i₂
      let i₁ := ctx.σ₀.symm d
      have hs0_i1 : ctx.σ₀ i₁ = d := ctx.σ₀.apply_symm_apply d
      have hs1_i1 : ctx.σ₁ i₁ = b := hdtR i₂ hR
      have hne12 : i₁ ≠ i₂ := fun h => ctx.h01_ne i₂ (by change ctx.σ₀ i₂ = d; rw [← hs0_i1, h])
      refine ⟨i₁, revWalk (W i₁), W i₂, hne12, Or.inr rfl, Or.inl rfl, ?_, ?_, ?_⟩
      · dsimp [W, ExtCtx.extWalk]; exact hR
      · dsimp [W, ExtCtx.extWalk]; exact hs1_i1
      · dsimp [W, ExtCtx.extWalk]; exact hs0_i1
  · -- `center_end_of_hang` (Item (iii) of Definition 3.1)
    intro i₁ i₂ X₁ X₂ ⟨hne12, hX₁, hX₂, _, h11, h33⟩ j hj_hang ⟨s, hjs⟩
    let b := X₂ 1
    let d := X₂ 3
    -- Observe `X₁ 2 = i₁`, `X₂ 2 = i₂`, and `{σ₀ i₁, σ₁ i₁} = {b, d} = {σ₀ i₂, σ₁ i₂}`
    have hX1_2 : X₁ 2 = i₁ := by rcases hX₁ with rfl | rfl <;> rfl
    have hX2_2 : X₂ 2 = i₂ := by rcases hX₂ with rfl | rfl <;> rfl
    have hb_i1 : ctx.σ₀ i₁ = b ∨ ctx.σ₁ i₁ = b := by
      rcases hX₁ with rfl | rfl
      · exact Or.inl h11
      · exact Or.inr h11
    have hb_i2 : ctx.σ₀ i₂ = b ∨ ctx.σ₁ i₂ = b := by
      rcases hX₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hmem_bd_1 : ∀ u : V, (ctx.σ₀ i₁ = u ∨ ctx.σ₁ i₁ = u) → (u = b ∨ u = d) := by
      intro u hu
      rcases hX₁ with hX | hX
      · rcases hu with h | h
        · exact Or.inl (h.symm.trans (by change W i₁ 1 = b; rw [← hX]; exact h11))
        · exact Or.inr (h.symm.trans (by change W i₁ 3 = d; rw [← hX]; exact h33))
      · rcases hu with h | h
        · exact Or.inr (h.symm.trans (by change revWalk (W i₁) 3 = d; rw [← hX]; exact h33))
        · exact Or.inl (h.symm.trans (by change revWalk (W i₁) 1 = b; rw [← hX]; exact h11))
    have hmem_bd_2 : ∀ u : V, (ctx.σ₀ i₂ = u ∨ ctx.σ₁ i₂ = u) → (u = b ∨ u = d) := by
      intro u hu
      rcases hX₂ with hX | hX
      · rcases hu with h | h
        · exact Or.inl (h.symm.trans (by change W i₂ 1 = b; rw [← hX]))
        · exact Or.inr (h.symm.trans (by change W i₂ 3 = d; rw [← hX]))
      · rcases hu with h | h
        · exact Or.inr (h.symm.trans (by change revWalk (W i₂) 3 = d; rw [← hX]))
        · exact Or.inl (h.symm.trans (by change revWalk (W i₂) 1 = b; rw [← hX]))
    have hhit_bd_1 : ∀ u : V, (u = b ∨ u = d) → (ctx.σ₀ i₁ = u ∨ ctx.σ₁ i₁ = u) := by
      rintro u (rfl | rfl)
      · exact hb_i1
      · rcases hX₁ with rfl | rfl
        · exact Or.inr h33
        · exact Or.inl h33
    have hhit_bd_2 : ∀ u : V, (u = b ∨ u = d) → (ctx.σ₀ i₂ = u ∨ ctx.σ₁ i₂ = u) := by
      rintro u (rfl | rfl)
      · exact hb_i2
      · rcases hX₂ with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl rfl
    have hirr : ∀ k : V, ¬ (ctx.σ₀ k = k ∨ ctx.σ₁ k = k) := by
      rintro k (h | h)
      · exact ctx.h0_irrefl k h
      · exact ctx.h1_irrefl k h
    -- Neither `i₁` nor `i₂` lies in `{σ₀ k, σ₁ k}` for `k ∈ {i₁, i₂}`!
    have hne_j1 : j ≠ i₁ := by
      intro hj_eq
      rw [hj_eq] at hj_hang
      rcases hj_hang with h | h | h | h <;> dsimp [W, ExtCtx.extWalk] at h
      · rw [hX1_2] at h; exact ctx.h0_irrefl i₁ h
      · rw [hX1_2] at h; exact ctx.h1_irrefl i₁ h
      · rw [hX2_2] at h; exact hirr i₂ (hhit_bd_2 i₂ (hmem_bd_1 i₂ (Or.inl h)))
      · rw [hX2_2] at h; exact hirr i₂ (hhit_bd_2 i₂ (hmem_bd_1 i₂ (Or.inr h)))
    have hne_j2 : j ≠ i₂ := by
      intro hj_eq
      rw [hj_eq] at hj_hang
      rcases hj_hang with h | h | h | h <;> dsimp [W, ExtCtx.extWalk] at h
      · rw [hX1_2] at h; exact hirr i₁ (hhit_bd_1 i₁ (hmem_bd_2 i₁ (Or.inl h)))
      · rw [hX1_2] at h; exact hirr i₁ (hhit_bd_1 i₁ (hmem_bd_2 i₁ (Or.inr h)))
      · rw [hX2_2] at h; exact ctx.h0_irrefl i₂ h
      · rw [hX2_2] at h; exact ctx.h1_irrefl i₂ h
    -- Since `{i₁, i₂} = {σ₀.symm b, σ₁.symm b}` (`i₁ ≠ i₂`), `j ∉ {i₁, i₂}` cannot have `σ₀ j = b` or `σ₁ j = b`!
    have hj_not_1 : W j 1 ≠ b := by
      intro h
      dsimp [W, ExtCtx.extWalk] at h
      rcases hb_i1 with hb1 | hb1 <;> rcases hb_i2 with hb2 | hb2
      · exact hne12 (ctx.σ₀.injective (hb1.trans hb2.symm))
      · exact hne_j1 (ctx.σ₀.injective (h.trans hb1.symm))
      · exact hne_j2 (ctx.σ₀.injective (h.trans hb2.symm))
      · exact hne12 (ctx.σ₁.injective (hb1.trans hb2.symm))
    have hj_not_3 : W j 3 ≠ b := by
      intro h
      dsimp [W, ExtCtx.extWalk] at h
      rcases hb_i1 with hb1 | hb1 <;> rcases hb_i2 with hb2 | hb2
      · exact hne12 (ctx.σ₀.injective (hb1.trans hb2.symm))
      · exact hne_j2 (ctx.σ₁.injective (h.trans hb2.symm))
      · exact hne_j1 (ctx.σ₁.injective (h.trans hb1.symm))
      · exact hne12 (ctx.σ₁.injective (hb1.trans hb2.symm))
    have hj_not_2 : W j 2 ≠ b := by
      intro h
      -- Edge `s(b, c)` (`c ∈ {X₁ 2, X₂ 2}`) would appear in BOTH `W j` (`s = 1` or `2`) and `W i₁` or `W i₂`!
      have hdup : ∀ (im : V) (Xm : Fin 5 → V), j ≠ im → OrientOf W im Xm → Xm 1 = b →
          (W j 1 = Xm 2 ∨ W j 3 = Xm 2) → False := by
        intro im Xm hne_jm hXm hXm1 hhang_m
        obtain ⟨tm, htm_eq, hadj_m⟩ := orientOf_step_mem hadj hXm 1
        dsimp at htm_eq hadj_m
        rw [hXm1] at htm_eq hadj_m
        obtain ⟨_, _, huniq⟩ := hpart s(b, Xm 2) hadj_m
        rcases hhang_m with h1 | h3
        · have hj_step : s(W j (1 : Fin 4).castSucc, W j (1 : Fin 4).succ) = s(b, Xm 2) := by
            change s(W j 1, W j 2) = s(b, Xm 2)
            rw [h1, h, Sym2.eq_swap]
          have heq_p := (huniq (j, 1) hj_step).trans (huniq (im, tm) htm_eq).symm
          exact hne_jm (congrArg Prod.fst heq_p)
        · have hj_step : s(W j (2 : Fin 4).castSucc, W j (2 : Fin 4).succ) = s(b, Xm 2) := by
            change s(W j 2, W j 3) = s(b, Xm 2)
            rw [h, h3]
          have heq_p := (huniq (j, 2) hj_step).trans (huniq (im, tm) htm_eq).symm
          exact hne_jm (congrArg Prod.fst heq_p)
      rcases hj_hang with h1 | h1 | h2 | h2
      · exact hdup i₁ X₁ hne_j1 hX₁ h11 (Or.inl h1)
      · exact hdup i₁ X₁ hne_j1 hX₁ h11 (Or.inr h1)
      · exact hdup i₂ X₂ hne_j2 hX₂ rfl (Or.inl h2)
      · exact hdup i₂ X₂ hne_j2 hX₂ rfl (Or.inr h2)
    fin_cases s
    · exact Or.inl hjs
    · exact (hj_not_1 hjs).elim
    · exact (hj_not_2 hjs).elim
    · exact (hj_not_3 hjs).elim
    · exact Or.inr hjs

/- ## Module 4: Part4_CompleteDecomp.lean -/

/- ### Section 4A: Structural Properties of Complete Decompositions -/

def stepIdx {V : Type*} [DecidableEq V] (W : V → Fin 5 → V) (i : V) (X : Fin 5 → V)
    (s : Fin 4) : Fin 4 :=
  if X = W i then s else Fin.rev s

lemma stepIdx_injective {V : Type*} [DecidableEq V] {W : V → Fin 5 → V} {i : V} {X : Fin 5 → V} :
    Function.Injective (stepIdx W i X) := by
  intro s t hst
  dsimp [stepIdx] at hst
  split_ifs at hst
  · exact hst
  · exact Fin.rev_injective hst

lemma stepIdx_edge_eq {V : Type*} [DecidableEq V] {W : V → Fin 5 → V} {i : V} {X : Fin 5 → V}
    (hX : OrientOf W i X) (s : Fin 4) :
    s(W i (stepIdx W i X s).castSucc, W i (stepIdx W i X s).succ) =
      s(X s.castSucc, X s.succ) := by
  dsimp [stepIdx]
  by_cases heq : X = W i
  · rw [if_pos heq, heq]
  · rw [if_neg heq]
    rcases hX with h1 | h2
    · exact (heq h1).elim
    · rw [h2]
      fin_cases s <;> exact Sym2.eq_swap

lemma walk_adj_step {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : V → Fin 5 → V} (hW : IsCompleteDecomp G W)
    {i : V} {X : Fin 5 → V} (hX : OrientOf W i X) (s : Fin 4) :
    G.Adj (X s.castSucc) (X s.succ) :=
  (orientOf_step_mem hW.adj_step hX s).choose_spec.2

lemma walk_edge_unique {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : V → Fin 5 → V} (hW : IsCompleteDecomp G W)
    {i j : V} {X Y : Fin 5 → V} (hX : OrientOf W i X) (hY : OrientOf W j Y)
    {s t : Fin 4}
    (heq : s(X s.castSucc, X s.succ) = s(Y t.castSucc, Y t.succ)) :
    i = j ∧ (X = Y → s = t) := by
  have hadj : s(X s.castSucc, X s.succ) ∈ G.edgeSet := walk_adj_step hW hX s
  obtain ⟨_, _, huniq⟩ := hW.edge_partition _ hadj
  have hp1 : s(W i (stepIdx W i X s).castSucc, W i (stepIdx W i X s).succ) =
      s(X s.castSucc, X s.succ) := stepIdx_edge_eq hX s
  have hp2 : s(W j (stepIdx W j Y t).castSucc, W j (stepIdx W j Y t).succ) =
      s(X s.castSucc, X s.succ) := (stepIdx_edge_eq hY t).trans heq.symm
  have hpair := (huniq (i, stepIdx W i X s) hp1).trans (huniq (j, stepIdx W j Y t) hp2).symm
  have hij : i = j := congrArg Prod.fst hpair
  refine ⟨hij, fun hXY => ?_⟩
  subst hij; subst hXY
  exact stepIdx_injective (congrArg Prod.snd hpair)

lemma orientOf_basic_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : V → Fin 5 → V} (hW : IsCompleteDecomp G W)
    {i : V} {X : Fin 5 → V} (hX : OrientOf W i X) :
    X 0 ≠ X 1 ∧ X 1 ≠ X 2 ∧ X 2 ≠ X 3 ∧ X 3 ≠ X 4 ∧
    X 0 ≠ X 2 ∧ X 1 ≠ X 3 ∧ X 2 ≠ X 4 ∧ X 0 ≠ X 4 ∧
    ¬ (X 0 = X 3 ∧ X 4 = X 1) := by
  have h01 : X 0 ≠ X 1 := G.ne_of_adj (walk_adj_step hW hX 0)
  have h12 : X 1 ≠ X 2 := G.ne_of_adj (walk_adj_step hW hX 1)
  have h23 : X 2 ≠ X 3 := G.ne_of_adj (walk_adj_step hW hX 2)
  have h34 : X 3 ≠ X 4 := G.ne_of_adj (walk_adj_step hW hX 3)
  have h02 : X 0 ≠ X 2 := fun h => by
    have he : s(X (0 : Fin 4).castSucc, X (0 : Fin 4).succ) =
        s(X (1 : Fin 4).castSucc, X (1 : Fin 4).succ) := by
      change s(X 0, X 1) = s(X 1, X 2); rw [h, Sym2.eq_swap]
    exact absurd ((walk_edge_unique hW hX hX he).2 rfl) (by decide)
  have h13 : X 1 ≠ X 3 := fun h => by
    have he : s(X (1 : Fin 4).castSucc, X (1 : Fin 4).succ) =
        s(X (2 : Fin 4).castSucc, X (2 : Fin 4).succ) := by
      change s(X 1, X 2) = s(X 2, X 3); rw [h, Sym2.eq_swap]
    exact absurd ((walk_edge_unique hW hX hX he).2 rfl) (by decide)
  have h24 : X 2 ≠ X 4 := fun h => by
    have he : s(X (2 : Fin 4).castSucc, X (2 : Fin 4).succ) =
        s(X (3 : Fin 4).castSucc, X (3 : Fin 4).succ) := by
      change s(X 2, X 3) = s(X 3, X 4); rw [h, Sym2.eq_swap]
    exact absurd ((walk_edge_unique hW hX hX he).2 rfl) (by decide)
  have h04 : X 0 ≠ X 4 := by
    rcases hX with rfl | rfl
    · exact hW.no_4cycle i
    · exact (hW.no_4cycle i).symm
  have hnot_both : ¬ (X 0 = X 3 ∧ X 4 = X 1) := by
    rintro ⟨e03, e41⟩
    have he : s(X (0 : Fin 4).castSucc, X (0 : Fin 4).succ) =
        s(X (3 : Fin 4).castSucc, X (3 : Fin 4).succ) := by
      change s(X 0, X 1) = s(X 3, X 4); rw [e03, e41]
    exact absurd ((walk_edge_unique hW hX hX he).2 rfl) (by decide)
  exact ⟨h01, h12, h23, h34, h02, h13, h24, h04, hnot_both⟩

lemma orientOf_injective_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : V → Fin 5 → V} (hW : IsCompleteDecomp G W)
    {i : V} {X : Fin 5 → V} (hX : OrientOf W i X) :
    Function.Injective X ↔ (X 0 ≠ X 3 ∧ X 4 ≠ X 1) := by
  have hb := orientOf_basic_ne hW hX
  have hmk : X = mkWalk5 (X 0) (X 1) (X 2) (X 3) (X 4) := by
    funext s; fin_cases s <;> rfl
  rw [hmk, mkWalk5_injective_iff]
  simp only [mkWalk5_0, mkWalk5_1, mkWalk5_3, mkWalk5_4]
  exact ⟨fun ⟨_, _, h03, _, _, _, h14, _, _, _⟩ => ⟨h03, h14.symm⟩,
         fun ⟨h03, h41⟩ => ⟨hb.1, hb.2.2.2.2.1, h03, hb.2.2.2.2.2.2.2.1,
                            hb.2.1, hb.2.2.2.2.2.1, h41.symm,
                            hb.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.1⟩⟩

lemma orientOf_inj_walk {V : Type*} {W : V → Fin 5 → V} {i : V} {X : Fin 5 → V}
    (hX : OrientOf W i X) : Function.Injective X ↔ Function.Injective (W i) := by
  rcases hX with rfl | rfl
  · exact Iff.rfl
  · exact revWalk_injective_iff

lemma orientOf_end_witness {V : Type*} {W : V → Fin 5 → V} {i : V} {X : Fin 5 → V}
    (hX : OrientOf W i X) {v : V} (hv : X 0 = v ∨ X 4 = v) :
    ∃ side : Bool, (if side then W i 4 else W i 0) = v := by
  rcases hX with rfl | rfl <;> rcases hv with h0 | h4
  · exact ⟨false, h0⟩
  · exact ⟨true, h4⟩
  · exact ⟨true, h0⟩
  · exact ⟨false, h4⟩

lemma three_ends_false {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : V → Fin 5 → V} (hW : IsCompleteDecomp G W)
    {v i₁ i₂ i₃ : V} (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (e1 : W i₁ 0 = v ∨ W i₁ 4 = v)
    (e2 : W i₂ 0 = v ∨ W i₂ 4 = v)
    (e3 : W i₃ 0 = v ∨ W i₃ 4 = v) : False := by
  obtain ⟨s₁, hs₁⟩ := orientOf_end_witness (Or.inl rfl) e1
  obtain ⟨s₂, hs₂⟩ := orientOf_end_witness (Or.inl rfl) e2
  obtain ⟨s₃, hs₃⟩ := orientOf_end_witness (Or.inl rfl) e3
  let p₁ : V × Bool := (i₁, s₁)
  let p₂ : V × Bool := (i₂, s₂)
  let p₃ : V × Bool := (i₃, s₃)
  have hp12 : p₁ ≠ p₂ := fun h => h12 (congrArg Prod.fst h)
  have hp13 : p₁ ≠ p₃ := fun h => h13 (congrArg Prod.fst h)
  have hp23 : p₂ ≠ p₃ := fun h => h23 (congrArg Prod.fst h)
  have hsub : ({p₁, p₂, p₃} : Finset (V × Bool)) ⊆
      Finset.univ.filter (fun p => (if p.2 then W p.1 4 else W p.1 0) = v) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [Finset.mem_filter]
    rcases hp with rfl | rfl | rfl
    · exact ⟨Finset.mem_univ _, hs₁⟩
    · exact ⟨Finset.mem_univ _, hs₂⟩
    · exact ⟨Finset.mem_univ _, hs₃⟩
  have hle := Finset.card_le_card hsub
  rw [hW.balanced_ends v,
      Finset.card_insert_of_notMem (by simp [hp12, hp13]),
      Finset.card_insert_of_notMem (by simp [hp23]),
      Finset.card_singleton] at hle
  omega

/-- Complete distinctness and injectivity package for any `IsExcPair W i₁ i₂ X₁ X₂`. -/
lemma excPair_props {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : V → Fin 5 → V} (hW : IsCompleteDecomp G W)
    {i₁ i₂ : V} {X₁ X₂ : Fin 5 → V} (hExc : IsExcPair W i₁ i₂ X₁ X₂) :
    Function.Injective X₁ ∧
    Function.Injective (W i₁) ∧
    ¬ Function.Injective (W i₂) ∧
    X₁ 0 ≠ X₂ 0 ∧
    X₁ 2 ≠ X₂ 2 ∧
    X₁ 0 ≠ X₂ 2 ∧
    X₂ 0 ≠ X₁ 2 ∧
    X₂ 2 ≠ X₁ 4 ∧
    X₂ 0 ≠ X₂ 1 ∧ X₂ 0 ≠ X₂ 2 ∧ X₂ 0 ≠ X₂ 3 ∧
    X₂ 1 ≠ X₂ 2 ∧ X₂ 1 ≠ X₂ 3 ∧ X₂ 2 ≠ X₂ 3 := by
  obtain ⟨hne12, hX₁, hX₂, h41_2, h11, h33⟩ := hExc
  have hb2 := orientOf_basic_ne hW hX₂
  have hinj1 : Function.Injective X₁ := by
    rw [orientOf_injective_iff hW hX₁]
    refine ⟨fun h03 => ?_, fun h41 => ?_⟩
    · have he : s(X₁ (0 : Fin 4).castSucc, X₁ (0 : Fin 4).succ) =
          s(X₂ (3 : Fin 4).castSucc, X₂ (3 : Fin 4).succ) := by
        change s(X₁ 0, X₁ 1) = s(X₂ 3, X₂ 4)
        rw [h03, h11, h33, h41_2]
      exact hne12 (walk_edge_unique hW hX₁ hX₂ he).1
    · have he : s(X₁ (3 : Fin 4).castSucc, X₁ (3 : Fin 4).succ) =
          s(X₂ (3 : Fin 4).castSucc, X₂ (3 : Fin 4).succ) := by
        change s(X₁ 3, X₁ 4) = s(X₂ 3, X₂ 4)
        rw [h41, h11, h33, h41_2]
      exact hne12 (walk_edge_unique hW hX₁ hX₂ he).1
  have hinj_W1 : Function.Injective (W i₁) := (orientOf_inj_walk hX₁).mp hinj1
  have hnot_inj_W2 : ¬ Function.Injective (W i₂) := by
    rw [← orientOf_inj_walk hX₂, orientOf_injective_iff hW hX₂]
    intro h; exact h.2 h41_2
  have ha1_ne_a2 : X₁ 0 ≠ X₂ 0 := fun h => by
    have he : s(X₁ (0 : Fin 4).castSucc, X₁ (0 : Fin 4).succ) =
        s(X₂ (0 : Fin 4).castSucc, X₂ (0 : Fin 4).succ) := by
      change s(X₁ 0, X₁ 1) = s(X₂ 0, X₂ 1); rw [h, h11]
    exact hne12 (walk_edge_unique hW hX₁ hX₂ he).1
  have hc1_ne_c2 : X₁ 2 ≠ X₂ 2 := fun h => by
    have he : s(X₁ (1 : Fin 4).castSucc, X₁ (1 : Fin 4).succ) =
        s(X₂ (1 : Fin 4).castSucc, X₂ (1 : Fin 4).succ) := by
      change s(X₁ 1, X₁ 2) = s(X₂ 1, X₂ 2); rw [h11, h]
    exact hne12 (walk_edge_unique hW hX₁ hX₂ he).1
  have ha1_ne_c2 : X₁ 0 ≠ X₂ 2 := fun h => by
    have he : s(X₁ (0 : Fin 4).castSucc, X₁ (0 : Fin 4).succ) =
        s(X₂ (1 : Fin 4).castSucc, X₂ (1 : Fin 4).succ) := by
      change s(X₁ 0, X₁ 1) = s(X₂ 1, X₂ 2); rw [h, h11, Sym2.eq_swap]
    exact hne12 (walk_edge_unique hW hX₁ hX₂ he).1
  have ha2_ne_c1 : X₂ 0 ≠ X₁ 2 := fun h => by
    have he : s(X₁ (1 : Fin 4).castSucc, X₁ (1 : Fin 4).succ) =
        s(X₂ (0 : Fin 4).castSucc, X₂ (0 : Fin 4).succ) := by
      change s(X₁ 1, X₁ 2) = s(X₂ 0, X₂ 1); rw [h11, ← h, Sym2.eq_swap]
    exact hne12 (walk_edge_unique hW hX₁ hX₂ he).1
  have hc2_ne_e1 : X₂ 2 ≠ X₁ 4 := fun h => by
    have he : s(X₁ (3 : Fin 4).castSucc, X₁ (3 : Fin 4).succ) =
        s(X₂ (2 : Fin 4).castSucc, X₂ (2 : Fin 4).succ) := by
      change s(X₁ 3, X₁ 4) = s(X₂ 2, X₂ 3); rw [h33, ← h, Sym2.eq_swap]
    exact hne12 (walk_edge_unique hW hX₁ hX₂ he).1
  have ha2_ne_d : X₂ 0 ≠ X₂ 3 := fun h03 => hb2.2.2.2.2.2.2.2.2 ⟨h03, h41_2⟩
  exact ⟨hinj1, hinj_W1, hnot_inj_W2, ha1_ne_a2, hc1_ne_c2, ha1_ne_c2, ha2_ne_c1, hc2_ne_e1,
         hb2.1, hb2.2.2.2.2.1, ha2_ne_d, hb2.2.1, hb2.2.2.2.2.2.1, hb2.2.2.1⟩

lemma excPair_unique_right {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {W : V → Fin 5 → V} (hW : IsCompleteDecomp G W)
    {i₁ i₂ i₂' : V} {X₁ X₂ X₁' X₂' : Fin 5 → V}
    (h1 : IsExcPair W i₁ i₂ X₁ X₂) (h2 : IsExcPair W i₁ i₂' X₁' X₂') :
    i₂ = i₂' := by
  obtain ⟨_, hX₁, hX₂, h41, h11, h33⟩ := h1
  obtain ⟨_, hX₁', hX₂', h41', h11', h33'⟩ := h2
  have hpiv : s(X₁' 3, X₁' 1) = s(X₁ 3, X₁ 1) := by
    rcases hX₁ with rfl | rfl <;> rcases hX₁' with rfl | rfl
    · rfl
    · exact Sym2.eq_swap
    · exact Sym2.eq_swap
    · rfl
  have he : s(X₂ (3 : Fin 4).castSucc, X₂ (3 : Fin 4).succ) =
      s(X₂' (3 : Fin 4).castSucc, X₂' (3 : Fin 4).succ) := by
    change s(X₂ 3, X₂ 4) = s(X₂' 3, X₂' 4)
    rw [h41, ← h11, ← h33, h41', ← h11', ← h33', hpiv]
  exact (walk_edge_unique hW hX₂ hX₂' he).1

def incPairs {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → Fin 5 → V) (v : V) : Finset (V × Fin 4) :=
  Finset.univ.filter (fun q => v ∈ s(W q.1 q.2.castSucc, W q.1 q.2.succ))

lemma incPairs_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : V → Fin 5 → V}
    (hW : IsCompleteDecomp G W) (v : V) :
    (incPairs W v).card = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  let other : V × Fin 4 → V := fun q =>
    if W q.1 q.2.castSucc = v then W q.1 q.2.succ else W q.1 q.2.castSucc
  have hother_spec : ∀ q ∈ incPairs W v,
      G.Adj v (other q) ∧
      s(v, other q) = s(W q.1 q.2.castSucc, W q.1 q.2.succ) := by
    intro q hq
    have hadj := hW.adj_step q.1 q.2
    have hmem := (Finset.mem_filter.mp hq).2
    dsimp [other]
    by_cases h1 : W q.1 q.2.castSucc = v
    · rw [if_pos h1]
      exact ⟨by rwa [← h1], by rw [h1]⟩
    · rw [if_neg h1]
      rcases Sym2.mem_iff.mp hmem with hv1 | hv2
      · exact (h1 hv1.symm).elim
      · exact ⟨by rw [hv2]; exact hadj.symm, by rw [hv2, Sym2.eq_swap]⟩
  refine Finset.card_bij (fun q _ => other q)
    (fun q hq => (SimpleGraph.mem_neighborFinset G v _).mpr (hother_spec q hq).1)
    (fun q₁ hq₁ q₂ hq₂ heq => ?_)
    (fun u hu => ?_)
  · have hs1 := (hother_spec q₁ hq₁).2
    have hs2 := (hother_spec q₂ hq₂).2
    have hadj : s(v, other q₁) ∈ G.edgeSet := (hother_spec q₁ hq₁).1
    obtain ⟨_, _, huniq⟩ := hW.edge_partition _ hadj
    have hq₂_eq : s(W q₂.1 q₂.2.castSucc, W q₂.1 q₂.2.succ) = s(v, other q₁) := by
      rw [← hs2, heq]
    exact (huniq q₁ hs1.symm).trans (huniq q₂ hq₂_eq).symm
  · have hadj_vu : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    have hvu_ne : v ≠ u := G.ne_of_adj hadj_vu
    obtain ⟨q, hq_eq, _⟩ := hW.edge_partition s(v, u) hadj_vu
    have hq_in : q ∈ incPairs W v := by
      rw [incPairs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [hq_eq]; exact Sym2.mem_mk_left v u⟩
    refine ⟨q, hq_in, ?_⟩
    have hs := (hother_spec q hq_in).2.trans hq_eq
    rcases Sym2.eq_iff.mp hs with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · exact (hvu_ne h1).elim

/-- In an 8-regular graph, any two index-disjoint exceptional pairs `{i₁, i₂}` and `{q₁, q₂}`
satisfy `Q₂ 1 ≠ X₂ 1` and `Q₂ 1 ≠ X₂ 3` (`5 + 5 > 8` and `4 + 5 > 8`). -/
lemma excPair_disjoint_center_ne {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {W : V → Fin 5 → V}
    (hW : IsCompleteDecomp G W) (hG_reg : ∀ v, G.degree v = 8)
    {i₁ i₂ q₁ q₂ : V} {X₁ X₂ Q₁ Q₂ : Fin 5 → V}
    (hExc1 : IsExcPair W i₁ i₂ X₁ X₂) (hExc2 : IsExcPair W q₁ q₂ Q₁ Q₂)
    (hq1_disj : q₁ ≠ i₁ ∧ q₁ ≠ i₂) (hq2_disj : q₂ ≠ i₁ ∧ q₂ ≠ i₂) :
    Q₂ 1 ≠ X₂ 1 ∧ Q₂ 1 ≠ X₂ 3 := by
  -- Helper: any `IsExcPair W a₁ a₂ A₁ A₂` contributes 5 elements to `incPairs W (A₂ 1)` with `.1 ∈ {a₁, a₂}`
  have hfive_center : ∀ (a₁ a₂ : V) (A₁ A₂ : Fin 5 → V), IsExcPair W a₁ a₂ A₁ A₂ →
      ∃ S : Finset (V × Fin 4), S.card = 5 ∧ S ⊆ incPairs W (A₂ 1) ∧
        ∀ p ∈ S, p.1 = a₁ ∨ p.1 = a₂ := by
    intro a₁ a₂ A₁ A₂ ⟨hne, hA₁, hA₂, h41, h11, _⟩
    let p1 : V × Fin 4 := (a₁, stepIdx W a₁ A₁ 0)
    let p2 : V × Fin 4 := (a₁, stepIdx W a₁ A₁ 1)
    let p3 : V × Fin 4 := (a₂, stepIdx W a₂ A₂ 0)
    let p4 : V × Fin 4 := (a₂, stepIdx W a₂ A₂ 1)
    let p5 : V × Fin 4 := (a₂, stepIdx W a₂ A₂ 3)
    have h12 : p1 ≠ p2 := fun h => absurd (stepIdx_injective (congrArg Prod.snd h)) (by decide)
    have h34 : p3 ≠ p4 := fun h => absurd (stepIdx_injective (congrArg Prod.snd h)) (by decide)
    have h35 : p3 ≠ p5 := fun h => absurd (stepIdx_injective (congrArg Prod.snd h)) (by decide)
    have h45 : p4 ≠ p5 := fun h => absurd (stepIdx_injective (congrArg Prod.snd h)) (by decide)
    have h1_a2 : ∀ t, p1 ≠ (a₂, t) := fun _ h => hne (congrArg Prod.fst h)
    have h2_a2 : ∀ t, p2 ≠ (a₂, t) := fun _ h => hne (congrArg Prod.fst h)
    refine ⟨{p1, p2, p3, p4, p5}, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [p3, p4, p5, h12, h1_a2]),
          Finset.card_insert_of_notMem (by simp [p3, p4, p5, h2_a2]),
          Finset.card_insert_of_notMem (by simp [h34, h35]),
          Finset.card_insert_of_notMem (by simp [h45]),
          Finset.card_singleton]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [incPairs, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · rw [stepIdx_edge_eq hA₁ 0]; change A₂ 1 ∈ s(A₁ 0, A₁ 1); rw [h11]; exact Sym2.mem_mk_right _ _
      · rw [stepIdx_edge_eq hA₁ 1]; change A₂ 1 ∈ s(A₁ 1, A₁ 2); rw [h11]; exact Sym2.mem_mk_left _ _
      · rw [stepIdx_edge_eq hA₂ 0]; change A₂ 1 ∈ s(A₂ 0, A₂ 1); exact Sym2.mem_mk_right _ _
      · rw [stepIdx_edge_eq hA₂ 1]; change A₂ 1 ∈ s(A₂ 1, A₂ 2); exact Sym2.mem_mk_left _ _
      · rw [stepIdx_edge_eq hA₂ 3]; change A₂ 1 ∈ s(A₂ 3, A₂ 4); rw [h41]; exact Sym2.mem_mk_right _ _
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp [p1, p2, p3, p4, p5]
  -- Also `{i₁, i₂}` contributes 4 elements to `incPairs W (X₂ 3)` with `.1 ∈ {i₁, i₂}`
  have hfour_d : ∃ S : Finset (V × Fin 4), S.card = 4 ∧ S ⊆ incPairs W (X₂ 3) ∧
      ∀ p ∈ S, p.1 = i₁ ∨ p.1 = i₂ := by
    obtain ⟨hne, hX₁, hX₂, _, _, h33⟩ := hExc1
    let p1 : V × Fin 4 := (i₁, stepIdx W i₁ X₁ 2)
    let p2 : V × Fin 4 := (i₁, stepIdx W i₁ X₁ 3)
    let p3 : V × Fin 4 := (i₂, stepIdx W i₂ X₂ 2)
    let p4 : V × Fin 4 := (i₂, stepIdx W i₂ X₂ 3)
    have h12 : p1 ≠ p2 := fun h => absurd (stepIdx_injective (congrArg Prod.snd h)) (by decide)
    have h34 : p3 ≠ p4 := fun h => absurd (stepIdx_injective (congrArg Prod.snd h)) (by decide)
    have h1_i2 : ∀ t, p1 ≠ (i₂, t) := fun _ h => hne (congrArg Prod.fst h)
    have h2_i2 : ∀ t, p2 ≠ (i₂, t) := fun _ h => hne (congrArg Prod.fst h)
    refine ⟨{p1, p2, p3, p4}, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [p3, p4, h12, h1_i2]),
          Finset.card_insert_of_notMem (by simp [p3, p4, h2_i2]),
          Finset.card_insert_of_notMem (by simp [h34]),
          Finset.card_singleton]
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rw [incPairs, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hp with rfl | rfl | rfl | rfl
      · rw [stepIdx_edge_eq hX₁ 2]; change X₂ 3 ∈ s(X₁ 2, X₁ 3); rw [h33]; exact Sym2.mem_mk_right _ _
      · rw [stepIdx_edge_eq hX₁ 3]; change X₂ 3 ∈ s(X₁ 3, X₁ 4); rw [h33]; exact Sym2.mem_mk_left _ _
      · rw [stepIdx_edge_eq hX₂ 2]; change X₂ 3 ∈ s(X₂ 2, X₂ 3); exact Sym2.mem_mk_right _ _
      · rw [stepIdx_edge_eq hX₂ 3]; change X₂ 3 ∈ s(X₂ 3, X₂ 4); exact Sym2.mem_mk_left _ _
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> simp [p1, p2, p3, p4]
  obtain ⟨S₁, hS₁_card, hS₁_sub, hS₁_fst⟩ := hfive_center i₁ i₂ X₁ X₂ hExc1
  obtain ⟨S_d, hSd_card, hSd_sub, hSd_fst⟩ := hfour_d
  obtain ⟨S₂, hS₂_card, hS₂_sub, hS₂_fst⟩ := hfive_center q₁ q₂ Q₁ Q₂ hExc2
  have hdisj_S : ∀ T : Finset (V × Fin 4), (∀ p ∈ T, p.1 = i₁ ∨ p.1 = i₂) → Disjoint T S₂ := by
    intro T hT
    rw [Finset.disjoint_left]
    intro p hpT hp2
    rcases hT p hpT with h1 | h2 <;> rcases hS₂_fst p hp2 with g1 | g2
    · exact hq1_disj.1 (g1.symm.trans h1)
    · exact hq2_disj.1 (g2.symm.trans h1)
    · exact hq1_disj.2 (g1.symm.trans h2)
    · exact hq2_disj.2 (g2.symm.trans h2)
  refine ⟨fun heq => ?_, fun heq => ?_⟩
  · rw [heq] at hS₂_sub
    have hle := Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
    rw [Finset.card_union_of_disjoint (hdisj_S S₁ hS₁_fst),
        hS₁_card, hS₂_card, incPairs_card hW, hG_reg] at hle
    omega
  · rw [heq] at hS₂_sub
    have hle := Finset.card_le_card (Finset.union_subset hSd_sub hS₂_sub)
    rw [Finset.card_union_of_disjoint (hdisj_S S_d hSd_fst),
        hSd_card, hS₂_card, incPairs_card hW, hG_reg] at hle
    omega

/- ### Section 4B: 3-Element Complete-Decomposition Improvement Step -/

/-- One strict path-count improvement step on a complete decomposition `W` containing a triangle. -/
lemma improve_completeDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG_reg : ∀ v, G.degree v = 8)
    {W : V → Fin 5 → V} (hW : IsCompleteDecomp G W)
    {i₂ : V} (hi₂_not_inj : ¬ Function.Injective (W i₂)) :
    ∃ W' : V → Fin 5 → V,
      IsCompleteDecomp G W' ∧
      (Finset.univ.filter (fun i : V => Function.Injective (W i))).card <
        (Finset.univ.filter (fun i : V => Function.Injective (W' i))).card := by
  obtain ⟨i₁, X₁, X₂, hExc⟩ := hW.tri_in_exc i₂ hi₂_not_inj
  obtain ⟨hinj_X1, hinj_W1, _, ha1_ne_a2, hc1_ne_c2, ha1_ne_c2, ha2_ne_c1, hc2_ne_e1,
          ha2_ne_b, ha2_ne_c2, ha2_ne_d, hb_ne_c2, hb_ne_d, hc2_ne_d⟩ := excPair_props hW hExc
  obtain ⟨hne12, hX₁, hX₂, hX2_4, hX1_1, hX1_3⟩ := hExc
  let a₁ := X₁ 0
  let b := X₂ 1
  let c₁ := X₁ 2
  let d := X₂ 3
  let e₁ := X₁ 4
  let a₂ := X₂ 0
  let c₂ := X₂ 2
  have hX1_inj10 := (mkWalk5_injective_iff.mp (by
    have hmk : X₁ = mkWalk5 a₁ b c₁ d e₁ := by funext s; fin_cases s <;> [rfl; exact hX1_1; rfl; exact hX1_3; rfl]
    rwa [← hmk]))
  have ha1_ne_b : a₁ ≠ b := hX1_inj10.1
  have ha1_ne_c1 : a₁ ≠ c₁ := hX1_inj10.2.1
  have ha1_ne_d : a₁ ≠ d := hX1_inj10.2.2.1
  have ha1_ne_e1 : a₁ ≠ e₁ := hX1_inj10.2.2.2.1
  have hb_ne_c1 : b ≠ c₁ := hX1_inj10.2.2.2.2.1
  have hc1_ne_d : c₁ ≠ d := hX1_inj10.2.2.2.2.2.2.2.1
  have hc1_ne_e1 : c₁ ≠ e₁ := hX1_inj10.2.2.2.2.2.2.2.2.1
  have hd_ne_e1 : d ≠ e₁ := hX1_inj10.2.2.2.2.2.2.2.2.2
  have hb_ne_e1 : b ≠ e₁ := hX1_inj10.2.2.2.2.2.2.1
  -- Any `q` hanging at `c₁` or `c₂` is distinct from `i₁` and `i₂`
  have hhang_ne_12 : ∀ (q : V) (c : V), (c = c₁ ∨ c = c₂) →
      (W q 1 = c ∨ W q 3 = c) → q ≠ i₁ ∧ q ≠ i₂ := by
    intro q c hc hq
    have hc_not_bd : c ≠ b ∧ c ≠ d := by
      rcases hc with rfl | rfl
      · exact ⟨hb_ne_c1.symm, hc1_ne_d⟩
      · exact ⟨hb_ne_c2.symm, hc2_ne_d⟩
    have hbd_1 : W i₁ 1 = b ∧ W i₁ 3 = d ∨ W i₁ 1 = d ∧ W i₁ 3 = b := by
      rcases hX₁ with rfl | rfl
      · exact Or.inl ⟨hX1_1, hX1_3⟩
      · exact Or.inr ⟨hX1_3, hX1_1⟩
    have hbd_2 : W i₂ 1 = b ∧ W i₂ 3 = d ∨ W i₂ 1 = d ∧ W i₂ 3 = b := by
      rcases hX₂ with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
    refine ⟨fun hq1 => ?_, fun hq2 => ?_⟩
    · rw [hq1] at hq
      rcases hbd_1 with ⟨e1, e3⟩ | ⟨e1, e3⟩ <;> rcases hq with h | h <;>
        [exact hc_not_bd.1 (h.symm.trans e1); exact hc_not_bd.2 (h.symm.trans e3);
         exact hc_not_bd.2 (h.symm.trans e1); exact hc_not_bd.1 (h.symm.trans e3)]
    · rw [hq2] at hq
      rcases hbd_2 with ⟨e1, e3⟩ | ⟨e1, e3⟩ <;> rcases hq with h | h <;>
        [exact hc_not_bd.1 (h.symm.trans e1); exact hc_not_bd.2 (h.symm.trans e3);
         exact hc_not_bd.2 (h.symm.trans e1); exact hc_not_bd.1 (h.symm.trans e3)]
  -- Choose `p₁` hanging at `c₁` and `p₂` hanging at `c₂`; at least one avoids `b`!
  obtain ⟨⟨p₁, s₁⟩, hp₁_s⟩ := hW.hang_pos c₁
  obtain ⟨⟨p₂, s₂⟩, hp₂_s⟩ := hW.hang_pos c₂
  have hp₁_hang : W p₁ 1 = c₁ ∨ W p₁ 3 = c₁ := by cases s₁ <;> [exact Or.inl hp₁_s; exact Or.inr hp₁_s]
  have hp₂_hang : W p₂ 1 = c₂ ∨ W p₂ 3 = c₂ := by cases s₂ <;> [exact Or.inl hp₂_s; exact Or.inr hp₂_s]
  have hp₁_ne12 := hhang_ne_12 p₁ c₁ (Or.inl rfl) hp₁_hang
  have hp₂_ne12 := hhang_ne_12 p₂ c₂ (Or.inr rfl) hp₂_hang
  have havoid_b : (∀ s : Fin 5, W p₁ s ≠ b) ∨ (∀ s : Fin 5, W p₂ s ≠ b) := by
    by_contra hboth
    push Not at hboth
    obtain ⟨hb1, hb2⟩ := hboth
    have hend1 : W p₁ 0 = b ∨ W p₁ 4 = b :=
      hW.center_end_of_hang i₁ i₂ X₁ X₂ ⟨hne12, hX₁, hX₂, hX2_4, hX1_1, hX1_3⟩ p₁
        (hp₁_hang.elim Or.inl (fun h => Or.inr (Or.inl h))) hb1
    have hend2 : W p₂ 0 = b ∨ W p₂ 4 = b :=
      hW.center_end_of_hang i₁ i₂ X₁ X₂ ⟨hne12, hX₁, hX₂, hX2_4, hX1_1, hX1_3⟩ p₂
        (hp₂_hang.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))) hb2
    by_cases hp12 : p₁ = p₂
    · subst hp12
      -- Then `{W p₁ 1, W p₁ 3} = {c₁, c₂}`, so an end `0` or `4` equal to `b` duplicates `s(b, c₁)` or `s(b, c₂)`!
      have hc_at : ∀ u : V, (u = W p₁ 1 ∨ u = W p₁ 3) → u = c₁ ∨ u = c₂ := by
        rintro u (rfl | rfl)
        · rcases hp₁_hang with h1 | h3
          · exact Or.inl h1
          · rcases hp₂_hang with g1 | g3
            · exact Or.inr g1
            · exact (hc1_ne_c2 (h3.symm.trans g3)).elim
        · rcases hp₁_hang with h1 | h3
          · rcases hp₂_hang with g1 | g3
            · exact (hc1_ne_c2 (h1.symm.trans g1)).elim
            · exact Or.inr g3
          · exact Or.inl h3
      have hdup_bc : ∀ (u : V) (step_p : Fin 4),
          s(W p₁ step_p.castSucc, W p₁ step_p.succ) = s(b, u) → (u = c₁ ∨ u = c₂) → False := by
        intro u step_p heq_e huc
        rcases huc with rfl | rfl
        · have he : s(W p₁ step_p.castSucc, W p₁ step_p.succ) =
              s(X₁ (1 : Fin 4).castSucc, X₁ (1 : Fin 4).succ) := by
            rw [heq_e]; change s(b, c₁) = s(X₁ 1, X₁ 2); rw [hX1_1]
          exact hp₁_ne12.1 (walk_edge_unique hW (Or.inl rfl) hX₁ he).1
        · have he : s(W p₁ step_p.castSucc, W p₁ step_p.succ) =
              s(X₂ (1 : Fin 4).castSucc, X₂ (1 : Fin 4).succ) := by
            rw [heq_e]; rfl
          exact hp₁_ne12.2 (walk_edge_unique hW (Or.inl rfl) hX₂ he).1
      rcases hend1 with h0 | h4
      · exact hdup_bc (W p₁ 1) 0 (by change s(W p₁ 0, W p₁ 1) = _; rw [h0]) (hc_at _ (Or.inl rfl))
      · exact hdup_bc (W p₁ 3) 3 (by change s(W p₁ 3, W p₁ 4) = _; rw [h4, Sym2.eq_swap])
          (hc_at _ (Or.inr rfl))
    · have hend_i2 : W i₂ 0 = b ∨ W i₂ 4 = b := by
        rcases hX₂ with rfl | rfl
        · exact Or.inr hX2_4
        · exact Or.inl hX2_4
      exact three_ends_false hW hp12 hp₁_ne12.2 hp₂_ne12.2 hend1 hend2 hend_i2
  -- Extract oriented `P` (`OrientOf W p P`) with `P 1 = c_sel`, `(c_sel, c_oth)` perm of `(c₁, c₂)`, `∀ s, P s ≠ b`
  have hex_P : ∃ (p : V) (P : Fin 5 → V) (c_sel c_oth : V),
      p ≠ i₁ ∧ p ≠ i₂ ∧ OrientOf W p P ∧
      ((c_sel = c₁ ∧ c_oth = c₂) ∨ (c_sel = c₂ ∧ c_oth = c₁)) ∧
      P 1 = c_sel ∧ (∀ s : Fin 5, P s ≠ b) := by
    rcases havoid_b with hav1 | hav2
    · rcases hp₁_hang with h1 | h3
      · exact ⟨p₁, W p₁, c₁, c₂, hp₁_ne12.1, hp₁_ne12.2, Or.inl rfl, Or.inl ⟨rfl, rfl⟩, h1, hav1⟩
      · exact ⟨p₁, revWalk (W p₁), c₁, c₂, hp₁_ne12.1, hp₁_ne12.2, Or.inr rfl, Or.inl ⟨rfl, rfl⟩,
               h3, fun s => hav1 (Fin.rev s)⟩
    · rcases hp₂_hang with h1 | h3
      · exact ⟨p₂, W p₂, c₂, c₁, hp₂_ne12.1, hp₂_ne12.2, Or.inl rfl, Or.inr ⟨rfl, rfl⟩, h1, hav2⟩
      · exact ⟨p₂, revWalk (W p₂), c₂, c₁, hp₂_ne12.1, hp₂_ne12.2, Or.inr rfl, Or.inr ⟨rfl, rfl⟩,
               h3, fun s => hav2 (Fin.rev s)⟩
  obtain ⟨p, P, c_sel, c_oth, hp_ne1, hp_ne2, hP_or, hc_perm, hP1_eq, hP_no_b⟩ := hex_P
  let a₃ := P 0
  let c₃ := P 2
  let d₃ := P 3
  let e₃ := P 4
  have hbP := orientOf_basic_ne hW hP_or
  -- Choose `(a_k, a_l)` permutation of `(a₁, a₂)` with `a₃ ≠ a_k` and `a_l ≠ e₁`
  have hex_ak : ∃ a_k a_l : V,
      ((a_k = a₁ ∧ a_l = a₂) ∨ (a_k = a₂ ∧ a_l = a₁)) ∧
      a₃ ≠ a_k ∧ a_l ≠ e₁ := by
    by_cases ha2_e1 : a₂ = e₁
    · refine ⟨a₂, a₁, Or.inr ⟨rfl, rfl⟩, ?_, ha1_ne_e1⟩
      intro ha3_eq
      have he1_i1 : W i₁ 0 = e₁ ∨ W i₁ 4 = e₁ := by
        rcases hX₁ with rfl | rfl <;> [exact Or.inr rfl; exact Or.inl rfl]
      have he1_i2 : W i₂ 0 = e₁ ∨ W i₂ 4 = e₁ := by
        rcases hX₂ with rfl | rfl <;> [exact Or.inl ha2_e1; exact Or.inr ha2_e1]
      have he1_p : W p 0 = e₁ ∨ W p 4 = e₁ := by
        rcases hP_or with rfl | rfl <;> [exact Or.inl (ha3_eq.trans ha2_e1); exact Or.inr (ha3_eq.trans ha2_e1)]
      exact three_ends_false hW hne12 hp_ne1.symm hp_ne2.symm he1_i1 he1_i2 he1_p
    · by_cases ha3_a1 : a₃ = a₁
      · refine ⟨a₂, a₁, Or.inr ⟨rfl, rfl⟩, ?_, ha1_ne_e1⟩
        rw [ha3_a1]; exact ha1_ne_a2
      · exact ⟨a₁, a₂, Or.inl ⟨rfl, rfl⟩, ha3_a1, ha2_e1⟩
  obtain ⟨a_k, a_l, ha_perm, ha3_ne_ak, hal_ne_e1⟩ := hex_ak
  -- Prove `a₃ ≠ d` (`s(a₃, c_sel)` in `P` vs `s(c_sel, d)` in `X₁` or `X₂`)
  have ha3_ne_d : a₃ ≠ d := by
    intro h
    rcases hc_perm with ⟨hc_s, _⟩ | ⟨hc_s, _⟩
    · have he : s(P (0 : Fin 4).castSucc, P (0 : Fin 4).succ) =
          s(X₁ (2 : Fin 4).castSucc, X₁ (2 : Fin 4).succ) := by
        change s(a₃, P 1) = s(c₁, X₁ 3)
        rw [h, hP1_eq, hc_s, hX1_3, Sym2.eq_swap]
      exact hp_ne1 (walk_edge_unique hW hP_or hX₁ he).1
    · have he : s(P (0 : Fin 4).castSucc, P (0 : Fin 4).succ) =
          s(X₂ (2 : Fin 4).castSucc, X₂ (2 : Fin 4).succ) := by
        change s(a₃, P 1) = s(c₂, d)
        rw [h, hP1_eq, hc_s, Sym2.eq_swap]
      exact hp_ne2 (walk_edge_unique hW hP_or hX₂ he).1
  -- Define the 3 replacement walks `P'`, `T₁'`, `T₂'` and `W'`
  let P' : Fin 5 → V := mkWalk5 b c_sel c₃ d₃ e₃
  let T₁' : Fin 5 → V := mkWalk5 a₃ c_sel d b a_k
  let T₂' : Fin 5 → V := mkWalk5 a_l b c_oth d e₁
  let W' : V → Fin 5 → V := fun j =>
    if j = p then P' else if j = i₁ then T₁' else if j = i₂ then T₂' else W j
  have hW'_p : W' p = P' := by dsimp [W']; rw [if_pos rfl]
  have hW'_i1 : W' i₁ = T₁' := by dsimp [W']; rw [if_neg hp_ne1.symm, if_pos rfl]
  have hW'_i2 : W' i₂ = T₂' := by dsimp [W']; rw [if_neg hp_ne2.symm, if_neg hne12.symm, if_pos rfl]
  have hW'_other : ∀ j : V, j ≠ p → j ≠ i₁ → j ≠ i₂ → W' j = W j := by
    intro j h1 h2 h3; dsimp [W']; rw [if_neg h1, if_neg h2, if_neg h3]
  -- Verify `Function.Injective T₁'` and `Function.Injective T₂'`
  have hc_sel_props : c_sel ≠ d ∧ c_sel ≠ b ∧ c_sel ≠ a₁ ∧ c_sel ≠ a₂ := by
    rcases hc_perm with ⟨hcs, _⟩ | ⟨hcs, _⟩ <;> rw [hcs]
    · exact ⟨hc1_ne_d, hb_ne_c1.symm, ha1_ne_c1.symm, ha2_ne_c1.symm⟩
    · exact ⟨hc2_ne_d, hb_ne_c2.symm, ha1_ne_c2.symm, ha2_ne_c2.symm⟩
  have hc_oth_props : c_oth ≠ d ∧ c_oth ≠ b ∧ c_oth ≠ a₁ ∧ c_oth ≠ a₂ ∧ c_oth ≠ e₁ := by
    rcases hc_perm with ⟨_, hco⟩ | ⟨_, hco⟩ <;> rw [hco]
    · exact ⟨hc2_ne_d, hb_ne_c2.symm, ha1_ne_c2.symm, ha2_ne_c2.symm, hc2_ne_e1⟩
    · exact ⟨hc1_ne_d, hb_ne_c1.symm, ha1_ne_c1.symm, ha2_ne_c1.symm, hc1_ne_e1⟩
  have hak_props : c_sel ≠ a_k ∧ d ≠ a_k ∧ b ≠ a_k := by
    rcases ha_perm with ⟨hak, _⟩ | ⟨hak, _⟩ <;> rw [hak]
    · exact ⟨hc_sel_props.2.2.1, ha1_ne_d.symm, ha1_ne_b.symm⟩
    · exact ⟨hc_sel_props.2.2.2, ha2_ne_d.symm, ha2_ne_b.symm⟩
  have hal_props : a_l ≠ b ∧ a_l ≠ c_oth ∧ a_l ≠ d := by
    rcases ha_perm with ⟨_, hal⟩ | ⟨_, hal⟩ <;> rw [hal]
    · exact ⟨ha2_ne_b, hc_oth_props.2.2.2.1.symm, ha2_ne_d⟩
    · exact ⟨ha1_ne_b, hc_oth_props.2.2.1.symm, ha1_ne_d⟩
  have hinj_T1' : Function.Injective T₁' := by
    dsimp [T₁']; rw [mkWalk5_injective_iff]
    exact ⟨by rw [← hP1_eq]; exact hbP.1, ha3_ne_d, hP_no_b 0, ha3_ne_ak,
           hc_sel_props.1, hc_sel_props.2.1, hak_props.1,
           hb_ne_d.symm, hak_props.2.1, hak_props.2.2⟩
  have hinj_T2' : Function.Injective T₂' := by
    dsimp [T₂']; rw [mkWalk5_injective_iff]
    exact ⟨hal_props.1, hal_props.2.1, hal_props.2.2, hal_ne_e1,
           hc_oth_props.2.1.symm, hb_ne_d, hb_ne_e1,
           hc_oth_props.1, hc_oth_props.2.2.2.2, hd_ne_e1⟩
  have hP'_inj_of_P : Function.Injective (W p) → Function.Injective P' := by
    intro hWp
    have hPinj : Function.Injective P := (orientOf_inj_walk hP_or).mpr hWp
    have he3_ne_csel : c_sel ≠ e₃ := by
      rw [← hP1_eq]; intro h; exact absurd (@hPinj 1 4 h) (by decide)
    dsimp [P']; rw [mkWalk5_injective_iff]
    exact ⟨by rw [← hP1_eq]; exact (hP_no_b 1).symm, (hP_no_b 2).symm, (hP_no_b 3).symm, (hP_no_b 4).symm,
           by rw [← hP1_eq]; exact hbP.2.1, by rw [← hP1_eq]; exact hbP.2.2.2.2.2.1, he3_ne_csel,
           hbP.2.2.1, hbP.2.2.2.2.2.2.1, hbP.2.2.2.1⟩
  -- Strictly more paths in `W'` than in `W`!
  have hpath_lt : (Finset.univ.filter (fun i : V => Function.Injective (W i))).card <
      (Finset.univ.filter (fun i : V => Function.Injective (W' i))).card := by
    have hi2_not : i₂ ∉ Finset.univ.filter (fun i : V => Function.Injective (W i)) := by
      rw [Finset.mem_filter]; intro h; exact hi₂_not_inj h.2
    have hi2_in' : i₂ ∈ Finset.univ.filter (fun i : V => Function.Injective (W' i)) := by
      rw [Finset.mem_filter, hW'_i2]; exact ⟨Finset.mem_univ _, hinj_T2'⟩
    refine Finset.card_lt_card ⟨?_, fun hsub => hi2_not (hsub hi2_in')⟩
    intro j hj
    have hj_inj := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    by_cases hjp : j = p
    · subst hjp; rw [hW'_p]; exact hP'_inj_of_P hj_inj
    · by_cases hj1 : j = i₁
      · subst hj1; rw [hW'_i1]; exact hinj_T1'
      · by_cases hj2 : j = i₂
        · subst hj2; rw [hW'_i2]; exact hinj_T2'
        · rw [hW'_other j hjp hj1 hj2]; exact hj_inj
  -- Verify `adj_step` and `edge_partition` of `W'` via the 12-edge `S₁₂` permutation!
  let f : V × Fin 4 → Sym2 V := fun q => s(W q.1 q.2.castSucc, W q.1 q.2.succ)
  let f' : V × Fin 4 → Sym2 V := fun q => s(W' q.1 q.2.castSucc, W' q.1 q.2.succ)
  let S₁₂ : Finset (V × Fin 4) := ({p, i₁, i₂} : Finset V) ×ˢ (Finset.univ : Finset (Fin 4))
  -- Helper that every edge of `(P, X₁, X₂)` is in `S₁₂.image f` and in `G.edgeSet`
  have hmem_W_S12 : ∀ (j : V) (Y : Fin 5 → V), j ∈ ({p, i₁, i₂} : Finset V) →
      OrientOf W j Y → ∀ s : Fin 4,
        s(Y s.castSucc, Y s.succ) ∈ S₁₂.image f ∧ G.Adj (Y s.castSucc) (Y s.succ) := by
    intro j Y hj hY s
    refine ⟨Finset.mem_image.mpr ⟨(j, stepIdx W j Y s),
              Finset.mem_product.mpr ⟨hj, Finset.mem_univ _⟩, stepIdx_edge_eq hY s⟩,
            walk_adj_step hW hY s⟩
  have hp_in3 : p ∈ ({p, i₁, i₂} : Finset V) := by simp
  have hi1_in3 : i₁ ∈ ({p, i₁, i₂} : Finset V) := by simp
  have hi2_in3 : i₂ ∈ ({p, i₁, i₂} : Finset V) := by simp
  -- Every step of `P', T₁', T₂'` lies in `S₁₂.image f` (giving BOTH `S₁₂.image f' ⊆ S₁₂.image f` AND `adj_step`!)
  have hS12_f'_in_f : ∀ q ∈ S₁₂, f' q ∈ S₁₂.image f ∧ G.Adj (W' q.1 q.2.castSucc) (W' q.1 q.2.succ) := by
    rintro ⟨j, s⟩ hjs
    have hj : j = p ∨ j = i₁ ∨ j = i₂ := by
      have := (Finset.mem_product.mp hjs).1
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    have hadj_of_sym2 : ∀ {u w x y : V}, s(u, w) = s(x, y) → G.Adj x y → G.Adj u w := by
      intro u w x y he hadj
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm
    have hcheck : ∀ {u w : V}, (∃ x y : V, s(u, w) = s(x, y) ∧ s(x, y) ∈ S₁₂.image f ∧ G.Adj x y) →
        s(u, w) ∈ S₁₂.image f ∧ G.Adj u w := by
      rintro u w ⟨x, y, he, hmem, hadj⟩
      exact ⟨he ▸ hmem, hadj_of_sym2 he hadj⟩
    rcases hj with hj_eq | hj_eq | hj_eq
    · dsimp [f']; rw [hj_eq, hW'_p]
      fin_cases s
      · apply hcheck; rcases hc_perm with ⟨hc1, _⟩ | ⟨hc2, _⟩
        · exact ⟨X₁ 1, X₁ 2, by dsimp [P']; rw [hc1, hX1_1], hmem_W_S12 i₁ X₁ hi1_in3 hX₁ 1⟩
        · exact ⟨X₂ 1, X₂ 2, by dsimp [P']; rw [hc2], hmem_W_S12 i₂ X₂ hi2_in3 hX₂ 1⟩
      · apply hcheck; exact ⟨P 1, P 2, by dsimp [P']; rw [hP1_eq], hmem_W_S12 p P hp_in3 hP_or 1⟩
      · apply hcheck; exact ⟨P 2, P 3, rfl, hmem_W_S12 p P hp_in3 hP_or 2⟩
      · apply hcheck; exact ⟨P 3, P 4, rfl, hmem_W_S12 p P hp_in3 hP_or 3⟩
    · dsimp [f']; rw [hj_eq, hW'_i1]
      fin_cases s
      · apply hcheck; exact ⟨P 0, P 1, by dsimp [T₁']; rw [hP1_eq], hmem_W_S12 p P hp_in3 hP_or 0⟩
      · apply hcheck; rcases hc_perm with ⟨hc1, _⟩ | ⟨hc2, _⟩
        · exact ⟨X₁ 2, X₁ 3, by dsimp [T₁']; rw [hc1, hX1_3], hmem_W_S12 i₁ X₁ hi1_in3 hX₁ 2⟩
        · exact ⟨X₂ 2, X₂ 3, by dsimp [T₁']; rw [hc2], hmem_W_S12 i₂ X₂ hi2_in3 hX₂ 2⟩
      · apply hcheck; exact ⟨X₂ 3, X₂ 4, by dsimp [T₁']; rw [hX2_4], hmem_W_S12 i₂ X₂ hi2_in3 hX₂ 3⟩
      · apply hcheck; rcases ha_perm with ⟨hak1, _⟩ | ⟨hak2, _⟩
        · exact ⟨X₁ 0, X₁ 1, by dsimp [T₁']; rw [hak1, hX1_1, Sym2.eq_swap], hmem_W_S12 i₁ X₁ hi1_in3 hX₁ 0⟩
        · exact ⟨X₂ 0, X₂ 1, by dsimp [T₁']; rw [hak2, Sym2.eq_swap], hmem_W_S12 i₂ X₂ hi2_in3 hX₂ 0⟩
    · dsimp [f']; rw [hj_eq, hW'_i2]
      fin_cases s
      · apply hcheck; rcases ha_perm with ⟨_, hal2⟩ | ⟨_, hal1⟩
        · exact ⟨X₂ 0, X₂ 1, by dsimp [T₂']; rw [hal2], hmem_W_S12 i₂ X₂ hi2_in3 hX₂ 0⟩
        · exact ⟨X₁ 0, X₁ 1, by dsimp [T₂']; rw [hal1, hX1_1], hmem_W_S12 i₁ X₁ hi1_in3 hX₁ 0⟩
      · apply hcheck; rcases hc_perm with ⟨_, hco2⟩ | ⟨_, hco1⟩
        · exact ⟨X₂ 1, X₂ 2, by dsimp [T₂']; rw [hco2], hmem_W_S12 i₂ X₂ hi2_in3 hX₂ 1⟩
        · exact ⟨X₁ 1, X₁ 2, by dsimp [T₂']; rw [hco1, hX1_1], hmem_W_S12 i₁ X₁ hi1_in3 hX₁ 1⟩
      · apply hcheck; rcases hc_perm with ⟨_, hco2⟩ | ⟨_, hco1⟩
        · exact ⟨X₂ 2, X₂ 3, by dsimp [T₂']; rw [hco2], hmem_W_S12 i₂ X₂ hi2_in3 hX₂ 2⟩
        · exact ⟨X₁ 2, X₁ 3, by dsimp [T₂']; rw [hco1, hX1_3], hmem_W_S12 i₁ X₁ hi1_in3 hX₁ 2⟩
      · apply hcheck; exact ⟨X₁ 3, X₁ 4, by dsimp [T₂']; rw [hX1_3], hmem_W_S12 i₁ X₁ hi1_in3 hX₁ 3⟩
  -- Conversely, every edge in `S₁₂.image f` lies in `S₁₂.image f'`!
  have hS12_f_sub_f' : S₁₂.image f ⊆ S₁₂.image f' := by
    intro ed hed
    obtain ⟨⟨j, t⟩, hjt, rfl⟩ := Finset.mem_image.mp hed
    have hj : j = p ∨ j = i₁ ∨ j = i₂ := by
      have := (Finset.mem_product.mp hjt).1
      simpa only [Finset.mem_insert, Finset.mem_singleton] using this
    have hput : ∀ {ed₀ : Sym2 V} (k : V) (s : Fin 4), k ∈ ({p, i₁, i₂} : Finset V) →
        f' (k, s) = ed₀ → ed₀ ∈ S₁₂.image f' := fun k s hk heq =>
      Finset.mem_image.mpr ⟨(k, s), Finset.mem_product.mpr ⟨hk, Finset.mem_univ _⟩, heq⟩
    have hor_step : ∀ (k : V) (Y : Fin 5 → V), OrientOf W k Y → ∀ u : Fin 4,
        ∃ s : Fin 4, f (k, u) = s(Y s.castSucc, Y s.succ) := by
      intro k Y hY u
      rcases hY with rfl | rfl
      · exact ⟨u, rfl⟩
      · fin_cases u
        · exact ⟨3, Sym2.eq_swap⟩
        · exact ⟨2, Sym2.eq_swap⟩
        · exact ⟨1, Sym2.eq_swap⟩
        · exact ⟨0, Sym2.eq_swap⟩
    rcases hj with hj_eq | hj_eq | hj_eq
    · rw [hj_eq]
      obtain ⟨s, hs⟩ := hor_step p P hP_or t
      fin_cases s
      · refine hput i₁ 0 hi1_in3 ?_; rw [hs]; dsimp [f', T₁']; rw [hW'_i1]; change s(a₃, c_sel) = s(P 0, P 1); rw [hP1_eq]
      · refine hput p 1 hp_in3 ?_; rw [hs]; dsimp [f', P']; rw [hW'_p]; change s(c_sel, c₃) = s(P 1, P 2); rw [hP1_eq]
      · refine hput p 2 hp_in3 ?_; rw [hs]; dsimp [f', P']; rw [hW'_p]; rfl
      · refine hput p 3 hp_in3 ?_; rw [hs]; dsimp [f', P']; rw [hW'_p]; rfl
    · rw [hj_eq]
      obtain ⟨s, hs⟩ := hor_step i₁ X₁ hX₁ t
      fin_cases s
      · rcases ha_perm with ⟨hak1, _⟩ | ⟨_, hal1⟩
        · refine hput i₁ 3 hi1_in3 ?_; rw [hs]; dsimp [f', T₁']; rw [hW'_i1]
          change s(b, a_k) = s(X₁ 0, X₁ 1); rw [hak1, hX1_1, Sym2.eq_swap]
        · refine hput i₂ 0 hi2_in3 ?_; rw [hs]; dsimp [f', T₂']; rw [hW'_i2]
          change s(a_l, b) = s(X₁ 0, X₁ 1); rw [hal1, hX1_1]
      · rcases hc_perm with ⟨hc1, _⟩ | ⟨_, hco1⟩
        · refine hput p 0 hp_in3 ?_; rw [hs]; dsimp [f', P']; rw [hW'_p]
          change s(b, c_sel) = s(X₁ 1, X₁ 2); rw [hc1, hX1_1]
        · refine hput i₂ 1 hi2_in3 ?_; rw [hs]; dsimp [f', T₂']; rw [hW'_i2]
          change s(b, c_oth) = s(X₁ 1, X₁ 2); rw [hco1, hX1_1]
      · rcases hc_perm with ⟨hc1, _⟩ | ⟨_, hco1⟩
        · refine hput i₁ 1 hi1_in3 ?_; rw [hs]; dsimp [f', T₁']; rw [hW'_i1]
          change s(c_sel, d) = s(X₁ 2, X₁ 3); rw [hc1, hX1_3]
        · refine hput i₂ 2 hi2_in3 ?_; rw [hs]; dsimp [f', T₂']; rw [hW'_i2]
          change s(c_oth, d) = s(X₁ 2, X₁ 3); rw [hco1, hX1_3]
      · refine hput i₂ 3 hi2_in3 ?_; rw [hs]; dsimp [f', T₂']; rw [hW'_i2]
        change s(d, e₁) = s(X₁ 3, X₁ 4); rw [hX1_3]
    · rw [hj_eq]
      obtain ⟨s, hs⟩ := hor_step i₂ X₂ hX₂ t
      fin_cases s
      · rcases ha_perm with ⟨_, hal2⟩ | ⟨hak2, _⟩
        · refine hput i₂ 0 hi2_in3 ?_; rw [hs]; dsimp [f', T₂']; rw [hW'_i2]
          change s(a_l, b) = s(X₂ 0, X₂ 1); rw [hal2]
        · refine hput i₁ 3 hi1_in3 ?_; rw [hs]; dsimp [f', T₁']; rw [hW'_i1]
          change s(b, a_k) = s(X₂ 0, X₂ 1); rw [hak2, Sym2.eq_swap]
      · rcases hc_perm with ⟨_, hco2⟩ | ⟨hc2, _⟩
        · refine hput i₂ 1 hi2_in3 ?_; rw [hs]; dsimp [f', T₂']; rw [hW'_i2]
          change s(b, c_oth) = s(X₂ 1, X₂ 2); rw [hco2]
        · refine hput p 0 hp_in3 ?_; rw [hs]; dsimp [f', P']; rw [hW'_p]
          change s(b, c_sel) = s(X₂ 1, X₂ 2); rw [hc2]
      · rcases hc_perm with ⟨_, hco2⟩ | ⟨hc2, _⟩
        · refine hput i₂ 2 hi2_in3 ?_; rw [hs]; dsimp [f', T₂']; rw [hW'_i2]
          change s(c_oth, d) = s(X₂ 2, X₂ 3); rw [hco2]
        · refine hput i₁ 1 hi1_in3 ?_; rw [hs]; dsimp [f', T₁']; rw [hW'_i1]
          change s(c_sel, d) = s(X₂ 2, X₂ 3); rw [hc2]
      · refine hput i₁ 2 hi1_in3 ?_; rw [hs]; dsimp [f', T₁']; rw [hW'_i1]
        change s(d, b) = s(X₂ 3, X₂ 4); rw [hX2_4]
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hq
    have hadj : f q₁ ∈ G.edgeSet := hW.adj_step q₁.1 q₁.2
    obtain ⟨_, _, huniq⟩ := hW.edge_partition _ hadj
    exact (huniq q₁ rfl).trans (huniq q₂ hq.symm).symm
  have hS12_img_eq : S₁₂.image f' = S₁₂.image f :=
    Finset.Subset.antisymm (fun ed hed => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hed
      exact (hS12_f'_in_f q hq).1) hS12_f_sub_f'
  have hf'_injOn_S12 : Set.InjOn f' ↑S₁₂ := by
    apply Finset.injOn_of_card_image_eq
    rw [hS12_img_eq, Finset.card_image_of_injective _ hf_inj]
  have hadj_W' : ∀ j : V, ∀ s : Fin 4, G.Adj (W' j s.castSucc) (W' j s.succ) := by
    intro j s
    by_cases hj : (j, s) ∈ S₁₂
    · exact (hS12_f'_in_f (j, s) hj).2
    · have hj_not : j ≠ p ∧ j ≠ i₁ ∧ j ≠ i₂ := by
        simp only [S₁₂, Finset.mem_product, Finset.mem_univ, and_true,
                   Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hj
      rw [hW'_other j hj_not.1 hj_not.2.1 hj_not.2.2]
      exact hW.adj_step j s
  have hf'_outside : ∀ q : V × Fin 4, q ∉ S₁₂ → f' q = f q := by
    rintro ⟨j, s⟩ hq
    have hj_not : j ≠ p ∧ j ≠ i₁ ∧ j ≠ i₂ := by
      simp only [S₁₂, Finset.mem_product, Finset.mem_univ, and_true,
                 Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      exact hq
    dsimp [f', f]; rw [hW'_other j hj_not.1 hj_not.2.1 hj_not.2.2]
  have hpart_W' : ∀ e ∈ G.edgeSet, ∃! q : V × Fin 4, f' q = e := by
    intro e he
    obtain ⟨q₀, hq₀_eq, hq₀_uniq⟩ := hW.edge_partition e he
    by_cases hq₀_S : q₀ ∈ S₁₂
    · have he_img : e ∈ S₁₂.image f' := by
        rw [hS12_img_eq]; exact Finset.mem_image.mpr ⟨q₀, hq₀_S, hq₀_eq⟩
      obtain ⟨q₁, hq₁_S, hq₁_eq⟩ := Finset.mem_image.mp he_img
      refine ⟨q₁, hq₁_eq, fun q₂ hq₂_eq => ?_⟩
      dsimp only at hq₂_eq
      by_cases hq₂_S : q₂ ∈ S₁₂
      · exact hf'_injOn_S12 hq₂_S hq₁_S (hq₂_eq.trans hq₁_eq.symm)
      · rw [hf'_outside q₂ hq₂_S] at hq₂_eq
        exact (hq₂_S ((hq₀_uniq q₂ hq₂_eq).trans (hq₀_uniq q₀ hq₀_eq).symm ▸ hq₀_S)).elim
    · refine ⟨q₀, by change f' q₀ = e; rw [hf'_outside q₀ hq₀_S]; exact hq₀_eq, fun q₂ hq₂_eq => ?_⟩
      dsimp only at hq₂_eq
      by_cases hq₂_S : q₂ ∈ S₁₂
      · have he_img : e ∈ S₁₂.image f := by
          rw [← hS12_img_eq]; exact Finset.mem_image.mpr ⟨q₂, hq₂_S, hq₂_eq⟩
        obtain ⟨q₃, hq₃_S, hq₃_eq⟩ := Finset.mem_image.mp he_img
        exact (hq₀_S ((hq₀_uniq q₀ hq₀_eq).trans (hq₀_uniq q₃ hq₃_eq).symm ▸ hq₃_S)).elim
      · rw [hf'_outside q₂ hq₂_S] at hq₂_eq
        exact hq₀_uniq q₂ hq₂_eq
  -- Verify `no_4cycle` of `W'`
  have hno4_W' : ∀ j : V, W' j 0 ≠ W' j 4 := by
    intro j
    by_cases hjp : j = p
    · subst hjp; rw [hW'_p]; exact (hP_no_b 4).symm
    · by_cases hj1 : j = i₁
      · subst hj1; rw [hW'_i1]; exact ha3_ne_ak
      · by_cases hj2 : j = i₂
        · subst hj2; rw [hW'_i2]; exact hal_ne_e1
        · rw [hW'_other j hjp hj1 hj2]; exact hW.no_4cycle j
  -- Verify `balanced_ends` of `W'` via sum over `V`
  have hbal_W' : ∀ v : V,
      ((Finset.univ : Finset (V × Bool)).filter
        (fun q => (if q.2 then W' q.1 4 else W' q.1 0) = v)).card = 2 := by
    have hcard_as_sum : ∀ (U : V → Fin 5 → V) (v : V),
        ((Finset.univ : Finset (V × Bool)).filter
          (fun q => (if q.2 then U q.1 4 else U q.1 0) = v)).card =
        ∑ j : V, ((if U j 0 = v then 1 else 0) + (if U j 4 = v then 1 else 0)) := by
      intro U v
      rw [Finset.card_eq_sum_ones, Finset.sum_filter,
          show (Finset.univ : Finset (V × Bool)) = Finset.univ ×ˢ Finset.univ from rfl,
          Finset.sum_product]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have huniv_b : (Finset.univ : Finset Bool) = {false, true} := by ext x; cases x <;> simp
      rw [huniv_b, Finset.sum_pair (by decide)]
      dsimp
    intro v
    rw [hcard_as_sum W' v, ← hW.balanced_ends v, hcard_as_sum W v]
    let T₃ : Finset V := {p, i₁, i₂}
    rw [← Finset.sum_sdiff (Finset.subset_univ T₃),
        ← Finset.sum_sdiff (s₁ := T₃) (Finset.subset_univ T₃)]
    have hout_eq : ∑ j ∈ Finset.univ \ T₃,
        ((if W' j 0 = v then 1 else 0) + (if W' j 4 = v then 1 else 0)) =
        ∑ j ∈ Finset.univ \ T₃,
        ((if W j 0 = v then 1 else 0) + (if W j 4 = v then 1 else 0)) := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hnot : j ≠ p ∧ j ≠ i₁ ∧ j ≠ i₂ := by
        have := (Finset.mem_sdiff.mp hj).2
        simpa only [T₃, Finset.mem_insert, Finset.mem_singleton, not_or] using this
      rw [hW'_other j hnot.1 hnot.2.1 hnot.2.2]
    rw [hout_eq]
    congr 1
    have hsum3 : ∀ U : V → Fin 5 → V,
        ∑ j ∈ T₃, ((if U j 0 = v then 1 else 0) + (if U j 4 = v then 1 else 0)) =
          ((if U p 0 = v then 1 else 0) + (if U p 4 = v then 1 else 0)) +
          ((if U i₁ 0 = v then 1 else 0) + (if U i₁ 4 = v then 1 else 0)) +
          ((if U i₂ 0 = v then 1 else 0) + (if U i₂ 4 = v then 1 else 0)) := by
      intro U
      dsimp [T₃]
      rw [Finset.sum_insert (by simp [hp_ne1, hp_ne2]),
          Finset.sum_insert (by simp [hne12]),
          Finset.sum_singleton]
      omega
    have hor_ends : ∀ (j : V) (Y : Fin 5 → V), OrientOf W j Y →
        (if W j 0 = v then 1 else 0) + (if W j 4 = v then 1 else 0) =
        (if Y 0 = v then 1 else 0) + (if Y 4 = v then 1 else 0) := by
      intro j Y hY
      rcases hY with rfl | rfl
      · rfl
      · change (if W j 0 = v then 1 else 0) + (if W j 4 = v then 1 else 0) =
            (if W j 4 = v then 1 else 0) + (if W j 0 = v then 1 else 0)
        exact Nat.add_comm _ _
    rw [hsum3 W', hsum3 W, hW'_p, hW'_i1, hW'_i2,
        hor_ends p P hP_or, hor_ends i₁ X₁ hX₁, hor_ends i₂ X₂ hX₂]
    have hX2_4_b : X₂ 4 = b := hX2_4
    change ((if b = v then 1 else 0) + (if e₃ = v then 1 else 0)) +
        ((if a₃ = v then 1 else 0) + (if a_k = v then 1 else 0)) +
        ((if a_l = v then 1 else 0) + (if e₁ = v then 1 else 0)) =
      ((if a₃ = v then 1 else 0) + (if e₃ = v then 1 else 0)) +
        ((if a₁ = v then 1 else 0) + (if e₁ = v then 1 else 0)) +
        ((if a₂ = v then 1 else 0) + (if X₂ 4 = v then 1 else 0))
    rw [hX2_4_b]
    rcases ha_perm with ⟨hak, hal⟩ | ⟨hak, hal⟩ <;> rw [hak, hal] <;> omega
  -- Verify `hang_pos` of `W'`
  have hhang_W' : ∀ v : V, ∃ q : V × Bool, (if q.2 then W' q.1 3 else W' q.1 1) = v := by
    intro v
    by_cases hvb : v = b
    · subst hvb; exact ⟨(i₂, false), by dsimp; rw [hW'_i2]; rfl⟩
    · by_cases hvd : v = d
      · subst hvd; exact ⟨(i₂, true), by dsimp; rw [hW'_i2]; rfl⟩
      · by_cases hvc : v = c_sel
        · subst hvc; exact ⟨(p, false), by dsimp; rw [hW'_p]; rfl⟩
        · obtain ⟨⟨q, side⟩, hqs⟩ := hW.hang_pos v
          by_cases hqp : q = p
          · rw [hqp] at hqs
            have hvp : W p 1 = v ∨ W p 3 = v := by cases side <;> [exact Or.inl hqs; exact Or.inr hqs]
            have hvd3 : v = d₃ := by
              rcases hP_or with h1 | h2
              · rcases hvp with g | g
                · exact (hvc (g.symm.trans (by rw [← h1]; exact hP1_eq))).elim
                · rw [← g, ← h1]
              · rcases hvp with g | g
                · have hv : d₃ = v := by change P 3 = v; rw [h2]; exact g
                  exact hv.symm
                · exact (hvc (g.symm.trans (by rw [← hP1_eq, h2]; rfl))).elim
            subst hvd3
            exact ⟨(p, true), by dsimp; rw [hW'_p]; rfl⟩
          · have hq_not1 : q ≠ i₁ := by
              intro hq1
              rw [hq1] at hqs
              rcases hX₁ with h1 | h2 <;> cases side <;> dsimp at hqs
              · exact hvb (hqs.symm.trans (by rw [← h1]; exact hX1_1))
              · exact hvd (hqs.symm.trans (by rw [← h1]; exact hX1_3))
              · have hv : X₁ 3 = v := by rw [h2]; exact hqs
                exact hvd (hv.symm.trans hX1_3)
              · have hv : X₁ 1 = v := by rw [h2]; exact hqs
                exact hvb (hv.symm.trans hX1_1)
            have hq_not2 : q ≠ i₂ := by
              intro hq2
              rw [hq2] at hqs
              rcases hX₂ with h1 | h2 <;> cases side <;> dsimp at hqs
              · have hv : b = v := by change X₂ 1 = v; rw [h1]; exact hqs
                exact hvb hv.symm
              · have hv : d = v := by change X₂ 3 = v; rw [h1]; exact hqs
                exact hvd hv.symm
              · have hv : d = v := by change X₂ 3 = v; rw [h2]; exact hqs
                exact hvd hv.symm
              · have hv : b = v := by change X₂ 1 = v; rw [h2]; exact hqs
                exact hvb hv.symm
            exact ⟨(q, side), by dsimp; rw [hW'_other q hqp hq_not1 hq_not2]; exact hqs⟩
  -- Key Lifting Lemma: EVERY `IsExcPair W' q₁ q₂ Q₁' Q₂'` in `W'` has `q₁, q₂ ∉ {i₁, i₂}`
  -- AND lifts to an `IsExcPair W q₁ q₂ Q₁ Q₂` in `W` with identical middle/center vertices!
  have hlift_exc : ∀ {q₁ q₂ : V} {Q₁' Q₂' : Fin 5 → V},
      IsExcPair W' q₁ q₂ Q₁' Q₂' →
      q₁ ≠ i₁ ∧ q₁ ≠ i₂ ∧ q₂ ≠ i₁ ∧ q₂ ≠ i₂ ∧
      ∃ Q₁ Q₂ : Fin 5 → V, IsExcPair W q₁ q₂ Q₁ Q₂ ∧
        Q₁ 1 = Q₁' 1 ∧ Q₁ 2 = Q₁' 2 ∧ Q₁ 3 = Q₁' 3 ∧
        Q₂ 1 = Q₂' 1 ∧ Q₂ 2 = Q₂' 2 ∧ Q₂ 3 = Q₂' 3 := by
    intro q₁ q₂ Q₁' Q₂' ⟨hq12, hQ₁', hQ₂', hQ2_4, hQ1_1, hQ1_3⟩
    have hq2_not_inj : ¬ Function.Injective (W' q₂) := by
      rw [← orientOf_inj_walk hQ₂']
      intro hinj; exact absurd (@hinj 1 4 hQ2_4.symm) (by decide)
    have hq2_ne1 : q₂ ≠ i₁ := fun h => hq2_not_inj (by rw [h, hW'_i1]; exact hinj_T1')
    have hq2_ne2 : q₂ ≠ i₂ := fun h => hq2_not_inj (by rw [h, hW'_i2]; exact hinj_T2')
    have hW'_step_uniq : ∀ {k₁ k₂ : V} {Y₁ Y₂ : Fin 5 → V} {u₁ u₂ : Fin 4},
        OrientOf W' k₁ Y₁ → OrientOf W' k₂ Y₂ →
        s(Y₁ u₁.castSucc, Y₁ u₁.succ) = s(Y₂ u₂.castSucc, Y₂ u₂.succ) → k₁ = k₂ := by
      intro k₁ k₂ Y₁ Y₂ u₁ u₂ hY₁ hY₂ heq_s
      have hadj_e : s(W' k₁ (stepIdx W' k₁ Y₁ u₁).castSucc, W' k₁ (stepIdx W' k₁ Y₁ u₁).succ) ∈ G.edgeSet :=
        hadj_W' k₁ _
      obtain ⟨_, _, huniq⟩ := hpart_W' _ hadj_e
      have e1 := stepIdx_edge_eq hY₁ u₁
      have e2 := (stepIdx_edge_eq hY₂ u₂).trans heq_s.symm
      exact congrArg Prod.fst ((huniq (k₁, _) rfl).trans (huniq (k₂, _) (e2.trans e1.symm)).symm)
    have hq1_ne2 : q₁ ≠ i₂ := by
      intro hq1_eq2
      rw [hq1_eq2] at hQ₁'
      have hpiv : s(Q₂' (3 : Fin 4).castSucc, Q₂' (3 : Fin 4).succ) =
          s(T₁' (2 : Fin 4).castSucc, T₁' (2 : Fin 4).succ) := by
        change s(Q₂' 3, Q₂' 4) = s(d, b)
        rw [hQ2_4, ← hQ1_1, ← hQ1_3]
        rcases hQ₁' with rfl | rfl <;> rw [hW'_i2]
        · rfl
        · exact Sym2.eq_swap
      exact hq2_ne1 (hW'_step_uniq hQ₂' (Or.inl hW'_i1.symm) hpiv)
    have hq1_ne1 : q₁ ≠ i₁ := by
      intro hq1_eq1
      rw [hq1_eq1] at hQ₁'
      have hpiv : s(Q₂' (3 : Fin 4).castSucc, Q₂' (3 : Fin 4).succ) =
          s(P' (0 : Fin 4).castSucc, P' (0 : Fin 4).succ) := by
        change s(Q₂' 3, Q₂' 4) = s(b, c_sel)
        rw [hQ2_4, ← hQ1_1, ← hQ1_3]
        rcases hQ₁' with rfl | rfl <;> rw [hW'_i1]
        · rfl
        · exact Sym2.eq_swap
      have hq2_eq_p : q₂ = p := hW'_step_uniq hQ₂' (Or.inl hW'_p.symm) hpiv
      subst hq2_eq_p
      -- Now `Q₂' ∈ {P', revWalk P'}` and `Q₁' ∈ {T₁', revWalk T₁'}` forces `b ∈ {P' 1, P' 3} = {c_sel, d₃}`!
      have hb_in_13 : Q₁' 1 = b ∨ Q₁' 3 = b := by
        rcases hQ₁' with rfl | rfl <;> rw [hW'_i1]
        · exact Or.inr rfl
        · exact Or.inl rfl
      have hb_in_Q2 : Q₂' 1 = b ∨ Q₂' 3 = b := by
        rw [← hQ1_1, ← hQ1_3]; exact hb_in_13
      have hb_in_P : P 1 = b ∨ P 3 = b := by
        rcases hQ₂' with rfl | rfl <;> rw [hW'_p] at hb_in_Q2
        · rcases hb_in_Q2 with h | h
          · exact Or.inl (hP1_eq.trans h)
          · exact Or.inr h
        · rcases hb_in_Q2 with h | h
          · exact Or.inr h
          · exact Or.inl (hP1_eq.trans h)
      rcases hb_in_P with h | h
      · exact hP_no_b 1 h
      · exact hP_no_b 3 h
    refine ⟨hq1_ne1, hq1_ne2, hq2_ne1, hq2_ne2, ?_⟩
    -- Lift `Q₁'` to `Q₁` (`OrientOf W q₁ Q₁`) with `(Q₁ 1, Q₁ 2, Q₁ 3) = (Q₁' 1, Q₁' 2, Q₁' 3)`
    have hlift1 : ∃ Q₁ : Fin 5 → V, OrientOf W q₁ Q₁ ∧
        Q₁ 1 = Q₁' 1 ∧ Q₁ 2 = Q₁' 2 ∧ Q₁ 3 = Q₁' 3 := by
      by_cases hq1_p : q₁ = p
      · rw [hq1_p] at hQ₁' ⊢
        rcases hQ₁' with rfl | rfl <;> rw [hW'_p]
        · refine ⟨P, hP_or, hP1_eq, rfl, rfl⟩
        · refine ⟨revWalk P, ?_, rfl, rfl, hP1_eq⟩
          rcases hP_or with h | h
          · exact Or.inr (by rw [h])
          · exact Or.inl (by rw [h, revWalk_revWalk])
      · dsimp only [OrientOf] at hQ₁'
        rw [hW'_other q₁ hq1_p hq1_ne1 hq1_ne2] at hQ₁'
        exact ⟨Q₁', hQ₁', rfl, rfl, rfl⟩
    -- Lift `Q₂'` to `Q₂` (`OrientOf W q₂ Q₂`) with `Q₂ 4 = Q₂ 1` and `(Q₂ 1, Q₂ 2, Q₂ 3) = (Q₂' 1, Q₂' 2, Q₂' 3)`
    have hlift2 : ∃ Q₂ : Fin 5 → V, OrientOf W q₂ Q₂ ∧ Q₂ 4 = Q₂ 1 ∧
        Q₂ 1 = Q₂' 1 ∧ Q₂ 2 = Q₂' 2 ∧ Q₂ 3 = Q₂' 3 := by
      by_cases hq2_p : q₂ = p
      · rw [hq2_p] at hQ₂' ⊢
        rcases hQ₂' with rfl | rfl
        · rw [hW'_p] at hQ2_4 ⊢
          exact ⟨P, hP_or, hQ2_4.trans hP1_eq.symm, hP1_eq, rfl, rfl⟩
        · rw [hW'_p] at hQ2_4
          exact (hP_no_b 3 hQ2_4.symm).elim
      · dsimp only [OrientOf] at hQ₂'
        rw [hW'_other q₂ hq2_p hq2_ne1 hq2_ne2] at hQ₂'
        exact ⟨Q₂', hQ₂', hQ2_4, rfl, rfl, rfl⟩
    obtain ⟨Q₁, hQ₁_or, e11, e12, e13⟩ := hlift1
    obtain ⟨Q₂, hQ₂_or, hQ2_4_W, e21, e22, e23⟩ := hlift2
    exact ⟨Q₁, Q₂, ⟨hq12, hQ₁_or, hQ₂_or, hQ2_4_W,
                    e11.trans (hQ1_1.trans e21.symm), e13.trans (hQ1_3.trans e23.symm)⟩,
           e11, e12, e13, e21, e22, e23⟩
  -- Now prove `tri_in_exc` and `center_end_of_hang` of `W'`!
  have htri_W' : ∀ q : V, ¬ Function.Injective (W' q) → ∃ q₁ Q₁' Q₂', IsExcPair W' q₁ q Q₁' Q₂' := by
    intro q hq_not
    have hq_ne1 : q ≠ i₁ := fun h => hq_not (by rw [h, hW'_i1]; exact hinj_T1')
    have hq_ne2 : q ≠ i₂ := fun h => hq_not (by rw [h, hW'_i2]; exact hinj_T2')
    by_cases hqp : q = p
    · rw [hqp] at hq_not ⊢
      -- `P'` has a triangle, so `W p` was NOT injective, and `P 4 = P 1 = c_sel`!
      have hWp_not : ¬ Function.Injective (W p) := fun h => hq_not (by rw [hW'_p]; exact hP'_inj_of_P h)
      obtain ⟨q₁, Q₁, Q₂, hExc_p⟩ := hW.tri_in_exc p hWp_not
      have ⟨hq1_ne_p, hQ₁_or, hQ₂_or, hQ2_4_p, hQ1_1_p, hQ1_3_p⟩ := hExc_p
      -- Note `q₁ ∉ {i₁, i₂}`!
      -- `q₁ ≠ i₂` because `W q₁` is injective while `W i₂` is not;
      -- `q₁ ≠ i₁` because `excPair_unique_right` on `i₁` forces `p = i₂`, impossible!
      have hq1_inj := (excPair_props hW hExc_p).2.1
      have hq1_ne2 : q₁ ≠ i₂ := fun h => hi₂_not_inj (h ▸ hq1_inj)
      have hq1_ne1 : q₁ ≠ i₁ := fun h =>
        hp_ne2 (excPair_unique_right hW ⟨hne12, hX₁, hX₂, hX2_4, hX1_1, hX1_3⟩ (h ▸ hExc_p)).symm
      -- Moreover `Q₂` must equal `P` (not `revWalk P`), because `P'` is non-injective with `b ∉ V(P)`!
      have hP'_41 : e₃ = c_sel := by
        by_contra hne_ec
        apply hq_not
        rw [hW'_p]; dsimp [P']; rw [mkWalk5_injective_iff]
        exact ⟨by rw [← hP1_eq]; exact (hP_no_b 1).symm, (hP_no_b 2).symm, (hP_no_b 3).symm, (hP_no_b 4).symm,
               by rw [← hP1_eq]; exact hbP.2.1, by rw [← hP1_eq]; exact hbP.2.2.2.2.2.1, Ne.symm hne_ec,
               hbP.2.2.1, hbP.2.2.2.2.2.2.1, hbP.2.2.2.1⟩
      have hP_41 : P 4 = P 1 := hP'_41.trans hP1_eq.symm
      have hQ₂_eq_P : Q₂ = P := by
        have hrel : Q₂ = P ∨ Q₂ = revWalk P := by
          rcases hP_or with h1 | h2 <;> rcases hQ₂_or with g1 | g2
          · exact Or.inl (g1.trans h1.symm)
          · exact Or.inr (g2.trans (by rw [h1]))
          · exact Or.inr (g1.trans (by rw [h2, revWalk_revWalk]))
          · exact Or.inl (g2.trans (by rw [h2]))
        rcases hrel with h | h
        · exact h
        · exfalso
          rw [h] at hQ2_4_p
          exact hbP.2.2.2.2.2.2.2.2 ⟨hQ2_4_p, hP_41⟩
      subst hQ₂_eq_P
      refine ⟨q₁, Q₁, P', hq1_ne_p, ?_, Or.inl hW'_p.symm, hP'_41, hQ1_1_p.trans hP1_eq, hQ1_3_p⟩
      dsimp only [OrientOf]; rw [hW'_other q₁ hq1_ne_p hq1_ne1 hq1_ne2]; exact hQ₁_or
    · -- `q ∉ {p, i₁, i₂}`: `W' q = W q`
      rw [hW'_other q hqp hq_ne1 hq_ne2] at hq_not
      obtain ⟨q₁, Q₁, Q₂, hExc_q⟩ := hW.tri_in_exc q hq_not
      have ⟨hq1_ne_q, hQ₁_or, hQ₂_or, hQ2_4_q, hQ1_1_q, hQ1_3_q⟩ := hExc_q
      have hq1_inj := (excPair_props hW hExc_q).2.1
      have hq1_ne2 : q₁ ≠ i₂ := fun h => hi₂_not_inj (h ▸ hq1_inj)
      have hq1_ne1 : q₁ ≠ i₁ := fun h =>
        hq_ne2 (excPair_unique_right hW ⟨hne12, hX₁, hX₂, hX2_4, hX1_1, hX1_3⟩ (h ▸ hExc_q)).symm
      have hQ₂'_or : OrientOf W' q Q₂ := by
        dsimp only [OrientOf]; rw [hW'_other q hqp hq_ne1 hq_ne2]; exact hQ₂_or
      by_cases hq1_p : q₁ = p
      · rw [hq1_p] at hq1_ne_q hQ₁_or
        have hrel : Q₁ = P ∨ Q₁ = revWalk P := by
          rcases hP_or with h1 | h2 <;> rcases hQ₁_or with g1 | g2
          · exact Or.inl (g1.trans h1.symm)
          · exact Or.inr (g2.trans (by rw [h1]))
          · exact Or.inr (g1.trans (by rw [h2, revWalk_revWalk]))
          · exact Or.inl (g2.trans (by rw [h2]))
        rcases hrel with rfl | rfl
        · exact ⟨p, P', Q₂, hq1_ne_q, Or.inl hW'_p.symm, hQ₂'_or, hQ2_4_q,
                 hP1_eq.symm.trans hQ1_1_q, hQ1_3_q⟩
        · exact ⟨p, revWalk P', Q₂, hq1_ne_q, Or.inr (by rw [hW'_p]), hQ₂'_or, hQ2_4_q,
                 hQ1_1_q, hP1_eq.symm.trans hQ1_3_q⟩
      · refine ⟨q₁, Q₁, Q₂, hq1_ne_q, ?_, hQ₂'_or, hQ2_4_q, hQ1_1_q, hQ1_3_q⟩
        dsimp only [OrientOf]; rw [hW'_other q₁ hq1_p hq1_ne1 hq1_ne2]; exact hQ₁_or
  have hcenter_W' : ∀ q₁ q₂ Q₁' Q₂', IsExcPair W' q₁ q₂ Q₁' Q₂' →
      ∀ j : V, (W' j 1 = Q₁' 2 ∨ W' j 3 = Q₁' 2 ∨ W' j 1 = Q₂' 2 ∨ W' j 3 = Q₂' 2) →
        (∃ s : Fin 5, W' j s = Q₂' 1) → (W' j 0 = Q₂' 1 ∨ W' j 4 = Q₂' 1) := by
    intro q₁ q₂ Q₁' Q₂' hExc' j hj_hang ⟨s, hjs⟩
    obtain ⟨hq1_ne1, hq1_ne2, hq2_ne1, hq2_ne2, Q₁, Q₂, hExc_W,
            e11, e12, e13, e21, e22, e23⟩ := hlift_exc hExc'
    let z := Q₂' 1
    have hz_eq : Q₂ 1 = z := e21
    -- By 8-regularity, since `{q₁, q₂} ∩ {i₁, i₂} = ∅`, `z ≠ b` AND `z ≠ d`!
    obtain ⟨hz_ne_b, hz_ne_d⟩ := excPair_disjoint_center_ne hW hG_reg
      ⟨hne12, hX₁, hX₂, hX2_4, hX1_1, hX1_3⟩ hExc_W ⟨hq1_ne1, hq1_ne2⟩ ⟨hq2_ne1, hq2_ne2⟩
    rw [hz_eq] at hz_ne_b hz_ne_d
    -- Helper: edge `s(z, c)` (`c ∈ {Q₁' 2, Q₂' 2}`) lies in `W' q_m` for some `q_m ∈ {q₁, q₂}`
    -- with `Q_m' 2 = c` (and `z ≠ c` because `G` is loopless!)
    have hzc_edge : ∀ c : V, (c = Q₁' 2 ∨ c = Q₂' 2) →
        z ≠ c ∧ ∃ qm : V, (qm = q₁ ∨ qm = q₂) ∧
          (qm = p → P 2 = c) ∧
          ∃ tm : Fin 4, f' (qm, tm) = s(z, c) := by
      rintro c (rfl | rfl)
      · have hz_ne : z ≠ Q₁' 2 := by
          rw [← hz_eq, ← e12, ← hExc_W.2.2.2.2.1]
          exact G.ne_of_adj (walk_adj_step hW hExc_W.2.1 1)
        refine ⟨hz_ne, q₁, Or.inl rfl, fun hqp => ?_, stepIdx W' q₁ Q₁' 1, ?_⟩
        · rcases hExc'.2.1 with h | h <;> rw [h, hqp, hW'_p] <;> rfl
        · dsimp [f']; rw [stepIdx_edge_eq hExc'.2.1 1]; change s(Q₁' 1, Q₁' 2) = _; rw [hExc'.2.2.2.2.1]
      · have hz_ne : z ≠ Q₂' 2 := by
          rw [← hz_eq, ← e22]
          exact G.ne_of_adj (walk_adj_step hW hExc_W.2.2.1 1)
        refine ⟨hz_ne, q₂, Or.inr rfl, fun hqp => ?_, stepIdx W' q₂ Q₂' 1, ?_⟩
        · rcases hExc'.2.2.1 with h | h <;> rw [h, hqp, hW'_p] <;> rfl
        · dsimp [f']; rw [stepIdx_edge_eq hExc'.2.2.1 1]; rfl
    have hno_dup_f' : ∀ {k₁ k₂ : V} {t₁ t₂ : Fin 4}, k₁ ≠ k₂ → f' (k₁, t₁) = f' (k₂, t₂) → False := by
      intro k₁ k₂ t₁ t₂ hne heq_f
      obtain ⟨_, _, huniq⟩ := hpart_W' (f' (k₁, t₁)) (hadj_W' k₁ t₁)
      exact hne (congrArg Prod.fst ((huniq (k₁, t₁) rfl).trans (huniq (k₂, t₂) heq_f.symm).symm))
    -- Extract which connection vertex `c ∈ {Q₁' 2, Q₂' 2}` `W' j` hangs at
    have hc_hang : ∃ c : V, (c = Q₁' 2 ∨ c = Q₂' 2) ∧ (W' j 1 = c ∨ W' j 3 = c) := by
      rcases hj_hang with h | h | h | h
      · exact ⟨Q₁' 2, Or.inl rfl, Or.inl h⟩
      · exact ⟨Q₁' 2, Or.inl rfl, Or.inr h⟩
      · exact ⟨Q₂' 2, Or.inr rfl, Or.inl h⟩
      · exact ⟨Q₂' 2, Or.inr rfl, Or.inr h⟩
    obtain ⟨c, hc_conn, hj_c⟩ := hc_hang
    obtain ⟨hz_ne_c, qm, hqm_12, hqm_P2, tm, htm_zc⟩ := hzc_edge c hc_conn
    have hqm_ne12 : qm ≠ i₁ ∧ qm ≠ i₂ := by
      rcases hqm_12 with rfl | rfl
      · exact ⟨hq1_ne1, hq1_ne2⟩
      · exact ⟨hq2_ne1, hq2_ne2⟩
    -- Split `j` into `p`, `i₁`, `i₂`, or outside `{p, i₁, i₂}`!
    by_cases hjp : j = p
    · rw [hjp, hW'_p] at hj_c hjs ⊢
      -- `c ∈ {c_sel, d₃} = {P 1, P 3}`, so `W p` hangs at `c` in `W`!
      have hWp_hang : W p 1 = Q₁ 2 ∨ W p 3 = Q₁ 2 ∨ W p 1 = Q₂ 2 ∨ W p 3 = Q₂ 2 := by
        have hWp_c : W p 1 = c ∨ W p 3 = c := by
          rcases hP_or with h1 | h2 <;> rcases hj_c with g | g
          · left; rw [← h1, hP1_eq]; exact g
          · right; rw [← h1]; exact g
          · right; change revWalk (W p) 1 = c; rw [← h2, hP1_eq]; exact g
          · left; change revWalk (W p) 3 = c; rw [← h2]; exact g
        rcases hc_conn with rfl | rfl <;> [rw [← e12] at hWp_c; rw [← e22] at hWp_c]
        · exact hWp_c.elim Or.inl (fun h => Or.inr (Or.inl h))
        · exact hWp_c.elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr (Or.inr h)))
      -- Since `P' s = z` and `z ≠ b = P' 0`, `s ∈ {1, 2, 3, 4}`, so `z ∈ V(P) = V(W p)`!
      have hz_in_P : ∃ t : Fin 5, P t = z ∧ t ≠ 0 := by
        fin_cases s
        · exact (hz_ne_b hjs.symm).elim
        · exact ⟨1, hP1_eq.trans hjs, by decide⟩
        · exact ⟨2, hjs, by decide⟩
        · exact ⟨3, hjs, by decide⟩
        · exact ⟨4, hjs, by decide⟩
      obtain ⟨tP, htP_eq, htP_ne0⟩ := hz_in_P
      have hz_in_Wp : ∃ u : Fin 5, W p u = z := by
        rcases hP_or with h1 | h2
        · exact ⟨tP, by rw [← h1]; exact htP_eq⟩
        · exact ⟨Fin.rev tP, by change revWalk (W p) tP = z; rw [← h2]; exact htP_eq⟩
      have hend_Wp : W p 0 = z ∨ W p 4 = z := by
        rw [← hz_eq]
        exact hW.center_end_of_hang q₁ q₂ Q₁ Q₂ hExc_W p hWp_hang (hz_eq.symm ▸ hz_in_Wp)
      have hend_P : a₃ = z ∨ e₃ = z := by
        rcases hP_or with h1 | h2 <;> rcases hend_Wp with g | g
        · left; dsimp [a₃]; rw [h1]; exact g
        · right; dsimp [e₃]; rw [h1]; exact g
        · right; dsimp [e₃]; rw [h2]; exact g
        · left; dsimp [a₃]; rw [h2]; exact g
      rcases hend_P with ha3_z | he3_z
      · -- If `a₃ = z`, since `P tP = z` (`tP ≠ 0`) and `a₃ ≠ c_sel`, `a₃ ≠ c₃`: either `e₃ = z` (done!) or `d₃ = z`!
        by_cases he3_z' : e₃ = z
        · exact Or.inr he3_z'
        · have hd3_z : d₃ = z := by
            fin_cases tP
            · exact (htP_ne0 rfl).elim
            · exact (hbP.1 (ha3_z.trans htP_eq.symm)).elim
            · exact (hbP.2.2.2.2.1 (ha3_z.trans htP_eq.symm)).elim
            · exact htP_eq
            · exact (he3_z' htP_eq).elim
          have hc_eq_sel : c = c_sel := by
            rcases hj_c with g | g
            · exact g.symm
            · exact (hz_ne_c (hd3_z.symm.trans g)).elim
          -- Now `f' (i₁, 0) = s(a₃, c_sel) = s(z, c) = f' (qm, tm)` with `i₁ ≠ qm`, contradiction!
          have hf1 : f' (i₁, 0) = s(z, c) := by
            dsimp [f', T₁']; rw [hW'_i1]; change s(a₃, c_sel) = s(z, c); rw [ha3_z, hc_eq_sel]
          exact (hno_dup_f' hqm_ne12.1.symm (hf1.trans htm_zc.symm)).elim
      · exact Or.inr he3_z
    · by_cases hj1 : j = i₁
      · rw [hj1, hW'_i1] at hj_c hjs ⊢
        -- `T₁' = [a₃, c_sel, d, b, a_k]`, `z ≠ b`, `z ≠ d`
        fin_cases s
        · exact Or.inl hjs
        · -- `T₁' 1 = c_sel = z`: then `c ≠ z = c_sel`, so `c = b`!
          have hcsel_z : c_sel = z := hjs
          have hc_eq_b : c = b := by
            rcases hj_c with g | g
            · exact (hz_ne_c (hcsel_z.symm.trans g)).elim
            · exact g.symm
          -- Then `qm ≠ p` (else `P 2 = c = b`, impossible!), and `f' (p, 0) = s(b, c_sel) = s(z, c)`!
          have hqm_ne_p : qm ≠ p := fun hqp => hP_no_b 2 ((hqm_P2 hqp).trans hc_eq_b)
          have hfp : f' (p, 0) = s(z, c) := by
            dsimp [f', P']; rw [hW'_p]; change s(b, c_sel) = s(z, c); rw [hcsel_z, hc_eq_b, Sym2.eq_swap]
          exact (hno_dup_f' hqm_ne_p.symm (hfp.trans htm_zc.symm)).elim
        · exact (hz_ne_d hjs.symm).elim
        · exact (hz_ne_b hjs.symm).elim
        · exact Or.inr hjs
      · by_cases hj2 : j = i₂
        · rw [hj2, hW'_i2] at hj_c hjs ⊢
          -- `T₂' = [a_l, b, c_oth, d, e₁]`, `c ∈ {b, d}`, `z ≠ b`, `z ≠ d`
          fin_cases s
          · exact Or.inl hjs
          · exact (hz_ne_b hjs.symm).elim
          · -- `T₂' 2 = c_oth = z`: since `c ∈ {b, d}`, `s(z, c)` is step 1 or 2 of `T₂'` (`i₂ ≠ qm`)!
            have hcoth_z : c_oth = z := hjs
            rcases hj_c with hb_c | hd_c
            · have hb_eq : b = c := hb_c
              have hf2 : f' (i₂, 1) = s(z, c) := by
                dsimp [f', T₂']; rw [hW'_i2]; change s(b, c_oth) = s(z, c); rw [hcoth_z, hb_eq, Sym2.eq_swap]
              exact (hno_dup_f' hqm_ne12.2.symm (hf2.trans htm_zc.symm)).elim
            · have hd_eq : d = c := hd_c
              have hf2 : f' (i₂, 2) = s(z, c) := by
                dsimp [f', T₂']; rw [hW'_i2]; change s(c_oth, d) = s(z, c); rw [hcoth_z, hd_eq]
              exact (hno_dup_f' hqm_ne12.2.symm (hf2.trans htm_zc.symm)).elim
          · exact (hz_ne_d hjs.symm).elim
          · exact Or.inr hjs
        · -- `j ∉ {p, i₁, i₂}`: `W' j = W j`, reduce directly to `hW.center_end_of_hang`!
          rw [hW'_other j hjp hj1 hj2] at hj_hang hjs ⊢
          rw [← e12, ← e22] at hj_hang
          rw [← e21] at hjs ⊢
          exact hW.center_end_of_hang q₁ q₂ Q₁ Q₂ hExc_W j hj_hang ⟨s, hjs⟩
  exact ⟨W', ⟨hadj_W', hpart_W', hno4_W', hbal_W', hhang_W', htri_W', hcenter_W'⟩, hpath_lt⟩

/- ### Section 4C: Unconditional `P5` Decomposition and `OMA.solution` -/

theorem exists_P5_walkDecomp {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG_reg : ∀ v : V, G.degree v = 8) :
    ∃ W : V → Fin 5 → V,
      IsCompleteDecomp G W ∧ ∀ i : V, Function.Injective (W i) := by
  have hrec : ∀ k : ℕ, ∀ W : V → Fin 5 → V,
      IsCompleteDecomp G W →
      Fintype.card V - (Finset.univ.filter (fun i : V => Function.Injective (W i))).card ≤ k →
      ∃ W' : V → Fin 5 → V, IsCompleteDecomp G W' ∧ ∀ i : V, Function.Injective (W' i) := by
    intro k
    induction k with
    | zero =>
      intro W hW hle
      have hle_u : (Finset.univ.filter (fun i : V => Function.Injective (W i))).card ≤ Fintype.card V :=
        Finset.card_le_univ _
      have heq : (Finset.univ.filter (fun i : V => Function.Injective (W i))).card = Fintype.card V := by omega
      have huniv := Finset.eq_univ_of_card _ heq
      refine ⟨W, hW, fun i => ?_⟩
      have hm : i ∈ Finset.univ.filter (fun j : V => Function.Injective (W j)) := by
        rw [huniv]; exact Finset.mem_univ _
      exact (Finset.mem_filter.mp hm).2
    | succ k ih =>
      intro W hW hle
      by_cases hall : ∀ i : V, Function.Injective (W i)
      · exact ⟨W, hW, hall⟩
      · obtain ⟨i₂, hi₂⟩ := not_forall.mp hall
        obtain ⟨W₁, hW₁, hlt⟩ := improve_completeDecomp hG_reg hW hi₂
        have hle₁ : (Finset.univ.filter (fun i : V => Function.Injective (W₁ i))).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        exact ih W₁ hW₁ (by omega)
  obtain ⟨W₀, hW₀⟩ := exists_completeDecomp G hG_reg
  exact hrec (Fintype.card V) W₀ hW₀ (Nat.sub_le _ _)

theorem hasTDecomposition_P5_of_eight_regular {V : Type} [Finite V]
    (G : SimpleGraph V) (hreg : ∀ v, (G.neighborSet v).ncard = 8) :
    HasTDecomposition P5 G := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hdeg : ∀ v : V, G.degree v = 8 := by
    intro v
    have h := hreg v
    rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset,
        SimpleGraph.card_neighborFinset_eq_degree] at h
    exact h
  obtain ⟨W, hW, hall_inj⟩ := exists_P5_walkDecomp G hdeg
  let k := Fintype.card V
  let eV : Fin k ≃ V := (Fintype.equivFin V).symm
  let φ : Fin k → (P5 →g G) := fun idx =>
    { toFun := W (eV idx)
      map_rel' := by
        intro a b hab
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hW.adj_step (eV idx) 0
        · exact (hW.adj_step (eV idx) 0).symm
        · exact hW.adj_step (eV idx) 1
        · exact (hW.adj_step (eV idx) 1).symm
        · exact hW.adj_step (eV idx) 2
        · exact (hW.adj_step (eV idx) 2).symm
        · exact hW.adj_step (eV idx) 3
        · exact (hW.adj_step (eV idx) 3).symm }
  have hstep_to_edge : ∀ s : Fin 4,
      s(s.castSucc, s.succ) ∈ P5.edgeSet ∧
      ∀ idx : Fin k, Sym2.map ⇑(φ idx) s(s.castSucc, s.succ) =
        s(W (eV idx) s.castSucc, W (eV idx) s.succ) := by
    intro s
    refine ⟨?_, fun _ => rfl⟩
    rw [P5_edgeSet_iff]
    fin_cases s <;> simp
  have hedge_to_step : ∀ f ∈ P5.edgeSet, ∃! s : Fin 4, s(s.castSucc, s.succ) = f := by
    intro f hf
    rw [P5_edgeSet_iff] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · refine ⟨0, rfl, fun s hs => ?_⟩
      fin_cases s <;> [rfl; (revert hs; decide); (revert hs; decide); (revert hs; decide)]
    · refine ⟨1, rfl, fun s hs => ?_⟩
      fin_cases s <;> [(revert hs; decide); rfl; (revert hs; decide); (revert hs; decide)]
    · refine ⟨2, rfl, fun s hs => ?_⟩
      fin_cases s <;> [(revert hs; decide); (revert hs; decide); rfl; (revert hs; decide)]
    · refine ⟨3, rfl, fun s hs => ?_⟩
      fin_cases s <;> [(revert hs; decide); (revert hs; decide); (revert hs; decide); rfl]
  refine ⟨k, φ, fun idx => hall_inj (eV idx), fun ed hed => ?_⟩
  obtain ⟨⟨v₀, s₀⟩, hvs₀_eq, hvs₀_uniq⟩ := hW.edge_partition ed hed
  refine ⟨(eV.symm v₀, s(s₀.castSucc, s₀.succ)), ⟨(hstep_to_edge s₀).1, ?_⟩, ?_⟩
  · rw [(hstep_to_edge s₀).2]
    change s(W (eV (eV.symm v₀)) s₀.castSucc, W (eV (eV.symm v₀)) s₀.succ) = ed
    rw [eV.apply_symm_apply]
    exact hvs₀_eq
  · rintro ⟨idx, f⟩ ⟨hf_mem, hf_map⟩
    obtain ⟨s, rfl, _⟩ := hedge_to_step f hf_mem
    rw [(hstep_to_edge s).2] at hf_map
    have heq_vs : (eV idx, s) = (v₀, s₀) := hvs₀_uniq (eV idx, s) hf_map
    have heV_eq : eV idx = v₀ := congrArg Prod.fst heq_vs
    have hidx : idx = eV.symm v₀ := by
      rw [← heV_eq, eV.symm_apply_apply]
    have hs : s = s₀ := congrArg Prod.snd heq_vs
    rw [hidx, hs]

end

end GrahamHaggkvistM4

theorem OMA.solution : OMA.R_graham_haggkvist_conjecture_R1_H2_R2.H1 := by
  intro T hT hns V _ G _ _ hreg
  rcases GrahamHaggkvistM4.non_star_tree_fin5_iso T hT hns with ⟨⟨eF⟩⟩ | ⟨⟨eP⟩⟩
  · exact GrahamHaggkvistM4.hasTDecomposition_of_iso eF
      (GrahamHaggkvistM4.hasTDecomposition_TFork_of_eight_regular G hreg)
  · exact GrahamHaggkvistM4.hasTDecomposition_of_iso eP
      (GrahamHaggkvistM4.hasTDecomposition_P5_of_eight_regular G hreg)
