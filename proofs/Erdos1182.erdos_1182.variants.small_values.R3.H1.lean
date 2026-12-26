import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3
import Mathlib

/-! The four-vertex case of the triangle-good graph tables. -/

-- Credit: @bigdegenenergy.
open Erdos1182 SimpleGraph
open scoped Sym2

namespace OMA.FourVertices1182

private abbrev diamondAdj (i j : Fin 4) : Prop :=
  i ≠ j ∧ ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)

private def diamond : SimpleGraph (Fin 4) where
  Adj := diamondAdj
  symm := ⟨by intro i j; unfold diamondAdj; aesop⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

private theorem triple_copy {V : Type*} (C : SimpleGraph V) {a b c : V}
    (hab : C.Adj a b) (hac : C.Adj a c) (hbc : C.Adj b c) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ C := by
  letI : DecidableEq V := Classical.decEq V
  have hn := hab.ne
  have hm := hac.ne
  have hp := hbc.ne
  have hab' := hab.symm
  have hac' := hac.symm
  have hbc' := hbc.symm
  apply isContained_iff_exists_le_comap.mpr
  let e : Fin 3 → V := ![a, b, c]
  have he : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [e, eq_comm]
  refine ⟨⟨e, he⟩, ?_⟩
  intro i j hij
  have h : i ≠ j := hij
  change C.Adj (e i) (e j)
  fin_cases i <;> fin_cases j <;> simp_all [e]

private theorem diamond_copy {V : Type*} (C : SimpleGraph V) {a b c d : V}
    (hab : C.Adj a b) (hac : C.Adj a c) (hbc : C.Adj b c)
    (had : C.Adj a d) (hbd : C.Adj b d) (hcd : c ≠ d) : diamond ⊑ C := by
  letI : DecidableEq V := Classical.decEq V
  have n₁ := hab.ne
  have n₂ := hac.ne
  have n₃ := hbc.ne
  have n₄ := had.ne
  have n₅ := hbd.ne
  have hab' := hab.symm
  have hac' := hac.symm
  have hbc' := hbc.symm
  have had' := had.symm
  have hbd' := hbd.symm
  apply isContained_iff_exists_le_comap.mpr
  let e : Fin 4 → V := ![a, b, c, d]
  have he : Function.Injective e := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [e, eq_comm]
  refine ⟨⟨e, he⟩, ?_⟩
  intro i j hij
  change diamondAdj i j at hij
  change C.Adj (e i) (e j)
  fin_cases i <;> fin_cases j <;> simp_all [e, diamondAdj]

private theorem blue_triangle (R : SimpleGraph (Fin 7))
    (hr : ¬ (⊤ : SimpleGraph (Fin 3)) ⊑ R) :
    ∃ a b c, Rᶜ.Adj a b ∧ Rᶜ.Adj a c ∧ Rᶜ.Adj b c := by
  classical
  have noTri (a b c) (ab : R.Adj a b) (ac : R.Adj a c) : ¬ R.Adj b c :=
    fun bc => hr (triple_copy R ab ac bc)
  let s : Finset (Fin 7) := Finset.univ.erase 0
  let p : Fin 7 → Prop := R.Adj 0
  have hs : s.card = 6 := by simp [s]
  have hp := Finset.card_filter_add_card_filter_not (s := s) p
  by_cases h : 3 ≤ (s.filter p).card
  · let e := (s.filter p).orderEmbOfCardLe h
    have he (i : Fin 3) : R.Adj 0 (e i) :=
      (Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ h i)).2
    have hb (i j : Fin 3) (hij : i ≠ j) : Rᶜ.Adj (e i) (e j) :=
      ⟨fun h' => hij (e.injective h'), noTri _ _ _ (he i) (he j)⟩
    exact ⟨e 0, e 1, e 2, hb 0 1 (by decide), hb 0 2 (by decide), hb 1 2 (by decide)⟩
  · have hk : 3 ≤ (s.filter fun i => ¬ p i).card := by omega
    let e := (s.filter fun i => ¬ p i).orderEmbOfCardLe hk
    have hb (i : Fin 3) : Rᶜ.Adj 0 (e i) := by
      obtain ⟨hi, hn⟩ := Finset.mem_filter.mp (Finset.orderEmbOfCardLe_mem _ hk i)
      exact ⟨(Finset.mem_erase.mp hi).1.symm, hn⟩
    have ht (i j : Fin 3) (hij : i ≠ j) (hij' : ¬ R.Adj (e i) (e j)) :
        ∃ a b c, Rᶜ.Adj a b ∧ Rᶜ.Adj a c ∧ Rᶜ.Adj b c :=
      ⟨0, e i, e j, hb i, hb j, ⟨fun h' => hij (e.injective h'), hij'⟩⟩
    by_cases h01 : R.Adj (e 0) (e 1)
    · by_cases h02 : R.Adj (e 0) (e 2)
      · exact ht 1 2 (by decide) (noTri _ _ _ h01 h02)
      · exact ht 0 2 (by decide) h02
    · exact ht 0 1 (by decide) h01

private theorem ramsey_diamond (R : SimpleGraph (Fin 7)) :
    (⊤ : SimpleGraph (Fin 3)) ⊑ R ∨ diamond ⊑ Rᶜ := by
  classical
  by_cases hr : (⊤ : SimpleGraph (Fin 3)) ⊑ R
  · exact Or.inl hr
  right
  by_contra hd
  obtain ⟨a, b, c, hab, hac, hbc⟩ := blue_triangle R hr
  let t : Finset (Fin 7) := {a, b, c}
  have ht : t.card ≤ 3 := by
    have h₁ := Finset.card_insert_le a ({b, c} : Finset (Fin 7))
    have h₂ := Finset.card_insert_le b ({c} : Finset (Fin 7))
    rw [Finset.card_singleton] at h₂
    change t.card ≤ _ at h₁
    omega
  let s := (Finset.univ : Finset (Fin 7)) \ t
  have hs : 4 ≤ s.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t)
    rw [Finset.card_univ, Fintype.card_fin] at h
    change s.card + t.card = 7 at h
    omega
  have outside {x : Fin 7} (hx : x ∈ s) : x ≠ a ∧ x ≠ b ∧ x ≠ c := by
    have hh := (Finset.mem_sdiff.mp hx).2
    simpa [t] using hh
  -- A vertex outside the blue triangle must have red edges to two of its vertices.
  have red {x : Fin 7} (hx : x ∈ s) :
      (R.Adj a x ∧ R.Adj b x) ∨ (R.Adj a x ∧ R.Adj c x) ∨ (R.Adj b x ∧ R.Adj c x) := by
    obtain ⟨ha, hb, hc⟩ := outside hx
    have h₁ (hax : ¬ R.Adj a x) (hbx : ¬ R.Adj b x) : False :=
      hd (diamond_copy Rᶜ hab hac hbc ⟨ha.symm, hax⟩ ⟨hb.symm, hbx⟩ hc.symm)
    have h₂ (hax : ¬ R.Adj a x) (hcx : ¬ R.Adj c x) : False :=
      hd (diamond_copy Rᶜ hac hab hbc.symm ⟨ha.symm, hax⟩ ⟨hc.symm, hcx⟩ hb.symm)
    have h₃ (hbx : ¬ R.Adj b x) (hcx : ¬ R.Adj c x) : False :=
      hd (diamond_copy Rᶜ hbc hab.symm hac.symm ⟨hb.symm, hbx⟩ ⟨hc.symm, hcx⟩ ha.symm)
    tauto
  -- Two such pairs of red neighbors intersect, so no edge outside is red.
  have blue {x y : Fin 7} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) : Rᶜ.Adj x y := by
    refine ⟨hxy, fun h => ?_⟩
    have common {v : Fin 7} (hvx : R.Adj v x) (hvy : R.Adj v y) : False :=
      hr (triple_copy R hvx hvy h)
    have ha := @common a
    have hb := @common b
    have hc := @common c
    have rx := red hx
    have ry := red hy
    tauto
  let e := s.orderEmbOfCardLe hs
  have hblue (i j : Fin 4) (hij : i ≠ j) : Rᶜ.Adj (e i) (e j) :=
    blue (Finset.orderEmbOfCardLe_mem _ hs i) (Finset.orderEmbOfCardLe_mem _ hs j)
      (fun h => hij (e.injective h))
  exact hd (diamond_copy Rᶜ (hblue 0 1 (by decide)) (hblue 0 2 (by decide))
    (hblue 1 2 (by decide)) (hblue 0 3 (by decide)) (hblue 1 3 (by decide))
    (fun h => (by decide : (2 : Fin 4) ≠ 3) (e.injective h)))

private theorem contained_diamond {G : SimpleGraph (Fin 4)} (hG : G ≠ ⊤) : G ⊑ diamond := by
  classical
  obtain ⟨a, b, hab, hn⟩ : ∃ a b : Fin 4, a ≠ b ∧ ¬ G.Adj a b := by
    by_contra! h
    apply hG
    exact top_unique (fun _ _ hne => h _ _ hne)
  let p : Fin 2 → Fin 4 := ![a, b]
  let q : Fin 2 → Fin 4 := ![2, 3]
  have hp : Function.Injective p := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [p, eq_comm]
  have hq : Function.Injective q := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [q]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair p q hp hq
  have h₂ : σ a = 2 := hσ 0
  have h₃ : σ b = 3 := hσ 1
  refine isContained_iff_exists_le_comap.mpr ⟨σ.toEmbedding, ?_⟩
  intro i j hij
  change diamondAdj (σ i) (σ j)
  refine ⟨fun he => hij.ne (σ.injective he), ?_, ?_⟩
  · rintro ⟨hi, hj⟩
    exact hn (σ.injective (hi.trans h₂.symm) ▸ σ.injective (hj.trans h₃.symm) ▸ hij)
  · rintro ⟨hi, hj⟩
    exact hn (σ.injective (hi.trans h₃.symm) ▸ σ.injective (hj.trans h₂.symm) ▸ hij.symm)

private def splitRed (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := ¬ (i.val < 3 ↔ j.val < 3)
  symm := ⟨by intro i j h k; exact h k.symm⟩
  loopless := ⟨by intro i h; exact h Iff.rfl⟩

private theorem split_obstruction {n : ℕ} (hn : n < 7)
    {G : SimpleGraph (Fin 4)} (hG : G.Connected) :
    ¬ ((⊤ : SimpleGraph (Fin 3)) ⊑ splitRed n ∨ G ⊑ (splitRed n)ᶜ) := by
  classical
  rintro (h | h)
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have h01 := he (show (0 : Fin 3) ≠ 1 by decide)
    have h02 := he (show (0 : Fin 3) ≠ 2 by decide)
    have h12 := he (show (1 : Fin 3) ≠ 2 by decide)
    change ¬ ((e 0).val < 3 ↔ (e 1).val < 3) at h01
    change ¬ ((e 0).val < 3 ↔ (e 2).val < 3) at h02
    change ¬ ((e 1).val < 3 ↔ (e 2).val < 3) at h12
    tauto
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h
    have step {i j} (hij : G.Adj i j) : ((e i).val < 3 ↔ (e j).val < 3) :=
      not_not.mp ((he hij : (splitRed n)ᶜ.Adj (e i) (e j)).2)
    have path {i j} (w : G.Walk i j) : ((e i).val < 3 ↔ (e j).val < 3) := by
      induction w with
      | nil => rfl
      | cons h _ ih => exact (step h).trans ih
    have same (i j) : ((e i).val < 3 ↔ (e j).val < 3) :=
      (hG.preconnected i j).elim path
    let g (i : Fin 4) : Fin 3 :=
      ⟨if (e i).val < 3 then (e i).val else (e i).val - 3, by have := (e i).isLt; split <;> omega⟩
    have hg : Function.Injective g := by
      intro i j h
      apply e.injective
      apply Fin.ext
      have hh := congrArg Fin.val h
      change (if (e i).val < 3 then (e i).val else (e i).val - 3) =
        (if (e j).val < 3 then (e j).val else (e j).val - 3) at hh
      by_cases hi : (e i).val < 3
      · simpa [hi, (same i j).mp hi] using hh
      · have hj : ¬ (e j).val < 3 := fun hj => hi ((same i j).mpr hj)
        simp only [if_neg hi, if_neg hj] at hh
        omega
    have := Fintype.card_le_of_injective g hg
    simpa using this

private theorem proper_good {G : SimpleGraph (Fin 4)} (hc : G.Connected) (hG : G ≠ ⊤) :
    IsTriangleGood G := by
  let s := {n : ℕ | ∀ C : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨ G ⊑ Cᶜ}
  have hs : 7 ∈ s := by
    intro C
    exact (ramsey_diamond C).imp_right (fun h => (contained_diamond hG).trans h)
  change sInf s = 7
  apply le_antisymm (Nat.sInf_le hs)
  by_contra! h
  have hm : sInf s ∈ s := Nat.sInf_mem ⟨7, hs⟩
  exact split_obstruction h hc (hm (splitRed (sInf s)))

private abbrev cyclicAdj (i j : Fin 7) : Prop := i + 1 = j ∨ j + 1 = i

private def cycle : SimpleGraph (Fin 7) where
  Adj := cyclicAdj
  symm := ⟨by intro i j h; exact h.symm⟩
  loopless := ⟨by change ∀ i : Fin 7, ¬ cyclicAdj i i; decide⟩

private theorem complete_not_good : ¬ IsTriangleGood (⊤ : SimpleGraph (Fin 4)) := by
  let s := {n : ℕ | ∀ C : SimpleGraph (Fin n), (⊤ : SimpleGraph (Fin 3)) ⊑ C ∨
    (⊤ : SimpleGraph (Fin 4)) ⊑ Cᶜ}
  intro h
  change sInf s = 7 at h
  have hs : s.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Nat.sInf_empty] at h
    contradiction
  have hm : 7 ∈ s := h ▸ Nat.sInf_mem hs
  rcases hm cycle with h₃ | h₄
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h₃
    have test : ∀ a b c : Fin 7, ¬ (cyclicAdj a b ∧ cyclicAdj a c ∧ cyclicAdj b c) := by decide
    exact test (e 0) (e 1) (e 2) ⟨he (show (0 : Fin 3) ≠ 1 by decide),
      he (show (0 : Fin 3) ≠ 2 by decide), he (show (1 : Fin 3) ≠ 2 by decide)⟩
  · obtain ⟨e, he⟩ := isContained_iff_exists_le_comap.mp h₄
    let A := fun i j : Fin 7 => i ≠ j ∧ ¬ cyclicAdj i j
    have test : ∀ a b c d : Fin 7,
        ¬ (A a b ∧ A a c ∧ A a d ∧ A b c ∧ A b d ∧ A c d) := by dsimp [A]; decide
    exact test (e 0) (e 1) (e 2) (e 3) ⟨he (show (0 : Fin 4) ≠ 1 by decide),
      he (show (0 : Fin 4) ≠ 2 by decide), he (show (0 : Fin 4) ≠ 3 by decide),
      he (show (1 : Fin 4) ≠ 2 by decide), he (show (1 : Fin 4) ≠ 3 by decide),
      he (show (2 : Fin 4) ≠ 3 by decide)⟩

private theorem complete_card : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset, card_edgeFinset_top_eq_card_choose_two]
  decide

private theorem diamond_card : diamond.edgeSet.ncard = 5 := by
  let T := (⊤ : SimpleGraph (Fin 4)).edgeSet
  have hT : s(2, 3) ∈ T := by decide
  have he : diamond.edgeSet = T \ {s(2, 3)} := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      change diamondAdj i j ↔ (i ≠ j) ∧ s(i, j) ≠ s(2, 3)
      revert i j
      decide
  rw [he, Set.ncard_sdiff_singleton_of_mem hT, show T.ncard = 6 from complete_card]

private theorem diamond_connected : diamond.Connected := by
  have h (i : Fin 4) : diamond.Reachable i 0 := by
    by_cases hi : i = 0
    · subst i; exact Reachable.rfl
    · exact Adj.reachable ⟨hi, fun h => (by decide : (0 : Fin 4) ≠ 3) h.2,
        fun h => (by decide : (0 : Fin 4) ≠ 2) h.2⟩
  exact ⟨fun i j => (h i).trans (h j).symm⟩

private theorem proper_card {G : SimpleGraph (Fin 4)} (h : G ≠ ⊤) : G.edgeSet.ncard ≤ 5 := by
  have hh : G.edgeSet ⊂ (⊤ : SimpleGraph (Fin 4)).edgeSet :=
    edgeSet_strict_mono (lt_of_le_of_ne le_top h)
  have hc := Set.ncard_lt_ncard hh
  rw [complete_card] at hc
  omega

theorem result : F 4 = 5 ∧ f 4 = 5 := by
  have topConn : (⊤ : SimpleGraph (Fin 4)).Connected := ⟨preconnected_top⟩
  constructor
  · refine le_antisymm ?_ (le_F (by decide) ?_)
    · unfold F
      apply csSup_le
      · exact ⟨5, by
          refine ⟨by decide, fun G hc he => proper_good hc ?_⟩
          rintro rfl
          rw [complete_card] at he
          omega⟩
      · rintro q ⟨_, hq⟩
        by_contra! h
        exact complete_not_good (hq _ topConn (complete_card.trans_le (by omega)))
    · intro G hc he
      apply proper_good hc
      rintro rfl
      rw [complete_card] at he
      omega
  · unfold f
    have witness : 5 ∈ {q : ℕ | ∃ G : SimpleGraph (Fin 4),
        G.Connected ∧ G.edgeSet.ncard = q ∧ IsTriangleGood G} := by
      refine ⟨diamond, diamond_connected, diamond_card, proper_good diamond_connected ?_⟩
      intro h
      have hc := diamond_card
      rw [h, complete_card] at hc
      contradiction
    have bound : ∀ q ∈ {q : ℕ | ∃ G : SimpleGraph (Fin 4),
        G.Connected ∧ G.edgeSet.ncard = q ∧ IsTriangleGood G}, q ≤ 5 := by
      rintro q ⟨G, _, rfl, hg⟩
      apply proper_card
      rintro rfl
      exact complete_not_good hg
    exact le_antisymm (csSup_le ⟨5, witness⟩ bound) (le_csSup ⟨5, bound⟩ witness)

end OMA.FourVertices1182

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R3.H1 :=
  OMA.FourVertices1182.result
