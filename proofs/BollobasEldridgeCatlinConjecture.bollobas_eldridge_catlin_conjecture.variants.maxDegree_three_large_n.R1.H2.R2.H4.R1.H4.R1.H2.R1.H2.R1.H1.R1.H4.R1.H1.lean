import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Blow-up lemma for guests of maximum degree three, with target sets and with constants that do not
depend on the number of clusters. The proof has no probability: two potential functions replace the
random choices of the usual embedding algorithm.

1. `buffer` selects a small spread buffer without proper target sets near it.
2. `phase1` places the neighbors of the buffer. `pot2` keeps each host vertex a candidate for many
   buffer vertices (`hits`).
3. `phase2` places the rest. Vertices with few free candidates enter a queue. `pot` bounds, for all
   large host sets at once, the number of vertices with few candidates there, so the queue is short
   (`queue_lt`).
4. `hall` places the rest of the buffer with the marriage theorem (`embed`).
-/

namespace OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1
open Classical
noncomputable section


/-- Host, guest and assignment for the embedding procedure. -/
structure Ctx (n r : ℕ) where
  F : SimpleGraph (Fin n)
  T : SimpleGraph (Fin n)
  U : Finset (Fin n)
  φ : Fin n → Fin r
  V : Fin r → Finset (Fin n)
  L : Fin n → Finset (Fin n)
  ε : ℝ
  θ : ℝ
  hε : 0 < ε
  hθ : 0 < θ
  hθ1 : θ ≤ 1 / 2
  hF : ∀ u, (Finset.univ.filter (F.Adj u)).card ≤ 3
  hL : ∀ u ∈ U, L u ⊆ V (φ u)
  hne : ∀ u ∈ U, ∀ v ∈ U, F.Adj u v → φ u ≠ φ v
  hfew : ∀ u ∈ U, ∀ v ∈ U, F.Adj u v → ∀ C ⊆ V (φ u), ε * ((V (φ u)).card : ℝ) ≤ C.card →
    (((V (φ v)).filter fun b => ((C.filter (T.Adj b)).card : ℝ) < θ * C.card).card : ℝ) ≤
      ε * (V (φ v)).card
  hdis : ∀ i j, i ≠ j → Disjoint (V i) (V j)
  hsize : ∀ i, (U.filter fun u => φ u = i).card = (V i).card
  hpos : ∀ i, 0 < (V i).card

variable {n r : ℕ} (K : Ctx n r)

/-- Size of a cluster as a real number. -/
def Ctx.m (i : Fin r) : ℝ := ((K.V i).card : ℝ)

/-- Number of placed neighbors. -/
def Ctx.q (E : Finset (Fin n)) (x : Fin n) : ℕ := (E.filter (K.F.Adj x)).card

/-- Candidates for `x`. -/
def Ctx.cand (E : Finset (Fin n)) (g : Fin n → Fin n) (x : Fin n) : Finset (Fin n) :=
  (K.L x).filter fun b => ∀ y ∈ E, K.F.Adj x y → K.T.Adj (g y) b

/-- Free candidates for `x`. -/
def Ctx.avail (E : Finset (Fin n)) (g : Fin n → Fin n) (x : Fin n) : Finset (Fin n) :=
  K.cand E g x \ E.image g

/-- `g` embeds the vertices in `E`. -/
structure Ctx.Ok (E : Finset (Fin n)) (g : Fin n → Fin n) : Prop where
  sub : E ⊆ K.U
  mem : ∀ u ∈ E, g u ∈ K.L u
  inj : ∀ u ∈ E, ∀ v ∈ E, g u = g v → u = v
  adj : ∀ u ∈ E, ∀ v ∈ E, K.F.Adj u v → K.T.Adj (g u) (g v)

/-- Number of vertices of class `i` with few candidates in `Y`. -/
def Ctx.fail (E : Finset (Fin n)) (g : Fin n → Fin n) (i : Fin r) (Y : Finset (Fin n)) : ℕ :=
  ((K.U.filter fun x => K.φ x = i).filter fun x =>
    ((K.cand E g x ∩ Y).card : ℝ) < K.θ ^ K.q E x * Y.card).card

/-- Number of open vertices with a neighbor in class `i`. -/
def Ctx.rem (E : Finset (Fin n)) (i : Fin r) : ℕ :=
  ((K.U \ E).filter fun y => ∃ x ∈ K.U, K.φ x = i ∧ K.F.Adj x y).card

/-- First potential. -/
def Ctx.pot (β lam : ℝ) (s : Fin r → ℕ) (E : Finset (Fin n)) (g : Fin n → Fin n) : ℝ :=
  ∑ i, ∑ Y ∈ (K.V i).powerset.filter (fun Y => β * K.m i ≤ (Y.card : ℝ)),
    lam ^ K.fail E g i Y * 2 ^ K.rem E i / lam ^ s i

/-- A spread buffer whose neighborhoods have no proper target sets. -/
structure Ctx.Buf (Z : Finset (Fin n)) : Prop where
  sub : Z ⊆ K.U
  full : ∀ z ∈ Z, K.L z = K.V (K.φ z)
  nfull : ∀ z ∈ Z, ∀ y ∈ K.U, K.F.Adj z y → K.L y = K.V (K.φ y)
  deg : ∀ z ∈ Z, ∀ y ∈ K.U, K.F.Adj z y → ∀ w ∈ K.V (K.φ z),
    K.θ * K.m (K.φ y) ≤ ((K.V (K.φ y)).filter (K.T.Adj w)).card
  indep : ∀ z ∈ Z, ∀ z' ∈ Z, ¬ K.F.Adj z z'
  far : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∀ y, K.F.Adj z y → ∀ y', K.F.Adj z' y' →
    y ≠ y' ∧ ¬ K.F.Adj y y'

/-- The host vertex `w` can still become a candidate for `z`. -/
def Ctx.alive (E : Finset (Fin n)) (g : Fin n → Fin n) (z w : Fin n) : Prop :=
  (∀ y ∈ E, K.F.Adj z y → K.T.Adj (g y) w) ∧
  ∀ y ∈ K.U, y ∉ E → K.F.Adj z y →
    K.θ ^ (K.q E y + 1) * K.m (K.φ y) ≤ (((K.cand E g y).filter (K.T.Adj w)).card : ℝ)

/-- Lower estimate for the chance that `w` becomes a candidate for `z`. -/
def Ctx.p (E : Finset (Fin n)) (g : Fin n → Fin n) (z w : Fin n) : ℝ :=
  if K.alive E g z w then (K.θ ^ 4 / 2) ^ ((K.U \ E).filter (K.F.Adj z)).card else 0

/-- Second potential. -/
def Ctx.pot2 (Z : Finset (Fin n)) (t : Fin r → ℕ) (E : Finset (Fin n)) (g : Fin n → Fin n) : ℝ :=
  ∑ i, ∑ w ∈ K.V i, 2 ^ t i * ∏ z ∈ Z.filter (fun z => K.φ z = i), (1 - K.p E g z w / 2)

/-- Good positions for `y`. -/
def Ctx.opt (E : Finset (Fin n)) (g : Fin n → Fin n) (y : Fin n) : Finset (Fin n) :=
  (K.avail E g y).filter fun v => ∀ x ∈ K.U, x ∉ E → K.F.Adj x y →
    K.θ * ((K.avail E g x).card : ℝ) ≤ (((K.avail E g x).filter (K.T.Adj v)).card : ℝ)

theorem upd {E : Finset (Fin n)} {g : Fin n → Fin n} {y v z : Fin n} (hy : y ∉ E) (hz : z ∈ E) :
    Function.update g y v z = g z :=
  Function.update_of_ne (by rintro rfl; exact hy hz) _ _

theorem th_pow {q : ℕ} (hq : q ≤ 3) : K.θ ^ 3 ≤ K.θ ^ q :=
  pow_le_pow_of_le_one K.hθ.le (by linarith [K.hθ1]) hq

theorem m_pos (i : Fin r) : 0 < K.m i := by
  unfold Ctx.m
  exact_mod_cast K.hpos i

theorem q_le (E : Finset (Fin n)) (x : Fin n) : K.q E x ≤ 3 :=
  (Finset.card_le_card (fun y hy => by
    rw [Finset.mem_filter] at hy
    simp [hy.2])).trans (K.hF x)

theorem q_step (E : Finset (Fin n)) (x y : Fin n) (hy : y ∉ E) :
    K.q (insert y E) x = if K.F.Adj x y then K.q E x + 1 else K.q E x := by
  unfold Ctx.q
  rw [Finset.filter_insert]
  split_ifs
  · exact Finset.card_insert_of_notMem (by simp [hy])
  · rfl

theorem cand_step (E : Finset (Fin n)) (g : Fin n → Fin n) (x y v : Fin n) (hy : y ∉ E) :
    K.cand (insert y E) (Function.update g y v) x =
      if K.F.Adj x y then (K.cand E g x).filter (K.T.Adj v) else K.cand E g x := by
  have h0 : ∀ z ∈ E, Function.update g y v z = g z := fun z hz =>
    upd hy hz
  unfold Ctx.cand
  split_ifs with h
  · ext b
    simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp, Function.update_self]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, fun z hz hxz => by rw [← h0 z hz]; exact h3 z hz hxz⟩, h2 h⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨h1, fun _ => h2, fun z hz hxz => by rw [h0 z hz]; exact h3 z hz hxz⟩
  · ext b
    simp only [Finset.mem_filter, Finset.mem_insert, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, fun z hz hxz => by rw [← h0 z hz]; exact h3 z hz hxz⟩
    · rintro ⟨h1, h3⟩
      exact ⟨h1, fun h' => absurd h' h, fun z hz hxz => by rw [h0 z hz]; exact h3 z hz hxz⟩

theorem image_step (E : Finset (Fin n)) (g : Fin n → Fin n) (y v : Fin n) (hy : y ∉ E) :
    (insert y E).image (Function.update g y v) = insert v (E.image g) := by
  rw [Finset.image_insert, Function.update_self]
  congr 1
  exact Finset.image_congr fun z hz => upd hy hz

theorem avail_step_adj (E : Finset (Fin n)) (g : Fin n → Fin n) (x y v : Fin n) (hy : y ∉ E)
    (h : K.F.Adj x y) :
    K.avail (insert y E) (Function.update g y v) x = (K.avail E g x).filter (K.T.Adj v) := by
  unfold Ctx.avail
  rw [cand_step K E g x y v hy, image_step E g y v hy, if_pos h]
  ext b
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_insert, not_or]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, h4⟩, h2⟩
  · rintro ⟨⟨h1, h4⟩, h2⟩
    exact ⟨⟨h1, h2⟩, fun h => K.T.ne_of_adj h2 h.symm, h4⟩

theorem avail_step_not (E : Finset (Fin n)) (g : Fin n → Fin n) (x y v : Fin n) (hy : y ∉ E)
    (h : ¬ K.F.Adj x y) :
    K.avail (insert y E) (Function.update g y v) x = (K.avail E g x).erase v := by
  unfold Ctx.avail
  rw [cand_step K E g x y v hy, image_step E g y v hy, if_neg h]
  ext b
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, not_or]
  tauto

theorem avail_mono (E : Finset (Fin n)) (g : Fin n → Fin n) (x y v : Fin n) (hy : y ∉ E) :
    K.avail (insert y E) (Function.update g y v) x ⊆ K.avail E g x := by
  by_cases h : K.F.Adj x y
  · rw [avail_step_adj K E g x y v hy h]
    exact Finset.filter_subset _ _
  · rw [avail_step_not K E g x y v hy h]
    exact Finset.erase_subset _ _

theorem avail_sub {E : Finset (Fin n)} {g : Fin n → Fin n} {x : Fin n} (hx : x ∈ K.U) :
    K.avail E g x ⊆ K.V (K.φ x) :=
  (Finset.sdiff_subset.trans (Finset.filter_subset _ _)).trans (K.hL x hx)

theorem cand_sub {E : Finset (Fin n)} {g : Fin n → Fin n} {x : Fin n} (hx : x ∈ K.U) :
    K.cand E g x ⊆ K.V (K.φ x) :=
  (Finset.filter_subset _ _).trans (K.hL x hx)

theorem ok_step {E : Finset (Fin n)} {g : Fin n → Fin n} (h : K.Ok E g) {y v : Fin n}
    (hyU : y ∈ K.U) (hy : y ∉ E) (hv : v ∈ K.avail E g y) :
    K.Ok (insert y E) (Function.update g y v) := by
  have h0 : ∀ z ∈ E, Function.update g y v z = g z := fun z hz =>
    upd hy hz
  unfold Ctx.avail Ctx.cand at hv
  rw [Finset.mem_sdiff, Finset.mem_filter] at hv
  obtain ⟨⟨hvL, hvT⟩, hvi⟩ := hv
  have hvi' : ∀ z ∈ E, g z ≠ v := fun z hz hzv => hvi (Finset.mem_image.2 ⟨z, hz, hzv⟩)
  refine ⟨Finset.insert_subset hyU h.sub, ?_, ?_, ?_⟩
  · intro u hu
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rwa [Function.update_self]
    · rw [h0 u hu]
      exact h.mem u hu
  · intro u hu w hw huw
    rcases Finset.mem_insert.1 hu with hu | hu <;> rcases Finset.mem_insert.1 hw with hw | hw
    · rw [hu, hw]
    · rw [hu, Function.update_self, h0 w hw] at huw
      exact absurd huw.symm (hvi' w hw)
    · rw [hw, Function.update_self, h0 u hu] at huw
      exact absurd huw (hvi' u hu)
    · rw [h0 u hu, h0 w hw] at huw
      exact h.inj u hu w hw huw
  · intro u hu w hw huw
    rcases Finset.mem_insert.1 hu with hu | hu <;> rcases Finset.mem_insert.1 hw with hw | hw
    · rw [hu, hw] at huw
      exact absurd huw (K.F.loopless.irrefl _)
    · rw [hu] at huw ⊢
      rw [Function.update_self, h0 w hw]
      exact (hvT w hw huw).symm
    · rw [hw] at huw ⊢
      rw [Function.update_self, h0 u hu]
      exact hvT u hu huw.symm
    · rw [h0 u hu, h0 w hw]
      exact h.adj u hu w hw huw

/-- Few positions are not good. -/
theorem opt_card {E : Finset (Fin n)} {g : Fin n → Fin n} {y : Fin n} (hyU : y ∈ K.U)
    (hA : ∀ x ∈ K.U, x ∉ E → K.ε * K.m (K.φ x) ≤ (K.avail E g x).card) :
    ((K.avail E g y).card : ℝ) - 3 * K.ε * K.m (K.φ y) ≤ (K.opt E g y).card := by
  let S := (Finset.univ.filter (K.F.Adj y)).filter fun x => x ∈ K.U ∧ x ∉ E
  let B : Fin n → Finset (Fin n) := fun x => (K.V (K.φ y)).filter fun b =>
    (((K.avail E g x).filter (K.T.Adj b)).card : ℝ) < K.θ * (K.avail E g x).card
  have h1 : K.avail E g y ⊆ K.opt E g y ∪ S.biUnion B := by
    intro v hv
    by_cases h : v ∈ K.opt E g y
    · exact Finset.mem_union_left _ h
    · refine Finset.mem_union_right _ ?_
      unfold Ctx.opt at h
      rw [Finset.mem_filter] at h
      push Not at h
      obtain ⟨x, hx1, hx2, hx3, hx4⟩ := h hv
      refine Finset.mem_biUnion.2 ⟨x, ?_, Finset.mem_filter.2 ⟨avail_sub K hyU hv, hx4⟩⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hx3.symm, hx1, hx2⟩
  have h2 : ((S.biUnion B).card : ℝ) ≤ 3 * (K.ε * K.m (K.φ y)) := by
    have h3 : ((S.biUnion B).card : ℝ) ≤ ∑ x ∈ S, ((B x).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h4 : ∑ x ∈ S, ((B x).card : ℝ) ≤ ∑ _x ∈ S, K.ε * K.m (K.φ y) := by
      refine Finset.sum_le_sum fun x hx => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact K.hfew x hx.2.1 y hyU hx.1.symm _ (avail_sub K hx.2.1) (hA x hx.2.1 hx.2.2)
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have h5 : (S.card : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (K.hF y)
    have h6 : 0 ≤ K.ε * K.m (K.φ y) := mul_nonneg K.hε.le (Nat.cast_nonneg _)
    nlinarith
  have h7 : ((K.avail E g y).card : ℝ) ≤ (K.opt E g y).card + (S.biUnion B).card := by
    exact_mod_cast (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  linarith

theorem pot_one {β lam : ℝ} {E : Finset (Fin n)} {g : Fin n → Fin n} {y : Fin n} (hyU : y ∈ K.U)
    (hy : y ∉ E) (hlam : 1 ≤ lam) (hβ : K.ε ≤ K.θ ^ 3 * β) (O : Finset (Fin n))
    (hO : O ⊆ K.V (K.φ y)) (hOc : 3 * lam ^ 3 * K.ε * K.m (K.φ y) ≤ O.card)
    (i : Fin r) (Y : Finset (Fin n)) (hY : β * K.m i ≤ Y.card) :
    ∑ v ∈ O, lam ^ K.fail (insert y E) (Function.update g y v) i Y * 2 ^ K.rem (insert y E) i ≤
      O.card * (lam ^ K.fail E g i Y * 2 ^ K.rem E i) := by
  have hl0 : (0 : ℝ) < lam := by linarith
  have hdel : K.U \ insert y E = (K.U \ E).erase y := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
    tauto
  by_cases hN : ∃ x ∈ K.U, K.φ x = i ∧ K.F.Adj x y
  · have hrem : K.rem E i = K.rem (insert y E) i + 1 := by
      unfold Ctx.rem
      rw [hdel, Finset.filter_erase]
      exact (Finset.card_erase_add_one (Finset.mem_filter.2
        ⟨Finset.mem_sdiff.2 ⟨hyU, hy⟩, hN⟩)).symm
    let S := (Finset.univ.filter (K.F.Adj y)).filter fun x => x ∈ K.U ∧ K.φ x = i ∧
      K.θ ^ K.q E x * Y.card ≤ ((K.cand E g x ∩ Y).card : ℝ)
    let bad : Fin n → Finset (Fin n) := fun x => (K.V (K.φ y)).filter fun b =>
      (((K.cand E g x ∩ Y).filter (K.T.Adj b)).card : ℝ) < K.θ * (K.cand E g x ∩ Y).card
    have hB : ((S.biUnion bad).card : ℝ) ≤ 3 * (K.ε * K.m (K.φ y)) := by
      have h3 : ((S.biUnion bad).card : ℝ) ≤ ∑ x ∈ S, ((bad x).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have h4 : ∑ x ∈ S, ((bad x).card : ℝ) ≤ ∑ _x ∈ S, K.ε * K.m (K.φ y) := by
        refine Finset.sum_le_sum fun x hx => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
        refine K.hfew x hx2 y hyU hx1.symm _
          (Finset.inter_subset_left.trans (cand_sub K hx2)) (le_trans ?_ hx4)
        rw [hx3]
        have h5 := th_pow K (q_le K E x)
        have h6 := m_pos K i
        have h7 : (0 : ℝ) ≤ Y.card := Nat.cast_nonneg _
        have h8 := pow_pos K.hθ 3
        calc K.ε * ((K.V i).card : ℝ) ≤ K.θ ^ 3 * β * K.m i := mul_le_mul_of_nonneg_right hβ h6.le
          _ = K.θ ^ 3 * (β * K.m i) := by ring
          _ ≤ K.θ ^ 3 * Y.card := mul_le_mul_of_nonneg_left hY h8.le
          _ ≤ _ := mul_le_mul_of_nonneg_right h5 h7
      rw [Finset.sum_const, nsmul_eq_mul] at h4
      have h5 : (S.card : ℝ) ≤ 3 := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (K.hF y)
      have h6 : 0 ≤ K.ε * K.m (K.φ y) := mul_nonneg K.hε.le (Nat.cast_nonneg _)
      nlinarith
    have hf3 : ∀ v, K.fail (insert y E) (Function.update g y v) i Y ≤ K.fail E g i Y + 3 := by
      intro v
      unfold Ctx.fail
      refine le_trans (Finset.card_le_card (t := (((K.U.filter fun x => K.φ x = i).filter fun x =>
        ((K.cand E g x ∩ Y).card : ℝ) < K.θ ^ K.q E x * Y.card) ∪
          Finset.univ.filter (K.F.Adj y))) ?_)
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (K.hF y) _))
      intro x hx
      by_cases hxy : K.F.Adj x y
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy.symm⟩)
      · refine Finset.mem_union_left _ ?_
        rw [Finset.mem_filter] at hx ⊢
        rwa [cand_step K E g x y v hy, q_step K E x y hy, if_neg hxy, if_neg hxy] at hx
    have hf0 : ∀ v ∈ O, v ∉ S.biUnion bad →
        K.fail (insert y E) (Function.update g y v) i Y ≤ K.fail E g i Y := by
      intro v hv hvB
      unfold Ctx.fail
      refine Finset.card_le_card ?_
      intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨hx1, ?_⟩
      rw [cand_step K E g x y v hy, q_step K E x y hy] at hx2
      by_cases hxy : K.F.Adj x y
      · rw [if_pos hxy, if_pos hxy] at hx2
        by_contra hcon
        rw [not_lt] at hcon
        apply hvB
        rw [Finset.mem_filter] at hx1
        refine Finset.mem_biUnion.2 ⟨x, ?_, Finset.mem_filter.2 ⟨hO hv, ?_⟩⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxy.symm, hx1.1, hx1.2, hcon⟩
        · rw [← Finset.filter_inter]
          refine lt_of_lt_of_le hx2 ?_
          rw [pow_succ, mul_comm (K.θ ^ _) K.θ, mul_assoc]
          exact mul_le_mul_of_nonneg_left hcon K.hθ.le
      · rwa [if_neg hxy, if_neg hxy] at hx2
    have hsum : ∑ v ∈ O, lam ^ K.fail (insert y E) (Function.update g y v) i Y ≤
        O.card * (lam ^ K.fail E g i Y * 2) := by
      have h1 : ∀ v ∈ O, lam ^ K.fail (insert y E) (Function.update g y v) i Y ≤
          lam ^ K.fail E g i Y + if v ∈ S.biUnion bad then lam ^ (K.fail E g i Y + 3) else 0 := by
        intro v hv
        split_ifs with h
        · exact (pow_le_pow_right₀ hlam (hf3 v)).trans (by have := pow_pos hl0 (K.fail E g i Y); linarith)
        · rw [add_zero]
          exact pow_le_pow_right₀ hlam (hf0 v hv h)
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, pow_add]
      have h2 : ((O.filter fun v => v ∈ S.biUnion bad).card : ℝ) ≤ (S.biUnion bad).card := by
        exact_mod_cast Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2
      have h3 := pow_pos hl0 (K.fail E g i Y)
      have h4 := pow_pos hl0 3
      have h5 : ((O.filter fun v => v ∈ S.biUnion bad).card : ℝ) * lam ^ 3 ≤ O.card := by
        have := mul_le_mul_of_nonneg_right (h2.trans hB) h4.le
        nlinarith
      have h6 := mul_le_mul_of_nonneg_right h5 h3.le
      nlinarith
    rw [← Finset.sum_mul, hrem, pow_succ]
    have h9 : (0 : ℝ) < 2 ^ K.rem (insert y E) i := by positivity
    have := mul_le_mul_of_nonneg_right hsum h9.le
    linarith
  · have hrem : K.rem (insert y E) i ≤ K.rem E i := by
      unfold Ctx.rem
      rw [hdel]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun v _ => ?_
    have hf : K.fail (insert y E) (Function.update g y v) i Y = K.fail E g i Y := by
      unfold Ctx.fail
      congr 1
      refine Finset.filter_congr fun x hx => ?_
      rw [Finset.mem_filter] at hx
      have hxy : ¬ K.F.Adj x y := fun h => hN ⟨x, hx.1, hx.2, h⟩
      rw [cand_step K E g x y v hy, q_step K E x y hy, if_neg hxy, if_neg hxy]
    rw [hf]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hrem) (pow_nonneg hl0.le _)

theorem pot_step {β lam : ℝ} {s : Fin r → ℕ} {E : Finset (Fin n)} {g : Fin n → Fin n} {y : Fin n}
    (hyU : y ∈ K.U)
    (hy : y ∉ E) (hlam : 1 ≤ lam) (hβ : K.ε ≤ K.θ ^ 3 * β) (O : Finset (Fin n))
    (hO : O ⊆ K.V (K.φ y)) (hOc : 3 * lam ^ 3 * K.ε * K.m (K.φ y) ≤ O.card) :
    ∑ v ∈ O, K.pot β lam s (insert y E) (Function.update g y v) ≤ O.card * K.pot β lam s E g := by
  have hl0 : (0 : ℝ) < lam := by linarith
  unfold Ctx.pot
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun Y hY => ?_
  rw [← Finset.sum_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right
    (pot_one K hyU hy hlam hβ O hO hOc i Y (Finset.mem_filter.1 hY).2) (pow_pos hl0 _).le

theorem p_bounds (E : Finset (Fin n)) (g : Fin n → Fin n) (z w : Fin n) :
    0 ≤ K.p E g z w ∧ K.p E g z w ≤ 1 := by
  have h1 := pow_pos K.hθ 4
  have h2 : K.θ ^ 4 ≤ 1 := pow_le_one₀ K.hθ.le (by linarith [K.hθ1])
  unfold Ctx.p
  split_ifs
  · exact ⟨by positivity, pow_le_one₀ (by positivity) (by linarith)⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- The estimate does not change when `y` belongs to another buffer vertex. -/
theorem p_other {Z : Finset (Fin n)} (hZ : K.Buf Z) {E : Finset (Fin n)} {g : Fin n → Fin n}
    {y z₀ z : Fin n} (hy : y ∉ E) (hz₀ : z₀ ∈ Z) (hyz : K.F.Adj z₀ y) (hz : z ∈ Z) (hne : z ≠ z₀)
    (v w : Fin n) : K.p (insert y E) (Function.update g y v) z w = K.p E g z w := by
  have h1 : ¬ K.F.Adj z y := fun h => (hZ.far z hz z₀ hz₀ hne y h y hyz).1 rfl
  have h2 : ∀ x, K.F.Adj z x → ¬ K.F.Adj x y := fun x hx => (hZ.far z hz z₀ hz₀ hne x hx y hyz).2
  have h3 : (K.U \ insert y E).filter (K.F.Adj z) = (K.U \ E).filter (K.F.Adj z) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, not_or]
    constructor
    · rintro ⟨⟨a1, _, a2⟩, a3⟩
      exact ⟨⟨a1, a2⟩, a3⟩
    · rintro ⟨⟨a1, a2⟩, a3⟩
      exact ⟨⟨a1, fun h => h1 (h ▸ a3), a2⟩, a3⟩
  have h4 : K.alive (insert y E) (Function.update g y v) z w ↔ K.alive E g z w := by
    unfold Ctx.alive
    constructor
    · rintro ⟨a1, a2⟩
      refine ⟨fun x hx hzx => ?_, fun x hx hxE hzx => ?_⟩
      · have := a1 x (Finset.mem_insert_of_mem hx) hzx
        rwa [upd hy hx] at this
      · have := a2 x hx (fun h => by
          rcases Finset.mem_insert.1 h with h | h
          · exact h1 (h ▸ hzx)
          · exact hxE h) hzx
        rwa [cand_step K E g x y v hy, q_step K E x y hy, if_neg (h2 x hzx), if_neg (h2 x hzx)]
          at this
    · rintro ⟨a1, a2⟩
      refine ⟨fun x hx hzx => ?_, fun x hx hxE hzx => ?_⟩
      · rcases Finset.mem_insert.1 hx with h | h
        · exact absurd (h ▸ hzx) h1
        · rw [upd hy h]
          exact a1 x h hzx
      · rw [cand_step K E g x y v hy, q_step K E x y hy, if_neg (h2 x hzx), if_neg (h2 x hzx)]
        exact a2 x hx (fun h => hxE (Finset.mem_insert_of_mem h)) hzx
  unfold Ctx.p
  rw [h3]
  simp only [h4]

/-- Average of the estimate over the good positions. -/
theorem p_avg {Z : Finset (Fin n)} (hZ : K.Buf Z) {E : Finset (Fin n)} {g : Fin n → Fin n}
    {y z₀ : Fin n} (hyU : y ∈ K.U) (hy : y ∉ E) (hz₀ : z₀ ∈ Z) (hyz : K.F.Adj z₀ y)
    (hA : ∀ x ∈ K.U, x ∉ E → K.ε * K.m (K.φ x) ≤ (K.avail E g x).card)
    (hE : 4 * ((E.image g ∩ K.V (K.φ y)).card : ℝ) ≤ K.θ ^ 4 * K.m (K.φ y))
    (hε : 24 * K.ε ≤ K.θ ^ 4) {w : Fin n} (hw : w ∈ K.V (K.φ z₀)) :
    ((K.opt E g y).card : ℝ) * K.p E g z₀ w ≤
      ∑ v ∈ K.opt E g y, K.p (insert y E) (Function.update g y v) z₀ w := by
  have hc := pow_pos K.hθ 4
  by_cases hal : K.alive E g z₀ w
  swap
  · unfold Ctx.p
    rw [if_neg hal, mul_zero]
    exact Finset.sum_nonneg fun v _ => (p_bounds K _ _ z₀ w).1
  obtain ⟨al1, al2⟩ := hal
  let N := (Finset.univ.filter (K.F.Adj z₀)).filter fun x => x ∈ K.U ∧ x ∉ E ∧ K.F.Adj x y
  let C : Fin n → Finset (Fin n) := fun x => (K.cand E g x).filter (K.T.Adj w)
  let bad : Fin n → Finset (Fin n) := fun x => (K.V (K.φ y)).filter fun b =>
    (((C x).filter (K.T.Adj b)).card : ℝ) < K.θ * (C x).card
  have hm := m_pos K (K.φ y)
  have hth4 : ∀ x, K.θ ^ 4 ≤ K.θ ^ (K.q E x + 1) := fun x =>
    pow_le_pow_of_le_one K.hθ.le (by linarith [K.hθ1]) (by have := q_le K E x; omega)
  have hB : ((N.biUnion bad).card : ℝ) ≤ 3 * (K.ε * K.m (K.φ y)) := by
    have h3 : ((N.biUnion bad).card : ℝ) ≤ ∑ x ∈ N, ((bad x).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    have h4 : ∑ x ∈ N, ((bad x).card : ℝ) ≤ ∑ _x ∈ N, K.ε * K.m (K.φ y) := by
      refine Finset.sum_le_sum fun x hx => ?_
      simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
      refine K.hfew x hx2 y hyU hx4 _ ((Finset.filter_subset _ _).trans (cand_sub K hx2))
        (le_trans ?_ (al2 x hx2 hx3 hx1))
      have h6 := m_pos K (K.φ x)
      exact mul_le_mul_of_nonneg_right (by linarith [hth4 x]) h6.le
    rw [Finset.sum_const, nsmul_eq_mul] at h4
    have h5 : (N.card : ℝ) ≤ 3 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (K.hF z₀)
    have h6 : 0 ≤ K.ε * K.m (K.φ y) := mul_nonneg K.hε.le hm.le
    nlinarith
  let G := (K.opt E g y).filter fun v => v ∈ C y ∧ v ∉ N.biUnion bad
  -- many good positions
  have hG : K.θ ^ 4 / 2 * (K.opt E g y).card ≤ G.card := by
    have h1 : (C y) \ (E.image g ∩ K.V (K.φ y)) ⊆
        G ∪ N.biUnion bad ∪ (K.avail E g y \ K.opt E g y) := by
      intro v hv
      rw [Finset.mem_sdiff, Finset.mem_inter, not_and] at hv
      obtain ⟨hv1, hv2⟩ := hv
      have hv3 : v ∈ K.cand E g y := (Finset.mem_filter.1 hv1).1
      have hv4 : v ∈ K.avail E g y :=
        Finset.mem_sdiff.2 ⟨hv3, fun h => hv2 h (cand_sub K hyU hv3)⟩
      by_cases h1 : v ∈ N.biUnion bad
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h1)
      by_cases h2 : v ∈ K.opt E g y
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨h2, hv1, h1⟩))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hv4, h2⟩)
    have h2 : ((C y).card : ℝ) - (E.image g ∩ K.V (K.φ y)).card ≤
        G.card + (N.biUnion bad).card + (K.avail E g y \ K.opt E g y).card := by
      have a1 := Finset.card_le_card h1
      have a2 := Finset.card_union_le (G ∪ N.biUnion bad) (K.avail E g y \ K.opt E g y)
      have a3 := Finset.card_union_le G (N.biUnion bad)
      have a4 := Finset.le_card_sdiff (E.image g ∩ K.V (K.φ y)) (C y)
      have a5 : (C y).card ≤ G.card + (N.biUnion bad).card + (K.avail E g y \ K.opt E g y).card +
        (E.image g ∩ K.V (K.φ y)).card := by omega
      have a6 : ((C y).card : ℝ) ≤ G.card + (N.biUnion bad).card +
        (K.avail E g y \ K.opt E g y).card + (E.image g ∩ K.V (K.φ y)).card := by exact_mod_cast a5
      linarith
    have h3 : ((K.avail E g y \ K.opt E g y).card : ℝ) ≤ 3 * K.ε * K.m (K.φ y) := by
      have a1 := opt_card K hyU hA
      have a2 : K.opt E g y ⊆ K.avail E g y := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset a2, Nat.cast_sub (Finset.card_le_card a2)]
      linarith
    have h4 := al2 y hyU hy hyz
    have h5 := mul_le_mul_of_nonneg_right (hth4 y) hm.le
    have h6 : ((K.opt E g y).card : ℝ) ≤ K.m (K.φ y) := by
      unfold Ctx.m
      exact_mod_cast Finset.card_le_card ((Finset.filter_subset _ _).trans (avail_sub K hyU))
    have h7 := mul_le_mul_of_nonneg_right hε hm.le
    have h8 := mul_le_mul_of_nonneg_left h6 (half_pos hc).le
    change K.θ ^ (K.q E y + 1) * K.m (K.φ y) ≤ ((C y).card : ℝ) at h4
    nlinarith
  have halive : ∀ v ∈ G, K.alive (insert y E) (Function.update g y v) z₀ w := by
    intro v hv
    obtain ⟨hv1, hv2, hv3⟩ := Finset.mem_filter.1 hv
    refine ⟨fun x hx hzx => ?_, fun x hx hxE hzx => ?_⟩
    · rcases Finset.mem_insert.1 hx with h | h
      · rw [h, Function.update_self]
        exact (Finset.mem_filter.1 hv2).2.symm
      · rw [upd hy h]
        exact al1 x h hzx
    · have hxE' : x ∉ E := fun h => hxE (Finset.mem_insert_of_mem h)
      have h1 := al2 x hx hxE' hzx
      rw [cand_step K E g x y v hy, q_step K E x y hy]
      split_ifs with hxy
      · have h2 : K.θ * (C x).card ≤ (((C x).filter (K.T.Adj v)).card : ℝ) := by
          by_contra hcon
          rw [not_le] at hcon
          refine hv3 (Finset.mem_biUnion.2 ⟨x, ?_, Finset.mem_filter.2 ⟨?_, hcon⟩⟩)
          · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hzx, hx, hxE', hxy⟩
          · exact cand_sub K hyU (Finset.mem_filter.1 hv2).1
        rw [Finset.filter_comm]
        refine le_trans ?_ h2
        rw [pow_succ, mul_comm (K.θ ^ _) K.θ, mul_assoc]
        exact mul_le_mul_of_nonneg_left h1 K.hθ.le
      · exact h1
  have hcard : ((K.U \ E).filter (K.F.Adj z₀)).card =
      ((K.U \ insert y E).filter (K.F.Adj z₀)).card + 1 := by
    have : (K.U \ insert y E).filter (K.F.Adj z₀) = ((K.U \ E).filter (K.F.Adj z₀)).erase y := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
      tauto
    rw [this]
    exact (Finset.card_erase_add_one (Finset.mem_filter.2
      ⟨Finset.mem_sdiff.2 ⟨hyU, hy⟩, hyz⟩)).symm
  have hpE : K.p E g z₀ w = (K.θ ^ 4 / 2) ^ ((K.U \ insert y E).filter (K.F.Adj z₀)).card *
      (K.θ ^ 4 / 2) := by
    unfold Ctx.p
    rw [if_pos ⟨al1, al2⟩, hcard, pow_succ]
  have hpow : 0 ≤ (K.θ ^ 4 / 2) ^ ((K.U \ insert y E).filter (K.F.Adj z₀)).card := by positivity
  calc ((K.opt E g y).card : ℝ) * K.p E g z₀ w
      = (K.θ ^ 4 / 2 * (K.opt E g y).card) *
        (K.θ ^ 4 / 2) ^ ((K.U \ insert y E).filter (K.F.Adj z₀)).card := by rw [hpE]; ring
    _ ≤ G.card * (K.θ ^ 4 / 2) ^ ((K.U \ insert y E).filter (K.F.Adj z₀)).card :=
        mul_le_mul_of_nonneg_right hG hpow
    _ = ∑ v ∈ G, K.p (insert y E) (Function.update g y v) z₀ w := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun v hv => ?_
        unfold Ctx.p
        rw [if_pos (halive v hv)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun v _ _ => (p_bounds K _ _ z₀ w).1

theorem pot2_step {Z : Finset (Fin n)} (hZ : K.Buf Z) {t : Fin r → ℕ} {E : Finset (Fin n)}
    {g : Fin n → Fin n}
    {y z₀ : Fin n} (hyU : y ∈ K.U) (hy : y ∉ E) (hz₀ : z₀ ∈ Z) (hyz : K.F.Adj z₀ y)
    (hA : ∀ x ∈ K.U, x ∉ E → K.ε * K.m (K.φ x) ≤ (K.avail E g x).card)
    (hE : 4 * ((E.image g ∩ K.V (K.φ y)).card : ℝ) ≤ K.θ ^ 4 * K.m (K.φ y))
    (hε : 24 * K.ε ≤ K.θ ^ 4) :
    ∑ v ∈ K.opt E g y, K.pot2 Z t (insert y E) (Function.update g y v) ≤
      (K.opt E g y).card * K.pot2 Z t E g := by
  unfold Ctx.pot2
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => ?_
  rw [← Finset.mul_sum, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases hi : K.φ z₀ = i
  · have hzm : z₀ ∈ Z.filter fun z => K.φ z = i := Finset.mem_filter.2 ⟨hz₀, hi⟩
    rw [← Finset.mul_prod_erase _ _ hzm]
    have h1 : ∀ v ∈ K.opt E g y, ∏ z ∈ Z.filter (fun z => K.φ z = i),
        (1 - K.p (insert y E) (Function.update g y v) z w / 2) =
        (1 - K.p (insert y E) (Function.update g y v) z₀ w / 2) *
          ∏ z ∈ (Z.filter fun z => K.φ z = i).erase z₀, (1 - K.p E g z w / 2) := by
      intro v _
      rw [← Finset.mul_prod_erase _ _ hzm]
      congr 1
      refine Finset.prod_congr rfl fun z hz => ?_
      rw [Finset.mem_erase, Finset.mem_filter] at hz
      rw [p_other K hZ hy hz₀ hyz hz.2.1 hz.1 v w]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.prod_nonneg fun z _ => by linarith [(p_bounds K E g z w).2])
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    have := p_avg K hZ hyU hy hz₀ hyz hA hE hε (hi ▸ hw)
    linarith
  · refine le_of_eq ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun v _ => Finset.prod_congr rfl fun z hz => ?_
    rw [Finset.mem_filter] at hz
    rw [p_other K hZ hy hz₀ hyz hz.1 (fun h => hi (h ▸ hz.2)) v w]

theorem floor_step {E : Finset (Fin n)} {g : Fin n → Fin n} {x y v : Fin n} (hyU : y ∈ K.U)
    (hy : y ∉ E) (hv : v ∈ K.opt E g y) (hx : x ∈ K.U) (hxE : x ∉ E) {a k k' : ℝ}
    (h : K.θ ^ K.q E x * a - k ≤ (K.avail E g x).card) (hk : 0 ≤ k) (hkk : k ≤ k')
    (hk1 : K.φ x = K.φ y → k + 1 ≤ k') :
    K.θ ^ K.q (insert y E) x * a - k' ≤
      (K.avail (insert y E) (Function.update g y v) x).card := by
  obtain ⟨hv1, hv2⟩ := Finset.mem_filter.1 hv
  rw [q_step K E x y hy]
  by_cases hxy : K.F.Adj x y
  · rw [if_pos hxy, avail_step_adj K E g x y v hy hxy]
    have h1 := hv2 x hx hxE hxy
    have h2 := mul_le_mul_of_nonneg_left h K.hθ.le
    have h3 : K.θ * k ≤ k := by nlinarith [K.hθ1, K.hθ]
    rw [pow_succ]
    nlinarith
  · rw [if_neg hxy, avail_step_not K E g x y v hy hxy]
    by_cases hc : K.φ x = K.φ y
    · have h1 := hk1 hc
      have h2 : ((K.avail E g x).card : ℝ) ≤ ((K.avail E g x).erase v).card + 1 := by
        have := Finset.pred_card_le_card_erase (s := K.avail E g x) (a := v)
        have h3 : (K.avail E g x).card ≤ ((K.avail E g x).erase v).card + 1 := by omega
        exact_mod_cast h3
      linarith
    · have h1 : v ∉ K.avail E g x := fun h1 =>
        Finset.disjoint_left.1 (K.hdis _ _ hc) (avail_sub K hx h1) (avail_sub K hyU hv1)
      rw [Finset.erase_eq_of_notMem h1]
      linarith

theorem image_cap {E : Finset (Fin n)} {g : Fin n → Fin n} (h : K.Ok E g) (i : Fin r) :
    (E.image g ∩ K.V i).card = (E.filter fun x => K.φ x = i).card := by
  have : E.image g ∩ K.V i = (E.filter fun x => K.φ x = i).image g := by
    ext b
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hb⟩
      refine ⟨x, ⟨hx, ?_⟩, rfl⟩
      by_contra hne
      exact Finset.disjoint_left.1 (K.hdis _ _ hne) (K.hL x (h.sub hx) (h.mem x hx)) hb
    · rintro ⟨x, ⟨hx, hi⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, hi ▸ K.hL x (h.sub hx) (h.mem x hx)⟩
  rw [this]
  refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
  exact h.inj a (Finset.mem_filter.1 ha).1 b (Finset.mem_filter.1 hb).1 hab

theorem th_q (E : Finset (Fin n)) (x : Fin n) :
    K.θ ^ 3 ≤ K.θ ^ K.q E x ∧ K.θ ^ K.q E x ≤ 1 :=
  ⟨th_pow K (q_le K E x), pow_le_one₀ K.hθ.le (by linarith [K.hθ1])⟩

/-- Neighbors of the buffer. -/
def Ctx.W (Z : Finset (Fin n)) : Finset (Fin n) := K.U.filter fun y => ∃ z ∈ Z, K.F.Adj z y

theorem opt_big {E : Finset (Fin n)} {g : Fin n → Fin n} {y : Fin n} (hyU : y ∈ K.U)
    (hy : y ∉ E) {c lam : ℝ} (hlam : 1 ≤ lam) (hc : 6 * lam ^ 3 * K.ε ≤ c)
    (hA : ∀ x ∈ K.U, x ∉ E → c * K.m (K.φ x) ≤ (K.avail E g x).card) :
    (∀ x ∈ K.U, x ∉ E → K.ε * K.m (K.φ x) ≤ (K.avail E g x).card) ∧ (K.opt E g y).Nonempty ∧
      3 * lam ^ 3 * K.ε * K.m (K.φ y) ≤ (K.opt E g y).card ∧ K.opt E g y ⊆ K.V (K.φ y) := by
  have h1 : (1 : ℝ) ≤ lam ^ 3 := one_le_pow₀ hlam
  have h2 : K.ε ≤ lam ^ 3 * K.ε := by nlinarith [K.hε]
  have hA' : ∀ x ∈ K.U, x ∉ E → K.ε * K.m (K.φ x) ≤ (K.avail E g x).card := fun x hx hxE =>
    (mul_le_mul_of_nonneg_right (by nlinarith [K.hε]) (m_pos K _).le).trans (hA x hx hxE)
  have hm := m_pos K (K.φ y)
  have h3 := opt_card K hyU hA'
  have h4 := hA y hyU hy
  have h5 := mul_le_mul_of_nonneg_right hc hm.le
  have h6 := mul_le_mul_of_nonneg_right h2 hm.le
  have h7 : 3 * lam ^ 3 * K.ε * K.m (K.φ y) ≤ (K.opt E g y).card := by nlinarith
  refine ⟨hA', ?_, h7, (Finset.filter_subset _ _).trans (avail_sub K hyU)⟩
  rw [← Finset.card_pos]
  have h8 : 0 < 3 * lam ^ 3 * K.ε * K.m (K.φ y) := by
    have := K.hε
    positivity
  exact_mod_cast h8.trans_le h7

theorem phase1 {Z : Finset (Fin n)} (hZ : K.Buf Z) {β lam ζ c : ℝ} {s t : Fin r → ℕ}
    (hlam : 1 ≤ lam) (hβ : K.ε ≤ K.θ ^ 3 * β) (hε : 24 * K.ε ≤ K.θ ^ 4) (hζ : 0 ≤ ζ)
    (hω : ∀ i, 4 * (((K.W Z).filter fun x => K.φ x = i).card : ℝ) ≤ K.θ ^ 4 * K.m i)
    (hfl : ∀ i, c * K.m i + ((K.W Z).filter fun x => K.φ x = i).card ≤ K.θ ^ 3 * (ζ * K.m i))
    (hc : 6 * lam ^ 3 * K.ε ≤ c) (P : ℝ) :
    ∀ (k : ℕ) (E : Finset (Fin n)) (g : Fin n → Fin n), (K.W Z \ E).card = k → K.Ok E g →
      E ⊆ K.W Z →
      (∀ x ∈ K.U, x ∉ E → K.θ ^ K.q E x * (ζ * K.m (K.φ x)) -
        (E.filter fun u => K.φ u = K.φ x).card ≤ (K.avail E g x).card) →
      K.pot β lam s E g + K.pot2 Z t E g ≤ P →
      ∃ g', K.Ok (K.W Z) g' ∧
        (∀ x ∈ K.U, x ∉ K.W Z → c * K.m (K.φ x) ≤ (K.avail (K.W Z) g' x).card) ∧
        K.pot β lam s (K.W Z) g' + K.pot2 Z t (K.W Z) g' ≤ P := by
  have hfloor : ∀ E g, E ⊆ K.W Z → (∀ x ∈ K.U, x ∉ E → K.θ ^ K.q E x * (ζ * K.m (K.φ x)) -
        (E.filter fun u => K.φ u = K.φ x).card ≤ (K.avail E g x).card) →
        ∀ x ∈ K.U, x ∉ E → c * K.m (K.φ x) ≤ (K.avail E g x).card := by
    intro E g hE h x hx hxE
    have h1 := h x hx hxE
    have h2 := hfl (K.φ x)
    have h3 : ((E.filter fun u => K.φ u = K.φ x).card : ℝ) ≤
        ((K.W Z).filter fun u => K.φ u = K.φ x).card := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hE)
    have h4 := mul_le_mul_of_nonneg_right (th_q K E x).1 (mul_nonneg hζ (m_pos K (K.φ x)).le)
    linarith
  intro k
  induction k with
  | zero =>
    intro E g hk hok hE hf hP
    have : E = K.W Z := Finset.Subset.antisymm hE
      (Finset.sdiff_eq_empty_iff_subset.1 (Finset.card_eq_zero.1 hk))
    subst this
    exact ⟨g, hok, hfloor _ g hE hf, hP⟩
  | succ k ih =>
    intro E g hk hok hE hf hP
    obtain ⟨y, hyy⟩ := Finset.card_pos.1 (by rw [hk]; omega : 0 < (K.W Z \ E).card)
    obtain ⟨hyW, hy⟩ := Finset.mem_sdiff.1 hyy
    obtain ⟨hyU, z₀, hz₀, hyz⟩ := Finset.mem_filter.1 hyW
    obtain ⟨hA, hne, hbig, hsub⟩ := opt_big K hyU hy hlam hc (hfloor E g hE hf)
    have h1 := pot_step K (s := s) (g := g) hyU hy hlam hβ _ hsub hbig
    have h2 := pot2_step K hZ (t := t) (g := g) hyU hy hz₀ hyz hA (by
      rw [image_cap K hok]
      refine le_trans ?_ (hω (K.φ y))
      have h3 : ((E.filter fun u => K.φ u = K.φ y).card : ℝ) ≤
          ((K.W Z).filter fun u => K.φ u = K.φ y).card := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hE)
      linarith) hε
    obtain ⟨v, hv, hvP⟩ := Finset.exists_le_of_sum_le hne (show
      ∑ v ∈ K.opt E g y, (K.pot β lam s (insert y E) (Function.update g y v) +
        K.pot2 Z t (insert y E) (Function.update g y v)) ≤
      ∑ _v ∈ K.opt E g y, (K.pot β lam s E g + K.pot2 Z t E g) by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add]
        exact add_le_add h1 h2)
    refine ih (insert y E) (Function.update g y v) ?_
      (ok_step K hok hyU hy (Finset.mem_filter.1 hv).1) (Finset.insert_subset hyW hE) ?_
      (hvP.trans hP)
    · have : K.W Z \ insert y E = (K.W Z \ E).erase y := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
        tauto
      rw [this, Finset.card_erase_of_mem hyy, hk]
      rfl
    · intro x hx hxE
      have hxE' : x ∉ E := fun h => hxE (Finset.mem_insert_of_mem h)
      refine floor_step K hyU hy hv hx hxE' (hf x hx hxE') (Nat.cast_nonneg _) ?_ ?_
      · exact_mod_cast Finset.card_le_card
          (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
      · intro hxy
        rw [Finset.filter_insert, if_pos hxy.symm, Finset.card_insert_of_notMem (by simp [hy])]
        push_cast
        exact le_rfl

theorem fail_lt {β lam : ℝ} {s : Fin r → ℕ} {E : Finset (Fin n)} {g : Fin n → Fin n}
    (hlam : 1 ≤ lam) (hP : K.pot β lam s E g < 1) {i : Fin r} {Y : Finset (Fin n)}
    (hY : Y ⊆ K.V i) (hYc : β * K.m i ≤ Y.card) : K.fail E g i Y < s i := by
  have hl0 : (0 : ℝ) < lam := by linarith
  by_contra hcon
  rw [not_lt] at hcon
  have hnn : ∀ (i : Fin r) (Y : Finset (Fin n)),
      0 ≤ lam ^ K.fail E g i Y * 2 ^ K.rem E i / lam ^ s i := fun i Y => by positivity
  have h1 : lam ^ K.fail E g i Y * 2 ^ K.rem E i / lam ^ s i ≤ K.pot β lam s E g := by
    unfold Ctx.pot
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => ∑ Y ∈ (K.V i).powerset.filter (fun Y => β * K.m i ≤ (Y.card : ℝ)),
        lam ^ K.fail E g i Y * 2 ^ K.rem E i / lam ^ s i)
      (fun j _ => Finset.sum_nonneg fun Y _ => hnn j Y) (Finset.mem_univ i))
    exact Finset.single_le_sum
      (f := fun Y => lam ^ K.fail E g i Y * 2 ^ K.rem E i / lam ^ s i) (fun Y _ => hnn i Y)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hY, hYc⟩)
  have h2 : lam ^ s i ≤ lam ^ K.fail E g i Y * 2 ^ K.rem E i :=
    (pow_le_pow_right₀ hlam hcon).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  have h3 : 1 ≤ lam ^ K.fail E g i Y * 2 ^ K.rem E i / lam ^ s i :=
    (one_le_div (by positivity)).2 h2
  linarith

theorem free_card {E : Finset (Fin n)} {g : Fin n → Fin n} (h : K.Ok E g) (i : Fin r) :
    (K.V i \ E.image g).card = ((K.U \ E).filter fun x => K.φ x = i).card := by
  have h1 := image_cap K h i
  have h2 := Finset.card_sdiff_add_card_inter (K.V i) (E.image g)
  rw [Finset.inter_comm, h1, ← K.hsize i] at h2
  have h3 : (K.U \ E).filter (fun x => K.φ x = i) =
      (K.U.filter fun x => K.φ x = i) \ (E.filter fun x => K.φ x = i) := by
    ext a
    simp only [Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [h3, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ h.sub)]
  omega

/-- The queue stays small. -/
theorem queue_lt {Z : Finset (Fin n)} (hZU : Z ⊆ K.U) {β lam τ : ℝ} {s : Fin r → ℕ}
    {E Q : Finset (Fin n)} {g : Fin n → Fin n} (hok : K.Ok E g)
    (hlam : 1 ≤ lam) (hP : K.pot β lam s E g < 1) (hτ : τ ≤ K.θ ^ 3 * β)
    (hZβ : ∀ i, β * K.m i + s i ≤ (Z.filter fun x => K.φ x = i).card)
    (hQU : Q ⊆ K.U) (hEZ : ∀ z ∈ Z, z ∈ E → z ∈ Q)
    (hlow : ∀ x ∈ Q, ((K.avail E g x).card : ℝ) < τ * K.m (K.φ x)) (i : Fin r)
    (hQ : (Q.filter fun x => K.φ x = i).card ≤ s i) : (Q.filter fun x => K.φ x = i).card < s i := by
  have hY : β * K.m i ≤ (K.V i \ E.image g).card := by
    rw [free_card K hok i]
    have h1 : (Z.filter fun x => K.φ x = i).card ≤
        ((K.U \ E).filter fun x => K.φ x = i).card + (Q.filter fun x => K.φ x = i).card := by
      refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      by_cases h : z ∈ E
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hEZ z hz1 h, hz2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2
          ⟨Finset.mem_sdiff.2 ⟨hZU hz1, h⟩, hz2⟩)
    have h2 : ((Z.filter fun x => K.φ x = i).card : ℝ) ≤
        ((K.U \ E).filter fun x => K.φ x = i).card + s i := by exact_mod_cast h1.trans (by omega)
    linarith [hZβ i]
  refine lt_of_le_of_lt ?_ (fail_lt K hlam hP Finset.sdiff_subset hY)
  unfold Ctx.fail
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
  refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hQU hx1, hx2⟩, ?_⟩
  have h1 : ((K.cand E g x ∩ (K.V i \ E.image g)).card : ℝ) ≤ (K.avail E g x).card := by
    refine Nat.cast_le.2 (Finset.card_le_card fun b hb => ?_)
    obtain ⟨hb1, hb2⟩ := Finset.mem_inter.1 hb
    exact Finset.mem_sdiff.2 ⟨hb1, (Finset.mem_sdiff.1 hb2).2⟩
  have h2 := hlow x hx1
  rw [hx2] at h2
  have h3 := mul_le_mul_of_nonneg_right hτ (m_pos K i).le
  have h4 := mul_le_mul_of_nonneg_left hY (pow_pos K.hθ 3).le
  have h5 := mul_le_mul_of_nonneg_right (th_q K E x).1
    (Nat.cast_nonneg (α := ℝ) (K.V i \ E.image g).card)
  linarith

theorem phase2 {Z : Finset (Fin n)} (hZU : Z ⊆ K.U) {β lam τ : ℝ} {s : Fin r → ℕ}
    (hlam : 1 ≤ lam) (hβ : K.ε ≤ K.θ ^ 3 * β) (hτ0 : 0 < τ) (hτ : τ ≤ K.θ ^ 3 * β)
    (hs : ∀ i, (s i : ℝ) ≤ K.θ ^ 3 * τ / 4 * K.m i) (hc : 6 * lam ^ 3 * K.ε ≤ K.θ ^ 3 * τ / 4)
    (hm : ∀ i, 2 ≤ K.θ ^ 3 * (τ * K.m i))
    (hZβ : ∀ i, β * K.m i + s i ≤ (Z.filter fun x => K.φ x = i).card) (g₁ : Fin n → Fin n) :
    ∀ (k : ℕ) (E Q : Finset (Fin n)) (g : Fin n → Fin n),
      2 * (K.U \ E).card + (K.U \ Q).card = k → K.Ok E g → K.W Z ⊆ E →
      (∀ x ∈ K.W Z, g x = g₁ x) → Q ⊆ K.U → (∀ z ∈ Z, z ∈ E → z ∈ Q) →
      (∀ x ∈ Q, ((K.avail E g x).card : ℝ) < τ * K.m (K.φ x)) →
      (∀ x ∈ K.U, x ∉ E → K.θ ^ K.q E x * (τ / 2 * K.m (K.φ x)) -
        ((Q ∩ E).filter fun u => K.φ u = K.φ x).card ≤ (K.avail E g x).card) →
      (∀ i, (Q.filter fun x => K.φ x = i).card < s i) → K.pot β lam s E g < 1 →
      ∃ (E Q : Finset (Fin n)) (g : Fin n → Fin n), K.Ok E g ∧ K.W Z ⊆ E ∧
        (∀ x ∈ K.W Z, g x = g₁ x) ∧ (∀ z ∈ Z, z ∈ E → z ∈ Q) ∧
        (∀ i, (Q.filter fun x => K.φ x = i).card < s i) ∧ K.pot β lam s E g < 1 ∧
        (∀ x ∈ K.U, x ∉ E → x ∈ Z ∧ τ * K.m (K.φ x) ≤ (K.avail E g x).card) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro E Q g hk hok hWE hag hQU hEZ hlow hfl hcnt hP
  have hA : ∀ x ∈ K.U, x ∉ E → K.θ ^ 3 * τ / 4 * K.m (K.φ x) ≤ (K.avail E g x).card := by
    intro x hx hxE
    have h1 := hfl x hx hxE
    have h2 : (((Q ∩ E).filter fun u => K.φ u = K.φ x).card : ℝ) ≤ s (K.φ x) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset_filter _
        Finset.inter_subset_left)).trans (hcnt (K.φ x)).le
    have h3 := hs (K.φ x)
    have h4 := mul_le_mul_of_nonneg_right (th_q K E x).1
      (mul_nonneg (half_pos hτ0).le (m_pos K (K.φ x)).le)
    linarith
  have hstep : ∀ y ∈ K.U, y ∉ E → ∃ v ∈ K.opt E g y,
      K.pot β lam s (insert y E) (Function.update g y v) < 1 := by
    intro y hyU hy
    obtain ⟨_, hne, hbig, hsub⟩ := opt_big K hyU hy hlam hc hA
    have h1 := pot_step K (s := s) (g := g) hyU hy hlam hβ _ hsub hbig
    obtain ⟨v, hv, hvP⟩ := Finset.exists_le_of_sum_le hne (show
      ∑ v ∈ K.opt E g y, K.pot β lam s (insert y E) (Function.update g y v) ≤
      ∑ _v ∈ K.opt E g y, K.pot β lam s E g by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact h1)
    exact ⟨v, hv, hvP.trans_lt hP⟩
  have hdec : ∀ y ∈ K.U, y ∉ E → (K.U \ insert y E).card < (K.U \ E).card := by
    intro y hyU hy
    refine Finset.card_lt_card ⟨Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert _ _), ?_⟩
    intro h
    exact (Finset.mem_sdiff.1 (h (Finset.mem_sdiff.2 ⟨hyU, hy⟩))).2 (Finset.mem_insert_self _ _)
  by_cases h1 : ∃ x ∈ K.U, x ∉ E ∧ x ∉ Q ∧ ((K.avail E g x).card : ℝ) < τ * K.m (K.φ x)
  · obtain ⟨x, hx, hxE, hxQ, hxl⟩ := h1
    have hint : insert x Q ∩ E = Q ∩ E := by
      rw [Finset.insert_inter_of_notMem hxE]
    have hlow' : ∀ u ∈ insert x Q, ((K.avail E g u).card : ℝ) < τ * K.m (K.φ u) := by
      intro u hu
      rcases Finset.mem_insert.1 hu with h | h
      · rw [h]
        exact hxl
      · exact hlow u h
    have hQU' : insert x Q ⊆ K.U := Finset.insert_subset hx hQU
    have hEZ' : ∀ z ∈ Z, z ∈ E → z ∈ insert x Q := fun z hz hzE =>
      Finset.mem_insert_of_mem (hEZ z hz hzE)
    refine ih _ ?_ E (insert x Q) g rfl hok hWE hag hQU' hEZ' hlow' (by rw [hint]; exact hfl)
      ?_ hP
    · have : (K.U \ insert x Q).card < (K.U \ Q).card := by
        refine Finset.card_lt_card
          ⟨Finset.sdiff_subset_sdiff le_rfl (Finset.subset_insert _ _), ?_⟩
        intro h
        exact (Finset.mem_sdiff.1 (h (Finset.mem_sdiff.2 ⟨hx, hxQ⟩))).2
          (Finset.mem_insert_self _ _)
      omega
    · intro i
      refine queue_lt K hZU hok hlam hP hτ hZβ hQU' hEZ' hlow' i ?_
      rw [Finset.filter_insert]
      split_ifs
      · exact (Finset.card_insert_le _ _).trans (hcnt i)
      · exact (hcnt i).le
  push Not at h1
  by_cases h2 : ∃ y ∈ Q, y ∉ E
  · obtain ⟨y, hyQ, hy⟩ := h2
    have hyU := hQU hyQ
    obtain ⟨v, hv, hvP⟩ := hstep y hyU hy
    have := hdec y hyU hy
    refine ih _ ?_ (insert y E) Q (Function.update g y v) rfl
      (ok_step K hok hyU hy (Finset.mem_filter.1 hv).1) (hWE.trans (Finset.subset_insert _ _))
      (fun x hx => by rw [upd hy (hWE hx)]; exact hag x hx) hQU ?_ ?_ ?_ hcnt hvP
    · omega
    · intro z hz hzE
      rcases Finset.mem_insert.1 hzE with h | h
      · rw [h]
        exact hyQ
      · exact hEZ z hz h
    · intro x hx
      refine lt_of_le_of_lt ?_ (hlow x hx)
      exact_mod_cast Finset.card_le_card (avail_mono K E g x y v hy)
    · intro x hx hxE
      have hxE' : x ∉ E := fun h => hxE (Finset.mem_insert_of_mem h)
      refine floor_step K hyU hy hv hx hxE' (hfl x hx hxE') (Nat.cast_nonneg _) ?_ ?_
      · exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.inter_subset_inter le_rfl (Finset.subset_insert _ _)))
      · intro hxy
        rw [Finset.inter_insert_of_mem hyQ, Finset.filter_insert, if_pos hxy.symm,
          Finset.card_insert_of_notMem (by simp [hy])]
        push_cast
        exact le_rfl
  push Not at h2
  by_cases h3 : ∃ y ∈ K.U, y ∉ E ∧ y ∉ Z
  · obtain ⟨y, hyU, hy, hyZ⟩ := h3
    obtain ⟨v, hv, hvP⟩ := hstep y hyU hy
    have := hdec y hyU hy
    refine ih _ ?_ (insert y E) Q (Function.update g y v) rfl
      (ok_step K hok hyU hy (Finset.mem_filter.1 hv).1) (hWE.trans (Finset.subset_insert _ _))
      (fun x hx => by rw [upd hy (hWE hx)]; exact hag x hx) hQU ?_ ?_ ?_ hcnt hvP
    · omega
    · intro z hz hzE
      rcases Finset.mem_insert.1 hzE with h | h
      · exact absurd (h ▸ hz) hyZ
      · exact hEZ z hz h
    · intro x hx
      refine lt_of_le_of_lt ?_ (hlow x hx)
      exact_mod_cast Finset.card_le_card (avail_mono K E g x y v hy)
    · intro x hx hxE
      have hxE' : x ∉ E := fun h => hxE (Finset.mem_insert_of_mem h)
      have hτm : 0 < τ * K.m (K.φ x) := mul_pos hτ0 (m_pos K _)
      have h4 := floor_step K hyU hy hv hx hxE' (a := τ * K.m (K.φ x)) (k := 0) (k' := 1) (by
        have h5 := h1 x hx hxE' (fun h => hxE' (h2 x h))
        have h6 := mul_le_mul_of_nonneg_right (th_q K E x).2 hτm.le
        linarith) le_rfl zero_le_one (fun _ => by norm_num)
      have h5 := mul_le_mul_of_nonneg_right (th_q K (insert y E) x).1 hτm.le
      have h6 := hm (K.φ x)
      have h7 : (0 : ℝ) ≤ ((Q ∩ insert y E).filter fun u => K.φ u = K.φ x).card :=
        Nat.cast_nonneg _
      nlinarith
  push Not at h3
  exact ⟨E, Q, g, hok, hWE, hag, hEZ, hcnt, hP, fun x hx hxE =>
    ⟨h3 x hx hxE, h1 x hx hxE fun h => hxE (h2 x h)⟩⟩

theorem hits {Z : Finset (Fin n)} (hZ : K.Buf Z) {t : Fin r → ℕ} {g : Fin n → Fin n}
    (hP : K.pot2 Z t (K.W Z) g < 1) {i : Fin r} {w : Fin n} (hw : w ∈ K.V i) :
    t i < ((Z.filter fun z => K.φ z = i).filter fun z => w ∈ K.cand (K.W Z) g z).card := by
  have hnn : ∀ (i : Fin r) (w : Fin n), (0 : ℝ) ≤ 2 ^ t i *
      ∏ z ∈ Z.filter (fun z => K.φ z = i), (1 - K.p (K.W Z) g z w / 2) := fun i w =>
    mul_nonneg (by positivity)
      (Finset.prod_nonneg fun z _ => by linarith [(p_bounds K (K.W Z) g z w).2])
  have h1 : (2 : ℝ) ^ t i *
      ∏ z ∈ Z.filter (fun z => K.φ z = i), (1 - K.p (K.W Z) g z w / 2) < 1 := by
    refine lt_of_le_of_lt ?_ hP
    unfold Ctx.pot2
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i => ∑ w ∈ K.V i, (2 : ℝ) ^ t i *
        ∏ z ∈ Z.filter (fun z => K.φ z = i), (1 - K.p (K.W Z) g z w / 2))
      (fun j _ => Finset.sum_nonneg fun w _ => hnn j w) (Finset.mem_univ i))
    exact Finset.single_le_sum
      (f := fun w => (2 : ℝ) ^ t i *
        ∏ z ∈ Z.filter (fun z => K.φ z = i), (1 - K.p (K.W Z) g z w / 2))
      (fun w _ => hnn i w) hw
  have h2 : ∀ z ∈ Z.filter (fun z => K.φ z = i), (1 - K.p (K.W Z) g z w / 2) =
      if w ∈ K.cand (K.W Z) g z then (1 / 2 : ℝ) else 1 := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    have hin : ∀ y ∈ K.U, K.F.Adj z y → y ∈ K.W Z := fun y hy hzy =>
      Finset.mem_filter.2 ⟨hy, z, hz1, hzy⟩
    have h3 : (K.U \ K.W Z).filter (K.F.Adj z) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun y hy hzy => ?_
      exact (Finset.mem_sdiff.1 hy).2 (hin y (Finset.mem_sdiff.1 hy).1 hzy)
    have h4 : K.alive (K.W Z) g z w ↔ w ∈ K.cand (K.W Z) g z := by
      unfold Ctx.alive Ctx.cand
      rw [Finset.mem_filter, hZ.full z hz1, hz2]
      exact ⟨fun h => ⟨hw, h.1⟩, fun h => ⟨h.2, fun y hy hyE hzy => absurd (hin y hy hzy) hyE⟩⟩
    unfold Ctx.p
    rw [h3, Finset.card_empty, pow_zero]
    simp only [h4]
    split_ifs <;> norm_num
  rw [Finset.prod_congr rfl h2, ← Finset.prod_filter, Finset.prod_const] at h1
  by_contra hcon
  rw [not_lt] at hcon
  have h5 : (2 : ℝ) ^ ((Z.filter fun z => K.φ z = i).filter
      fun z => w ∈ K.cand (K.W Z) g z).card ≤ 2 ^ t i :=
    pow_le_pow_right₀ (by norm_num) hcon
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity :
    (0 : ℝ) ≤ (1 / 2) ^ ((Z.filter fun z => K.φ z = i).filter
      fun z => w ∈ K.cand (K.W Z) g z).card)
  rw [← mul_pow] at h6
  norm_num at h6
  norm_num at h1
  linarith

/-- Marriage theorem for one cluster. -/
theorem hall {n : ℕ} (X W : Finset (Fin n)) (A : Fin n → Finset (Fin n)) (s : ℕ) (b : ℝ)
    (hb : 0 < b) (hc : X.card = W.card) (hA : ∀ x ∈ X, A x ⊆ W) (h1 : ∀ x ∈ X, s ≤ (A x).card)
    (h2 : ∀ w ∈ W, b ≤ (X.filter fun x => w ∈ A x).card)
    (h3 : ∀ S ⊆ X, ∀ Y ⊆ W, s ≤ S.card → b ≤ Y.card → ∃ x ∈ S, ∃ w ∈ Y, w ∈ A x) :
    ∃ f : Fin n → Fin n, (∀ x ∈ X, f x ∈ A x) ∧ ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y := by
  have key : ∀ S ⊆ X, S.card ≤ (S.biUnion A).card := by
    intro S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    by_cases hs : S.card ≤ s
    · exact hs.trans ((h1 x (hS hx)).trans
        (Finset.card_le_card (Finset.subset_biUnion_of_mem A hx)))
    have hN : S.biUnion A ⊆ W := Finset.biUnion_subset.2 fun x hx => hA x (hS hx)
    have hY : (W \ S.biUnion A).card + (S.biUnion A).card = W.card :=
      Finset.card_sdiff_add_card_eq_card hN
    have hYb : ((W \ S.biUnion A).card : ℝ) < b := by
      by_contra hcon
      rw [not_lt] at hcon
      obtain ⟨x, hx, w, hw, hwx⟩ := h3 S hS _ Finset.sdiff_subset (by omega) hcon
      exact (Finset.mem_sdiff.1 hw).2 (Finset.mem_biUnion.2 ⟨x, hx, hwx⟩)
    rcases (W \ S.biUnion A).eq_empty_or_nonempty with h0 | ⟨w, hw⟩
    · rw [h0, Finset.card_empty] at hY
      have := Finset.card_le_card hS
      omega
    · obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
      have h4 := h2 w hw1
      have h5 : (X.filter fun x => w ∈ A x).card + S.card ≤ X.card := by
        rw [← Finset.card_union_of_disjoint]
        · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) hS)
        · rw [Finset.disjoint_left]
          exact fun x hx hxS => hw2 (Finset.mem_biUnion.2 ⟨x, hxS, (Finset.mem_filter.1 hx).2⟩)
      have h6 : (W \ S.biUnion A).card < (X.filter fun x => w ∈ A x).card := by
        exact_mod_cast hYb.trans_le h4
      omega
  obtain ⟨f, hf, hfA⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun x : X => A x.1)).1 (by
      intro S
      have h := key (S.map (Function.Embedding.subtype _)) (by
        intro x hx
        obtain ⟨y, _, rfl⟩ := Finset.mem_map.1 hx
        exact y.2)
      rw [Finset.card_map] at h
      refine h.trans (Finset.card_le_card fun w hw => ?_)
      obtain ⟨x, hx, hwx⟩ := Finset.mem_biUnion.1 hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      exact Finset.mem_biUnion.2 ⟨y, hy, hwx⟩)
  refine ⟨fun x => if h : x ∈ X then f ⟨x, h⟩ else x, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
  · simp only [dif_pos hx]
    exact hfA ⟨x, hx⟩
  · simp only [dif_pos hx, dif_pos hy] at hxy
    exact congrArg Subtype.val (hf hxy)

/-- The embedding procedure. -/
theorem embed {Z : Finset (Fin n)} (hZ : K.Buf Z) {β lam τ ζ : ℝ} {s t : Fin r → ℕ}
    (hlam : 1 ≤ lam) (hβ0 : 0 < β) (hβ : K.ε ≤ K.θ ^ 3 * β) (hε : 24 * K.ε ≤ K.θ ^ 4)
    (hτ0 : 0 < τ)
    (hτ : τ ≤ K.θ ^ 3 * β) (hτζ : τ ≤ K.θ ^ 3 * ζ) (hζ : 0 < ζ) (hL : ∀ u ∈ K.U, ζ * K.m (K.φ u) ≤ (K.L u).card)
    (hω : ∀ i, 4 * (((K.W Z).filter fun x => K.φ x = i).card : ℝ) ≤ K.θ ^ 4 * K.m i)
    (hω2 : ∀ i, 2 * (((K.W Z).filter fun x => K.φ x = i).card : ℝ) ≤ K.θ ^ 3 * (ζ * K.m i))
    (hs : ∀ i, (s i : ℝ) ≤ K.θ ^ 3 * τ / 4 * K.m i) (hs0 : ∀ i, 0 < s i)
    (hc : 6 * lam ^ 3 * K.ε ≤ K.θ ^ 3 * τ / 4)
    (hm : ∀ i, 2 ≤ K.θ ^ 3 * (τ * K.m i))
    (hZβ : ∀ i, β * K.m i + s i ≤ (Z.filter fun x => K.φ x = i).card)
    (ht : ∀ i, β * K.m i + s i ≤ t i + 1)
    (hP : K.pot β lam s ∅ id + K.pot2 Z t ∅ id < 1) :
    ∃ g : Fin n → Fin n, (∀ u ∈ K.U, g u ∈ K.L u) ∧
      (∀ u ∈ K.U, ∀ v ∈ K.U, g u = g v → u = v) ∧
      (∀ u ∈ K.U, ∀ v ∈ K.U, K.F.Adj u v → K.T.Adj (g u) (g v)) := by
  have h3le : K.θ ^ 3 ≤ 1 := pow_le_one₀ K.hθ.le (by linarith [K.hθ1])
  have h3pos := pow_pos K.hθ 3
  have hpotnn : ∀ E g, 0 ≤ K.pot β lam s E g := fun E g =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun Y _ => by positivity
  have hpot2nn : ∀ E g, 0 ≤ K.pot2 Z t E g := fun E g =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun w _ => mul_nonneg (by positivity)
      (Finset.prod_nonneg fun z _ => by linarith [(p_bounds K E g z w).2])
  -- first phase
  obtain ⟨g₁, hok1, hfl1, hP1⟩ := phase1 K hZ (β := β) (lam := lam) (ζ := ζ)
    (c := K.θ ^ 3 * ζ / 2) (s := s) (t := t) hlam hβ hε hζ.le hω
    (fun i => by linarith [hω2 i])
    (hc.trans (by nlinarith)) _ _ ∅ id rfl
    ⟨Finset.empty_subset _, by simp, by simp, by simp⟩ (Finset.empty_subset _) (by
      intro x hx _
      have h1 : K.avail ∅ id x = K.L x := by
        unfold Ctx.avail Ctx.cand
        simp
      have h2 : K.q ∅ x = 0 := by
        unfold Ctx.q
        simp
      rw [h1, h2]
      simpa using hL x hx) le_rfl
  have hP1a : K.pot β lam s (K.W Z) g₁ < 1 := by
    linarith [hpot2nn (K.W Z) g₁]
  have hP1b : K.pot2 Z t (K.W Z) g₁ < 1 := by
    linarith [hpotnn (K.W Z) g₁]
  have hZW : ∀ z ∈ Z, z ∉ K.W Z := by
    intro z hz h
    obtain ⟨_, z', hz', h⟩ := Finset.mem_filter.1 h
    exact hZ.indep z' hz' z hz h
  -- second phase
  obtain ⟨E, Q, g, hok, hWE, hag, hEZ, hcnt, hP2, hfin⟩ := phase2 K hZ.sub hlam hβ hτ0 hτ hs hc hm
    hZβ g₁ _ (K.W Z) ∅ g₁ rfl hok1 le_rfl (fun _ _ => rfl) (Finset.empty_subset _)
    (fun z hz h => absurd h (hZW z hz)) (by simp) (by
      intro x hx hxE
      have h1 := hfl1 x hx hxE
      have h2 := (th_q K (K.W Z) x).2
      have h5 : K.θ ^ K.q (K.W Z) x * (τ / 2 * K.m (K.φ x)) ≤
          K.θ ^ 3 * ζ / 2 * K.m (K.φ x) := by
        have h6 := mul_le_mul_of_nonneg_right h2 (mul_pos (half_pos hτ0) (m_pos K (K.φ x))).le
        have h7 := mul_le_mul_of_nonneg_right hτζ (m_pos K (K.φ x)).le
        linarith
      simpa using h5.trans h1) (by simpa using hs0) hP1a
  -- marriage theorem in each cluster
  have hav : ∀ x ∈ K.U, x ∉ E → K.avail E g x ⊆ K.V (K.φ x) \ E.image g := fun x hx _ b hb =>
    Finset.mem_sdiff.2 ⟨avail_sub K hx hb, (Finset.mem_sdiff.1 hb).2⟩
  have hhall : ∀ i, ∃ f : Fin n → Fin n,
      (∀ x ∈ (K.U \ E).filter (fun x => K.φ x = i), f x ∈ K.avail E g x) ∧
      ∀ x ∈ (K.U \ E).filter (fun x => K.φ x = i), ∀ y ∈ (K.U \ E).filter (fun x => K.φ x = i),
        f x = f y → x = y := by
    intro i
    have hmem : ∀ x ∈ (K.U \ E).filter (fun x => K.φ x = i), x ∈ K.U ∧ x ∉ E ∧ K.φ x = i := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact ⟨(Finset.mem_sdiff.1 h1).1, (Finset.mem_sdiff.1 h1).2, h2⟩
    have hmi := m_pos K i
    refine hall _ (K.V i \ E.image g) (K.avail E g) (s i) (β * K.m i) (mul_pos hβ0 hmi)
      (free_card K hok i).symm ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := hmem x hx
      exact h3 ▸ hav x h1 h2
    · intro x hx
      obtain ⟨h1, h2, h3⟩ := hmem x hx
      have h4 := (hfin x h1 h2).2
      rw [h3] at h4
      have h5 := hs i
      have h6 : K.θ ^ 3 * τ / 4 * K.m i ≤ τ * K.m i :=
        mul_le_mul_of_nonneg_right (by nlinarith) hmi.le
      exact_mod_cast h5.trans (h6.trans h4)
    · intro w hw
      obtain ⟨hw1, hw2⟩ := Finset.mem_sdiff.1 hw
      have h1 := hits K hZ hP1b hw1
      have h2 : ((Z.filter fun z => K.φ z = i).filter fun z => w ∈ K.cand (K.W Z) g₁ z).card ≤
          (((K.U \ E).filter fun x => K.φ x = i).filter fun x => w ∈ K.avail E g x).card +
            (Q.filter fun x => K.φ x = i).card := by
        refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
        obtain ⟨hz3, hz4⟩ := Finset.mem_filter.1 hz1
        by_cases hzQ : z ∈ Q
        · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hzQ, hz4⟩)
        · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_sdiff.2 ⟨hZ.sub hz3, fun h => hzQ (hEZ z hz3 h)⟩, hz4⟩,
            Finset.mem_sdiff.2 ⟨?_, hw2⟩⟩)
          obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hz2
          refine Finset.mem_filter.2 ⟨h5, fun y hy hzy => ?_⟩
          have hyW : y ∈ K.W Z := Finset.mem_filter.2 ⟨hok.sub hy, z, hz3, hzy⟩
          rw [hag y hyW]
          exact h6 y hyW hzy
      have h3 := hcnt i
      have h4 : t i + 1 ≤
          (((K.U \ E).filter fun x => K.φ x = i).filter fun x => w ∈ K.avail E g x).card + s i := by
        omega
      have h5 : (t i : ℝ) + 1 ≤
          (((K.U \ E).filter fun x => K.φ x = i).filter fun x => w ∈ K.avail E g x).card + s i := by
        exact_mod_cast h4
      linarith [ht i]
    · intro S hS Y hY hSc hYc
      by_contra hcon
      push Not at hcon
      have h1 := fail_lt K hlam hP2 (hY.trans Finset.sdiff_subset) hYc
      refine absurd h1 (not_lt.2 (hSc.trans ?_))
      unfold Ctx.fail
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨h2, h3, h4⟩ := hmem x (hS hx)
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨h2, h4⟩, ?_⟩
      have h5 : K.cand E g x ∩ Y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨h6, h7⟩ := Finset.mem_inter.1 hw
        exact hcon x hx w h7 (Finset.mem_sdiff.2 ⟨h6, (Finset.mem_sdiff.1 (hY h7)).2⟩)
      rw [h5, Finset.card_empty, Nat.cast_zero]
      exact mul_pos (pow_pos K.hθ _) ((mul_pos hβ0 hmi).trans_le hYc)
  choose f hf1 hf2 using hhall
  have hmemf : ∀ x ∈ K.U, x ∉ E → x ∈ (K.U \ E).filter (fun a => K.φ a = K.φ x) := fun x hx hxE =>
    Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hx, hxE⟩, rfl⟩
  have hf3 : ∀ x ∈ K.U, x ∉ E → f (K.φ x) x ∈ K.avail E g x := fun x hx hxE =>
    hf1 (K.φ x) x (hmemf x hx hxE)
  refine ⟨fun x => if x ∈ E then g x else f (K.φ x) x, ?_, ?_, ?_⟩
  · intro u hu
    by_cases h : u ∈ E
    · simp only [if_pos h]
      exact hok.mem u h
    · simp only [if_neg h]
      exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hf3 u hu h)).1).1
  · intro u hu v hv huv
    by_cases h : u ∈ E <;> by_cases h' : v ∈ E
    · simp only [if_pos h, if_pos h'] at huv
      exact hok.inj u h v h' huv
    · simp only [if_pos h, if_neg h'] at huv
      exact absurd (Finset.mem_image.2 ⟨u, h, huv⟩) (Finset.mem_sdiff.1 (hf3 v hv h')).2
    · simp only [if_neg h, if_pos h'] at huv
      exact absurd (Finset.mem_image.2 ⟨v, h', huv.symm⟩) (Finset.mem_sdiff.1 (hf3 u hu h)).2
    · simp only [if_neg h, if_neg h'] at huv
      have h1 := avail_sub K hu (hf3 u hu h)
      have h2 := avail_sub K hv (hf3 v hv h')
      have h3 : K.φ u = K.φ v := by
        by_contra hne
        exact Finset.disjoint_left.1 (K.hdis _ _ hne) h1 (huv ▸ h2)
      refine hf2 (K.φ u) u (hmemf u hu h) v (h3 ▸ hmemf v hv h') ?_
      rw [huv, h3]
  · intro u hu v hv huv
    by_cases h : u ∈ E <;> by_cases h' : v ∈ E
    · simp only [if_pos h, if_pos h']
      exact hok.adj u h v h' huv
    · simp only [if_pos h, if_neg h']
      exact (Finset.mem_filter.1 (Finset.mem_sdiff.1 (hf3 v hv h')).1).2 u h huv.symm
    · simp only [if_neg h, if_pos h']
      exact ((Finset.mem_filter.1 (Finset.mem_sdiff.1 (hf3 u hu h)).1).2 v h' huv).symm
    · exact absurd huv (hZ.indep u (hfin u hu h).1 v (hfin v hv h').1)

theorem card_nb (S : Finset (Fin n)) :
    (S.biUnion fun u => Finset.univ.filter (K.F.Adj u)).card ≤ 3 * S.card := by
  rw [mul_comm]
  exact Finset.card_biUnion_le_card_mul _ _ _ fun u _ => K.hF u

/-- Selection of a spread buffer without proper target sets near it. -/
theorem buffer (hFU : ∀ u v, K.F.Adj u v → u ∈ K.U ∧ v ∈ K.U) {α ρ A : ℝ} (hρ0 : 0 ≤ ρ)
    (Z₀ : Finset (Fin n)) (hZ₀ : Z₀ ⊆ K.U) (R' : SimpleGraph (Fin r))
    (hN : ∀ i, ∃ N : Finset (Fin r), N.card ≤ 3 ∧ ∀ j, R'.Adj i j → j ∈ N)
    (hbal : ∀ i j, K.m i ≤ 2 * K.m j)
    (hZc : ∀ i, α * K.m i ≤ ((Z₀.filter fun z => K.φ z = i).card : ℝ))
    (hbuf : ∀ z ∈ Z₀, ∀ y ∈ K.U, K.F.Adj z y → R'.Adj (K.φ z) (K.φ y) ∧
      ∀ x ∈ K.U, K.F.Adj y x → R'.Adj (K.φ y) (K.φ x))
    (hdeg : ∀ i j, R'.Adj i j → ∀ w ∈ K.V i, K.θ * K.m j ≤ ((K.V j).filter (K.T.Adj w)).card)
    (hres : ∀ i, ((K.U.filter fun u => K.φ u = i ∧ K.L u ≠ K.V i).card : ℝ) ≤ ρ * K.m i)
    (hρ : 38 * ρ ≤ α) (a : Fin r → ℕ) (ha : ∀ i j, (a j : ℝ) ≤ A * K.m i) (hA : 3100 * A < α) :
    ∃ Z, K.Buf Z ∧ (∀ i, (Z.filter fun z => K.φ z = i).card = a i) ∧
      ∀ j, (((K.W Z).filter fun y => K.φ y = j).card : ℝ) ≤ 9 * A * K.m j := by
  choose N hN1 hN2 using hN
  let nb : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (K.F.Adj u)
  have hnb : ∀ u v, v ∈ nb u ↔ K.F.Adj u v := fun u v => by simp [nb]
  have hnbc : ∀ S : Finset (Fin n), (S.biUnion nb).card ≤ 3 * S.card := card_nb K
  let ball : Fin n → Finset (Fin n) := fun z =>
    nb z ∪ ((nb z).biUnion nb ∪ ((nb z).biUnion nb).biUnion nb)
  have hball : ∀ z, (ball z).card ≤ 39 := by
    intro z
    have h1 : (nb z).card ≤ 3 := K.hF z
    have h2 := hnbc (nb z)
    have h3 := hnbc ((nb z).biUnion nb)
    have h4 := Finset.card_union_le (nb z) ((nb z).biUnion nb ∪ ((nb z).biUnion nb).biUnion nb)
    have h5 := Finset.card_union_le ((nb z).biUnion nb) (((nb z).biUnion nb).biUnion nb)
    change (nb z ∪ ((nb z).biUnion nb ∪ ((nb z).biUnion nb).biUnion nb)).card ≤ 39
    omega
  have hballs : ∀ z z', z' ∈ ball z ↔ K.F.Adj z z' ∨ (∃ y, K.F.Adj z y ∧ K.F.Adj y z') ∨
      ∃ y y', K.F.Adj z y ∧ K.F.Adj y y' ∧ K.F.Adj y' z' := by
    intro z z'
    simp only [ball, Finset.mem_union, Finset.mem_biUnion, hnb]
    constructor
    · rintro (h | ⟨y, h1, h2⟩ | ⟨y', ⟨y, h1, h2⟩, h3⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨y, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨y, y', h1, h2, h3⟩)
    · rintro (h | ⟨y, h1, h2⟩ | ⟨y, y', h1, h2, h3⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨y, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨y', ⟨y, h1, h2⟩, h3⟩)
  have hballsymm : ∀ z z', z' ∈ ball z → z ∈ ball z' := by
    intro z z' h
    rw [hballs] at h ⊢
    rcases h with h | ⟨y, h1, h2⟩ | ⟨y, y', h1, h2, h3⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl ⟨y, h2.symm, h1.symm⟩)
    · exact Or.inr (Or.inr ⟨y', y, h3.symm, h2.symm, h1.symm⟩)
  let CB : Fin r → Finset (Fin r) := fun i =>
    N i ∪ ((N i).biUnion N ∪ ((N i).biUnion N).biUnion N)
  have hCB : ∀ i, (CB i).card ≤ 39 := by
    intro i
    have h1 := hN1 i
    have h2 : ((N i).biUnion N).card ≤ (N i).card * 3 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun u _ => hN1 u
    have h3 : (((N i).biUnion N).biUnion N).card ≤ ((N i).biUnion N).card * 3 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun u _ => hN1 u
    have h4 := Finset.card_union_le (N i) ((N i).biUnion N ∪ ((N i).biUnion N).biUnion N)
    have h5 := Finset.card_union_le ((N i).biUnion N) (((N i).biUnion N).biUnion N)
    change (N i ∪ ((N i).biUnion N ∪ ((N i).biUnion N).biUnion N)).card ≤ 39
    omega
  have hcl : ∀ z ∈ Z₀, ∀ z' ∈ Z₀, z' ∈ ball z → K.φ z' ∈ CB (K.φ z) := by
    intro z hz z' hz' h
    rw [hballs] at h
    simp only [CB, Finset.mem_union, Finset.mem_biUnion]
    rcases h with h | ⟨y, h1, h2⟩ | ⟨y, y', h1, h2, h3⟩
    · exact Or.inl (hN2 _ _ (hbuf z hz z' (hFU _ _ h).2 h).1)
    · have h4 := hbuf z hz y (hFU _ _ h1).2 h1
      exact Or.inr (Or.inl ⟨K.φ y, hN2 _ _ h4.1, hN2 _ _ (h4.2 z' (hFU _ _ h2).2 h2)⟩)
    · have h4 := hbuf z hz y (hFU _ _ h1).2 h1
      have h5 := hbuf z' hz' y' (hFU _ _ h3).1 h3.symm
      exact Or.inr (Or.inr ⟨K.φ y', ⟨K.φ y, hN2 _ _ h4.1, hN2 _ _ (h4.2 y' (hFU _ _ h2).2 h2)⟩,
        hN2 _ _ h5.1.symm⟩)
  let Zc : Finset (Fin n) := Z₀.filter fun z => K.L z = K.V (K.φ z) ∧
    ∀ y ∈ K.U, K.F.Adj z y → K.L y = K.V (K.φ y)
  let Bd : Fin r → Finset (Fin n) := fun i => K.U.filter fun u => K.φ u = i ∧ K.L u ≠ K.V i
  have hZcc : ∀ i, α / 2 * K.m i ≤ ((Zc.filter fun z => K.φ z = i).card : ℝ) := by
    intro i
    have h1 : (Z₀.filter fun z => K.φ z = i) ⊆ (Zc.filter fun z => K.φ z = i) ∪
        (Bd i ∪ ((N i).biUnion Bd).biUnion nb) := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      by_cases h1 : K.L z = K.V (K.φ z)
      · by_cases h2 : ∀ y ∈ K.U, K.F.Adj z y → K.L y = K.V (K.φ y)
        · exact Finset.mem_union_left _ (Finset.mem_filter.2
            ⟨Finset.mem_filter.2 ⟨hz1, h1, h2⟩, hz2⟩)
        · push Not at h2
          obtain ⟨y, hy, hzy, hyL⟩ := h2
          refine Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.2 ⟨y, Finset.mem_biUnion.2 ⟨K.φ y, ?_, ?_⟩, (hnb _ _).2 hzy.symm⟩))
          · exact hz2 ▸ hN2 _ _ (hbuf z hz1 y hy hzy).1
          · exact Finset.mem_filter.2 ⟨hy, rfl, hyL⟩
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hZ₀ hz1, hz2, hz2 ▸ h1⟩))
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le (Bd i) (((N i).biUnion Bd).biUnion nb)
    have h4 := hnbc ((N i).biUnion Bd)
    have h5 : (((N i).biUnion Bd).card : ℝ) ≤ 3 * (ρ * (2 * K.m i)) := by
      have a1 : (((N i).biUnion Bd).card : ℝ) ≤ ∑ j ∈ N i, ((Bd j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have a2 : ∑ j ∈ N i, ((Bd j).card : ℝ) ≤ ∑ _j ∈ N i, ρ * (2 * K.m i) :=
        Finset.sum_le_sum fun j _ =>
          (hres j).trans (mul_le_mul_of_nonneg_left (hbal j i) hρ0)
      rw [Finset.sum_const, nsmul_eq_mul] at a2
      have a3 : ((N i).card : ℝ) ≤ 3 := by exact_mod_cast hN1 i
      have a4 : 0 ≤ ρ * (2 * K.m i) := mul_nonneg hρ0 (by linarith [m_pos K i])
      nlinarith
    have h6 : ((Z₀.filter fun z => K.φ z = i).card : ℝ) ≤ (Zc.filter fun z => K.φ z = i).card +
        ((Bd i).card + 3 * ((N i).biUnion Bd).card) := by
      exact_mod_cast h2.trans (by omega)
    have h7 : ((Bd i).card : ℝ) ≤ ρ * K.m i := hres i
    have h8 := hZc i
    have h9 := mul_le_mul_of_nonneg_right hρ (m_pos K i).le
    nlinarith
  let good : Finset (Fin n) → Prop := fun S => (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z' ∉ ball z) ∧
    ∀ i, (S.filter fun z => K.φ z = i).card ≤ a i
  obtain ⟨S, hS, hSmax⟩ := Finset.exists_max_image (Zc.powerset.filter good) Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [good]⟩⟩
  obtain ⟨hS1, hS2, hS3⟩ := Finset.mem_filter.1 hS
  rw [Finset.mem_powerset] at hS1
  have hSc : ∀ z ∈ S, z ∈ Z₀ ∧ K.L z = K.V (K.φ z) ∧ ∀ y ∈ K.U, K.F.Adj z y → K.L y = K.V (K.φ y) :=
    fun z hz => Finset.mem_filter.1 (hS1 hz)
  have hSa : ∀ i, (S.filter fun z => K.φ z = i).card = a i := by
    intro i
    by_contra hne
    have hlt : (S.filter fun z => K.φ z = i).card < a i := lt_of_le_of_ne (hS3 i) hne
    have h1 : (Zc.filter fun z => K.φ z = i) ⊆ (S.filter fun z => K.φ z = i) ∪
        ((CB i).biUnion fun j => S.filter fun z => K.φ z = j).biUnion ball := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
      by_cases hzS : z ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hzS, hz2⟩)
      by_cases hex : ∃ z' ∈ S, z ∈ ball z'
      · obtain ⟨z', hz', hb⟩ := hex
        refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z', Finset.mem_biUnion.2
          ⟨K.φ z', ?_, Finset.mem_filter.2 ⟨hz', rfl⟩⟩, hb⟩)
        exact hz2 ▸ hcl z (Finset.mem_filter.1 hz1).1 z' (hSc z' hz').1 (hballsymm _ _ hb)
      · push Not at hex
        have h2 := hSmax (insert z S) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
          (Finset.insert_subset hz1 hS1), ?_, ?_⟩)
        · rw [Finset.card_insert_of_notMem hzS] at h2
          omega
        · intro u hu v hv huv
          rcases Finset.mem_insert.1 hu with hu | hu <;> rcases Finset.mem_insert.1 hv with hv | hv
          · exact absurd (hu.trans hv.symm) huv
          · exact fun h => hex v hv (hballsymm _ _ (hu ▸ h))
          · exact hv ▸ hex u hu
          · exact hS2 u hu v hv huv
        · intro j
          rw [Finset.filter_insert]
          split_ifs with hj
          · have hij : i = j := hz2.symm.trans hj
            subst hij
            exact (Finset.card_insert_le _ _).trans hlt
          · exact hS3 j
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 : (((CB i).biUnion fun j => S.filter fun z => K.φ z = j).biUnion ball).card ≤
        ((CB i).biUnion fun j => S.filter fun z => K.φ z = j).card * 39 :=
      Finset.card_biUnion_le_card_mul _ _ _ fun u _ => hball u
    have h4 : (((CB i).biUnion fun j => S.filter fun z => K.φ z = j).card : ℝ) ≤
        39 * (A * K.m i) := by
      have a1 : (((CB i).biUnion fun j => S.filter fun z => K.φ z = j).card : ℝ) ≤
          ∑ j ∈ CB i, ((S.filter fun z => K.φ z = j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have a2 : ∑ j ∈ CB i, ((S.filter fun z => K.φ z = j).card : ℝ) ≤ ∑ _j ∈ CB i, A * K.m i :=
        Finset.sum_le_sum fun j _ => le_trans (by exact_mod_cast hS3 j) (ha i j)
      rw [Finset.sum_const, nsmul_eq_mul] at a2
      have a3 : ((CB i).card : ℝ) ≤ 39 := by exact_mod_cast hCB i
      have a4 : 0 ≤ A * K.m i := le_trans (Nat.cast_nonneg _) (ha i i)
      nlinarith
    have h5 : ((Zc.filter fun z => K.φ z = i).card : ℝ) ≤ a i +
        ((CB i).biUnion fun j => S.filter fun z => K.φ z = j).card * 39 := by
      exact_mod_cast h2.trans (by omega)
    have h6 := hZcc i
    have h7 := ha i i
    have h8 := mul_lt_mul_of_pos_right hA (m_pos K i)
    nlinarith
  refine ⟨S, ⟨fun z hz => hZ₀ (hSc z hz).1, fun z hz => (hSc z hz).2.1,
    fun z hz => (hSc z hz).2.2, ?_, ?_, ?_⟩, hSa, ?_⟩
  · intro z hz y hy hzy w hw
    exact hdeg _ _ (hbuf z (hSc z hz).1 y hy hzy).1 w hw
  · intro z hz z' hz' h
    exact hS2 z hz z' hz' (K.F.ne_of_adj h) ((hballs _ _).2 (Or.inl h))
  · intro z hz z' hz' hne y hy y' hy'
    refine ⟨fun h => hS2 z hz z' hz' hne ((hballs _ _).2 (Or.inr (Or.inl ⟨y, hy, ?_⟩))),
      fun h => hS2 z hz z' hz' hne ((hballs _ _).2 (Or.inr (Or.inr ⟨y, y', hy, h, hy'.symm⟩)))⟩
    rw [h]
    exact hy'.symm
  · intro j
    have h1 : (K.W S).filter (fun y => K.φ y = j) ⊆
        ((N j).biUnion fun i => S.filter fun z => K.φ z = i).biUnion nb := by
      intro y hy
      obtain ⟨hy1, hy2⟩ := Finset.mem_filter.1 hy
      obtain ⟨hyU, z, hz, hzy⟩ := Finset.mem_filter.1 hy1
      refine Finset.mem_biUnion.2 ⟨z, Finset.mem_biUnion.2 ⟨K.φ z, ?_,
        Finset.mem_filter.2 ⟨hz, rfl⟩⟩, (hnb _ _).2 hzy⟩
      exact hy2 ▸ hN2 _ _ (hbuf z (hSc z hz).1 y hyU hzy).1.symm
    have h2 := (Finset.card_le_card h1).trans (hnbc _)
    have h4 : (((N j).biUnion fun i => S.filter fun z => K.φ z = i).card : ℝ) ≤
        3 * (A * K.m j) := by
      have a1 : (((N j).biUnion fun i => S.filter fun z => K.φ z = i).card : ℝ) ≤
          ∑ i ∈ N j, ((S.filter fun z => K.φ z = i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      have a2 : ∑ i ∈ N j, ((S.filter fun z => K.φ z = i).card : ℝ) ≤ ∑ _i ∈ N j, A * K.m j :=
        Finset.sum_le_sum fun i _ => le_trans (by exact_mod_cast hS3 i) (ha j i)
      rw [Finset.sum_const, nsmul_eq_mul] at a2
      have a3 : ((N j).card : ℝ) ≤ 3 := by exact_mod_cast hN1 j
      have a4 : 0 ≤ A * K.m j := le_trans (Nat.cast_nonneg _) (ha j j)
      nlinarith
    have h5 : (((K.W S).filter fun y => K.φ y = j).card : ℝ) ≤
        3 * ((N j).biUnion fun i => S.filter fun z => K.φ z = i).card := by exact_mod_cast h2
    linarith

theorem pot_init {β : ℝ} {M : ℕ} {s : Fin r → ℕ}
    (hM : ∀ i, (K.V i).card + M * (K.U.filter fun u => K.φ u = i ∧ K.L u ≠ K.V i).card ≤ M * s i) :
    K.pot β (32 ^ M) s ∅ id ≤ ∑ i, (1 / 2 : ℝ) ^ (K.V i).card := by
  unfold Ctx.pot
  refine Finset.sum_le_sum fun i _ => ?_
  have hrem : K.rem ∅ i ≤ 3 * (K.V i).card := by
    unfold Ctx.rem
    rw [← K.hsize i]
    refine (Finset.card_le_card (t := (K.U.filter fun u => K.φ u = i).biUnion
      fun u => Finset.univ.filter (K.F.Adj u)) ?_).trans ?_
    · intro y hy
      obtain ⟨_, x, hx, hxi, hxy⟩ := Finset.mem_filter.1 hy
      exact Finset.mem_biUnion.2 ⟨x, Finset.mem_filter.2 ⟨hx, hxi⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hxy⟩⟩
    · rw [mul_comm]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun u _ => K.hF u
  have hfail : ∀ Y ⊆ K.V i, K.fail ∅ id i Y ≤
      (K.U.filter fun u => K.φ u = i ∧ K.L u ≠ K.V i).card := by
    intro Y hY
    unfold Ctx.fail
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
    obtain ⟨hx3, hx4⟩ := Finset.mem_filter.1 hx1
    refine Finset.mem_filter.2 ⟨hx3, hx4, fun hL => ?_⟩
    have h1 : K.cand ∅ id x = K.V i := by
      unfold Ctx.cand
      simp [hL]
    have h2 : K.q ∅ x = 0 := by
      unfold Ctx.q
      simp
    rw [h1, h2, Finset.inter_eq_right.2 hY, pow_zero, one_mul] at hx2
    exact lt_irrefl _ hx2
  have hterm : ∀ Y ∈ (K.V i).powerset.filter (fun Y => β * K.m i ≤ (Y.card : ℝ)),
      ((32 : ℝ) ^ M) ^ K.fail ∅ id i Y * 2 ^ K.rem ∅ i / (32 ^ M) ^ s i ≤
        (1 / 4) ^ (K.V i).card := by
    intro Y hY
    have h1 := hfail Y (Finset.mem_powerset.1 (Finset.mem_filter.1 hY).1)
    have h2 : M * K.fail ∅ id i Y + (K.V i).card ≤ M * s i := by
      have := Nat.mul_le_mul_left M h1
      have := hM i
      omega
    rw [div_le_iff₀ (by positivity), ← pow_mul, ← pow_mul]
    have h3 : (32 : ℝ) ^ (M * K.fail ∅ id i Y) * 32 ^ (K.V i).card ≤ 32 ^ (M * s i) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) h2
    have h4 : (2 : ℝ) ^ K.rem ∅ i ≤ 8 ^ (K.V i).card := by
      refine (pow_le_pow_right₀ (by norm_num) hrem).trans ?_
      rw [pow_mul]
      norm_num
    have h5 : (8 : ℝ) ^ (K.V i).card = (1 / 4) ^ (K.V i).card * 32 ^ (K.V i).card := by
      rw [← mul_pow]
      norm_num
    calc (32 : ℝ) ^ (M * K.fail ∅ id i Y) * 2 ^ K.rem ∅ i
        ≤ 32 ^ (M * K.fail ∅ id i Y) * 8 ^ (K.V i).card :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = (1 / 4) ^ (K.V i).card *
          (32 ^ (M * K.fail ∅ id i Y) * 32 ^ (K.V i).card) := by rw [h5]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul]
  have h6 : (((K.V i).powerset.filter (fun Y => β * K.m i ≤ (Y.card : ℝ))).card : ℝ) ≤
      2 ^ (K.V i).card := by
    have := Finset.card_filter_le (K.V i).powerset (fun Y => β * K.m i ≤ (Y.card : ℝ))
    rw [Finset.card_powerset] at this
    exact_mod_cast this
  refine (mul_le_mul_of_nonneg_right h6 (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow]
  norm_num

theorem pot2_init {Z : Finset (Fin n)} (hZ : K.Buf Z) {k : ℕ} {t : Fin r → ℕ}
    (hk : (1 - (K.θ ^ 4 / 2) ^ 3 / 2) ^ k ≤ 1 / 4)
    (ht : ∀ i, k * t i ≤ (Z.filter fun z => K.φ z = i).card) :
    K.pot2 Z t ∅ id ≤ ∑ i, ((K.V i).card : ℝ) * (1 / 2) ^ t i := by
  have hc := pow_pos K.hθ 4
  have hc1 : K.θ ^ 4 ≤ 1 := pow_le_one₀ K.hθ.le (by linarith [K.hθ1])
  have hc3 : (K.θ ^ 4 / 2) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hc4 : 0 < (K.θ ^ 4 / 2) ^ 3 := by positivity
  unfold Ctx.pot2
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
  have h1 : ∏ z ∈ Z.filter (fun z => K.φ z = i), (1 - K.p ∅ id z w / 2) ≤
      ∏ _z ∈ Z.filter (fun z => K.φ z = i), (1 - (K.θ ^ 4 / 2) ^ 3 / 2) := by
    refine Finset.prod_le_prod (fun z _ => by linarith [(p_bounds K ∅ id z w).2]) fun z hz => ?_
    obtain ⟨hz1, hz2⟩ := Finset.mem_filter.1 hz
    have hal : K.alive ∅ id z w := by
      refine ⟨by simp, fun y hy _ hzy => ?_⟩
      have h2 : K.cand ∅ id y = K.V (K.φ y) := by
        unfold Ctx.cand
        simp [hZ.nfull z hz1 y hy hzy]
      have h3 : K.q ∅ y = 0 := by
        unfold Ctx.q
        simp
      rw [h2, h3, zero_add, pow_one]
      exact hZ.deg z hz1 y hy hzy w (hz2 ▸ hw)
    have h4 : (K.θ ^ 4 / 2) ^ 3 ≤ K.p ∅ id z w := by
      unfold Ctx.p
      rw [if_pos hal]
      refine pow_le_pow_of_le_one (by positivity) (by linarith) ?_
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))).trans
        (K.hF z)
    linarith
  rw [Finset.prod_const] at h1
  have h2 : (1 - (K.θ ^ 4 / 2) ^ 3 / 2) ^ (Z.filter fun z => K.φ z = i).card ≤ (1 / 4) ^ t i := by
    refine (pow_le_pow_of_le_one (by linarith) (by linarith) (ht i)).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg (by linarith) _) hk _
  refine (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)).trans (le_of_eq ?_)
  rw [← mul_pow]
  norm_num

theorem few_of_uniform {n : ℕ} (T : SimpleGraph (Fin n)) {ε d θ : ℝ} {S B C : Finset (Fin n)}
    (hε : 0 < ε) (hεθ : ε ≤ θ) (hd : 2 * θ ≤ d) (hS : 0 < S.card) (hB : 0 < B.card)
    (hu : T.IsUniform ε S B) (hdn : d ≤ (T.edgeDensity S B : ℝ)) (hCS : C ⊆ S)
    (hC : ε * (S.card : ℝ) ≤ C.card) :
    ((B.filter fun b => ((C.filter (T.Adj b)).card : ℝ) < θ * C.card).card : ℝ) ≤ ε * B.card := by
  by_contra hcon
  rw [not_le] at hcon
  set D := B.filter fun b => ((C.filter (T.Adj b)).card : ℝ) < θ * C.card with hD
  have hS' : (0 : ℝ) < S.card := by exact_mod_cast hS
  have hB' : (0 : ℝ) < B.card := by exact_mod_cast hB
  have hC0 : (0 : ℝ) < C.card := (mul_pos hε hS').trans_le hC
  have hD0 : (0 : ℝ) < D.card := (mul_pos hε hB').trans hcon
  have h1 := hu hCS (Finset.filter_subset _ _ : D ⊆ B) (by rw [mul_comm]; exact hC)
    (by rw [mul_comm]; exact hcon.le)
  have h2 := (abs_lt.1 h1).1
  have h3 : ((T.interedges C D).card : ℝ) = ∑ b ∈ D, ((C.filter (T.Adj b)).card : ℝ) := by
    have h4 : (T.interedges C D).card = ∑ b ∈ D, (C.filter (T.Adj b)).card := by
      rw [SimpleGraph.interedges_def, Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [T.adj_comm]
    exact_mod_cast h4
  have h5 : ∑ b ∈ D, ((C.filter (T.Adj b)).card : ℝ) ≤ ∑ _b ∈ D, θ * C.card :=
    Finset.sum_le_sum fun b hb => (Finset.mem_filter.1 hb).2.le
  rw [Finset.sum_const, nsmul_eq_mul] at h5
  have h6 : (T.edgeDensity C D : ℝ) ≤ θ := by
    rw [SimpleGraph.edgeDensity_def]
    push_cast
    rw [div_le_iff₀ (mul_pos hC0 hD0), h3]
    linarith
  linarith

theorem num (κ δ : ℝ) (hκ : 0 < κ) (hδ : 0 < δ) : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ t : ℕ,
    κ * m ≤ t + 1 → (m : ℝ) * (1 / 2) ^ t ≤ δ := by
  have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    (show |(1 / 2 : ℝ)| < 1 by rw [abs_of_pos] <;> norm_num)
  have h2 := (h1.eventually (gt_mem_nhds (show (0 : ℝ) < δ * κ / 2 by positivity)))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 h2
  refine ⟨⌈((T : ℝ) + 1) / κ⌉₊, fun m hm t ht => ?_⟩
  have h3 : ((T : ℝ) + 1) / κ ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast hm)
  rw [div_le_iff₀ hκ] at h3
  have h4 : T ≤ t := by
    have : (T : ℝ) ≤ t := by linarith
    exact_mod_cast this
  have h5 := hT (t + 1) (by omega)
  rw [pow_one, pow_succ] at h5
  push_cast at h5
  have h6 : (0 : ℝ) < (1 / 2) ^ t := by positivity
  have h7 := mul_le_mul_of_nonneg_right ht h6.le
  have h8 : κ * ((m : ℝ) * (1 / 2) ^ t) ≤ κ * δ := by linarith
  exact le_of_mul_le_mul_left h8 hκ

/-- Choice of the constants. -/
theorem params (α ζ d : ℝ) (hα : 0 < α) (hζ : 0 < ζ) (hd : 0 < d) :
    ∃ (θ A β τ σ κ lam ρ ε α₂ ζ₁ : ℝ) (M k : ℕ), 0 < θ ∧ θ ≤ 1 / 2 ∧ 2 * θ ≤ d ∧ 0 < ε ∧ ε ≤ θ ∧
      0 < ρ ∧ 38 * ρ ≤ α ∧ 3100 * A < α ∧ 0 < β ∧ ε ≤ θ ^ 3 * β ∧ 24 * ε ≤ θ ^ 4 ∧ 0 < τ ∧
      τ ≤ θ ^ 3 * β ∧ 0 < ζ₁ ∧ ζ₁ ≤ ζ ∧ τ ≤ θ ^ 3 * ζ₁ ∧ 36 * A ≤ θ ^ 4 ∧ 18 * A ≤ θ ^ 3 * ζ₁ ∧
      0 < σ ∧ 8 * σ = θ ^ 3 * τ ∧ lam = 32 ^ M ∧ 6 * lam ^ 3 * ε ≤ θ ^ 3 * τ / 4 ∧
      0 < α₂ ∧ A = 4 * α₂ ∧ 0 < k ∧ (1 - (θ ^ 4 / 2) ^ 3 / 2) ^ k ≤ 1 / 4 ∧ κ * k = α₂ ∧ 0 < κ ∧
      β + 2 * σ ≤ κ ∧ κ ≤ α₂ ∧ 1 ≤ M * (σ - ρ) := by
  have e1 : 0 < min d 1 := lt_min hd one_pos
  have e2 : min d 1 ≤ 1 := min_le_right _ _
  have e3 : min d 1 ≤ d := min_le_left _ _
  have f1 : 0 < min ζ 1 := lt_min hζ one_pos
  have f2 : min ζ 1 ≤ 1 := min_le_right _ _
  have f3 : min ζ 1 ≤ ζ := min_le_left _ _
  have g1 : 0 < min α 1 := lt_min hα one_pos
  have g2 : min α 1 ≤ 1 := min_le_right _ _
  have g3 : min α 1 ≤ α := min_le_left _ _
  generalize min d 1 = d₁ at *
  generalize min ζ 1 = ζ₁ at *
  generalize min α 1 = α₁ at *
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = d₁ / 2 := ⟨_, rfl⟩
  have t0 : 0 < θ := by linarith
  have t1 : θ ≤ 1 / 2 := by linarith
  have t3 : 0 < θ ^ 3 := by positivity
  have t4 : 0 < θ ^ 4 := by positivity
  have t3' : θ ^ 3 ≤ 1 := pow_le_one₀ t0.le (by linarith)
  have t4' : θ ^ 4 ≤ θ ^ 3 := pow_le_pow_of_le_one t0.le (by linarith) (by norm_num)
  have t4'' : θ ^ 4 ≤ θ := by
    simpa using pow_le_pow_of_le_one t0.le (by linarith : θ ≤ 1) (by norm_num : 1 ≤ 4)
  obtain ⟨α₂, hα₂⟩ : ∃ a, a = α₁ * (θ ^ 4 * ζ₁) / 20000 := ⟨_, rfl⟩
  have a0 : 0 < α₂ := by rw [hα₂]; positivity
  have u1 : θ ^ 4 * ζ₁ ≤ θ ^ 4 := mul_le_of_le_one_right t4.le f2
  have u2 : α₁ * (θ ^ 4 * ζ₁) ≤ θ ^ 4 * ζ₁ := mul_le_of_le_one_left (by positivity) g2
  have u3 : α₁ * (θ ^ 4 * ζ₁) ≤ α₁ := mul_le_of_le_one_right g1.le (by linarith)
  have u4 : θ ^ 4 * ζ₁ ≤ θ ^ 3 * ζ₁ := mul_le_mul_of_nonneg_right t4' f1.le
  have hx1 : 1 - (θ ^ 4 / 2) ^ 3 / 2 < 1 := by
    have : 0 < (θ ^ 4 / 2) ^ 3 := by positivity
    linarith
  have hx0 : 0 ≤ 1 - (θ ^ 4 / 2) ^ 3 / 2 := by
    have : (θ ^ 4 / 2) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
    linarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 4 by norm_num) hx1
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero] at hk
      norm_num at hk
    · exact h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = α₂ / k := ⟨_, rfl⟩
  have k0 : 0 < κ := by rw [hκ]; positivity
  have k1 : κ * k = α₂ := by rw [hκ]; field_simp
  have k2 : κ ≤ α₂ := by nlinarith
  have hκ1 : κ ≤ 1 := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = κ / 2 := ⟨_, rfl⟩
  have b0 : 0 < β := by linarith
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = θ ^ 3 * β * ζ₁ := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have τ1 : τ ≤ θ ^ 3 * β := by rw [hτ]; exact mul_le_of_le_one_right (by positivity) f2
  have τ2 : τ ≤ θ ^ 3 * ζ₁ := by
    rw [hτ]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right t3.le (by linarith)) f1.le
  have τ3 : τ ≤ β := τ1.trans (mul_le_of_le_one_left b0.le t3')
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = θ ^ 3 * τ / 8 := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; positivity
  have σ1 : θ ^ 3 * τ ≤ τ := mul_le_of_le_one_left τ0.le t3'
  obtain ⟨M, hM⟩ := exists_nat_ge (2 / σ)
  rw [div_le_iff₀ σ0] at hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have l0 : (0 : ℝ) < (32 ^ M) ^ 3 := by positivity
  have hτθ : 0 < θ ^ 3 * τ := by positivity
  refine ⟨θ, 4 * α₂, β, τ, σ, κ, 32 ^ M, min (σ / 2) (α₁ / 38),
    min (min (θ ^ 3 * β) (θ ^ 4 / 24)) (θ ^ 3 * τ / (24 * (32 ^ M) ^ 3)), α₂, ζ₁, M, k,
    t0, t1, by linarith, ?_, ?_, ?_, ?_, by linarith, b0, ?_, ?_, τ0, τ1, f1, f3, τ2,
    by linarith, by linarith, σ0, by linarith, rfl, ?_, a0, rfl, hk0, hk.le, k1, k0,
    by linarith, k2, ?_⟩
  · exact lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith))
  · exact lt_min (by linarith) (by linarith)
  · linarith [min_le_right (σ / 2) (α₁ / 38)]
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · linarith [(min_le_left (min (θ ^ 3 * β) (θ ^ 4 / 24))
      (θ ^ 3 * τ / (24 * (32 ^ M) ^ 3))).trans (min_le_right _ _)]
  · have h1 := min_le_right (min (θ ^ 3 * β) (θ ^ 4 / 24)) (θ ^ 3 * τ / (24 * (32 ^ M) ^ 3))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * (32 ^ M) ^ 3)
    refine h2.trans (le_of_eq ?_)
    field_simp
    norm_num
  · have h1 : σ / 2 ≤ σ - min (σ / 2) (α₁ / 38) := by linarith [min_le_left (σ / 2) (α₁ / 38)]
    have h2 := mul_le_mul_of_nonneg_left h1 hM0
    linarith

theorem cap3 {n : ℕ} (F F' : SimpleGraph (Fin n)) (h : ∀ u v, F'.Adj u v → F.Adj u v)
    (hF : F.maxDegree ≤ 3) (u : Fin n) : (Finset.univ.filter (F'.Adj u)).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) ((F.degree_le_maxDegree u).trans hF)
  intro v hv
  rw [SimpleGraph.mem_neighborFinset]
  exact h u v (Finset.mem_filter.1 hv).2

theorem blowup : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro α ζ d hα hζ hd
  obtain ⟨θ, A, β, τ, σ, κ, lam, ρ, ε, α₂, ζ₁, M, k, t0, t1, t2, e0, e1, r0, r1', A1, b0, b1, b2,
    τ0, τ1, z0, z1, τ2, A2, A3, σ0, σ1, hlam, hle, a0, hA, k0, hk, k1, κ0, κ1, κ2, hM⟩ :=
    params α ζ d hα hζ hd
  refine ⟨ε, ρ, e0, r0, fun r₁ => ?_⟩
  obtain ⟨m₁, hm₁⟩ := num κ (1 / (4 * ((r₁ : ℝ) + 1))) κ0 (by positivity)
  obtain ⟨m₂, hm₂⟩ := num 1 (1 / (4 * ((r₁ : ℝ) + 1))) one_pos (by positivity)
  obtain ⟨m₃, hm₃⟩ := exists_nat_ge (1 / σ)
  obtain ⟨m₄, hm₄⟩ := exists_nat_ge (1 / α₂)
  refine ⟨m₁ + m₂ + m₃ + m₄ + 1, ?_⟩
  intro n r hr F T instF instT U Z φ V R R' L hF hm hbal hdis hsize hhom hRR hR2 hreg hsup hZU hZc
    hbuf hL hLc
  obtain rfl : instF = fun a b => Classical.propDecidable _ := Subsingleton.elim _ _
  obtain rfl : instT = fun a b => Classical.propDecidable _ := Subsingleton.elim _ _
  have hpos : ∀ i, 0 < (V i).card := fun i => by have := hm i; omega
  let F' : SimpleGraph (Fin n) :=
    { Adj := fun u v => F.Adj u v ∧ u ∈ U ∧ v ∈ U
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun u h => F.loopless.irrefl u h.1⟩ }
  let K : Ctx n r :=
    { F := F', T := T, U := U, φ := φ, V := V, L := L, ε := ε, θ := θ, hε := e0, hθ := t0
      hθ1 := t1
      hF := cap3 F F' (fun u v h => h.1) hF
      hL := fun u hu => (hL u hu).1
      hne := fun u hu v hv huv => (hhom u hu v hv huv.1).ne
      hfew := by
        intro u hu v hv huv C hC hCc
        have h1 := hreg _ _ (hhom u hu v hv huv.1)
        exact few_of_uniform T e0 e1 t2 (hpos _) (hpos _) h1.1 h1.2 hC hCc
      hdis := hdis, hsize := hsize, hpos := hpos }
  have hKm : ∀ i, K.m i = ((V i).card : ℝ) := fun i => rfl
  have hmσ : ∀ i, 1 ≤ σ * K.m i := by
    intro i
    have h1 : (m₃ : ℝ) ≤ K.m i := by
      rw [hKm]
      exact_mod_cast (by have := hm i; omega : m₃ ≤ (V i).card)
    have h2 := hm₃.trans h1
    rw [div_le_iff₀ σ0] at h2
    linarith
  have hmα : ∀ i, 1 ≤ α₂ * K.m i := by
    intro i
    have h1 : (m₄ : ℝ) ≤ K.m i := by
      rw [hKm]
      exact_mod_cast (by have := hm i; omega : m₄ ≤ (V i).card)
    have h2 := hm₄.trans h1
    rw [div_le_iff₀ a0] at h2
    linarith
  have hbalR : ∀ i j, K.m i ≤ 2 * K.m j := fun i j => by
    rw [hKm, hKm]
    exact_mod_cast hbal i j
  let a : Fin r → ℕ := fun i => ⌈α₂ * K.m i⌉₊
  have ha0 : ∀ i, α₂ * K.m i ≤ a i := fun i => Nat.le_ceil _
  have ha1 : ∀ i j, (a j : ℝ) ≤ A * K.m i := by
    intro i j
    have h1 : (a j : ℝ) < α₂ * K.m j + 1 := Nat.ceil_lt_add_one (by linarith [hmα j])
    have h2 := mul_le_mul_of_nonneg_left (hbalR j i) a0.le
    have h3 := hmα j
    rw [hA]
    linarith
  obtain ⟨Z', hZ', hZa, hW⟩ := buffer K (fun u v h => h.2) r0.le Z hZU R' hR2 hbalR hZc
    (fun z hz y hy hzy => ⟨(hbuf z hz y hy hzy.1).1,
      fun x hx hyx => (hbuf z hz y hy hzy.1).2 x hx hyx.1⟩)
    (fun i j hij w hw => by
      have h1 := hsup i j hij w hw
      have h2 := mul_le_mul_of_nonneg_right (by linarith : θ ≤ d) (m_pos K j).le
      exact h2.trans h1)
    hLc r1' a ha1 A1
  let s : Fin r → ℕ := fun i => ⌈σ * K.m i⌉₊
  have hs1 : ∀ i, σ * K.m i ≤ s i := fun i => Nat.le_ceil _
  have hs2 : ∀ i, (s i : ℝ) ≤ 2 * σ * K.m i := by
    intro i
    have h1 : (s i : ℝ) < σ * K.m i + 1 := Nat.ceil_lt_add_one (by linarith [hmσ i])
    linarith [hmσ i]
  let t : Fin r → ℕ := fun i => a i / k
  have ht1 : ∀ i, κ * K.m i ≤ t i + 1 := by
    intro i
    have h1 : a i < k * (t i + 1) := by
      have := Nat.lt_div_mul_add (a := a i) k0
      change a i < k * (a i / k + 1)
      rw [mul_add, mul_one, mul_comm]
      exact this
    have h2 : (a i : ℝ) ≤ k * (t i + 1) := by exact_mod_cast h1.le
    have h3 := ha0 i
    have hk' : (0 : ℝ) < k := by exact_mod_cast k0
    have h4 : (k : ℝ) * (κ * K.m i) ≤ k * (t i + 1) := by
      rw [← mul_assoc, mul_comm (k : ℝ) κ, k1]
      linarith
    exact le_of_mul_le_mul_left h4 hk'
  have hκm : ∀ i, β * K.m i + s i ≤ κ * K.m i := by
    intro i
    have h1 := mul_le_mul_of_nonneg_right κ1 (m_pos K i).le
    linarith [hs2 i]
  have hrr : (r : ℝ) ≤ r₁ := by exact_mod_cast hr
  have hsum : ∀ f : Fin r → ℝ, (∀ i, f i ≤ 1 / (4 * ((r₁ : ℝ) + 1))) → ∑ i, f i ≤ 1 / 4 := by
    intro f hf
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => hf i).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
      div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hP1 : K.pot β lam s ∅ id ≤ 1 / 4 := by
    rw [hlam]
    refine (pot_init K ?_).trans (hsum _ fun i => ?_)
    · intro i
      have h1 := hLc i
      have h2 := hs1 i
      have h3 := mul_le_mul_of_nonneg_right hM (m_pos K i).le
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have h4 := mul_le_mul_of_nonneg_left h1 hM0
      have h5 := mul_le_mul_of_nonneg_left h2 hM0
      have h6 : ((V i).card : ℝ) + M * (U.filter fun u => φ u = i ∧ L u ≠ V i).card ≤
          M * s i := by
        rw [hKm] at h3 h5
        linarith
      exact_mod_cast h6
    · have h1 := hm₂ (V i).card (by have := hm i; omega) (V i).card (by linarith)
      refine le_trans ?_ h1
      refine le_mul_of_one_le_left (by positivity) ?_
      exact_mod_cast hpos i
  have hP2 : K.pot2 Z' t ∅ id ≤ 1 / 4 := by
    refine (pot2_init K hZ' hk (fun i => ?_)).trans (hsum _ fun i => ?_)
    · rw [hZa i]
      exact Nat.mul_div_le _ _
    · exact hm₁ (V i).card (by have := hm i; omega) (t i) (ht1 i)
  have hlam1 : 1 ≤ lam := by
    rw [hlam]
    exact one_le_pow₀ (by norm_num)
  obtain ⟨g, h1, h2, h3⟩ := embed K hZ' (β := β) (lam := lam) (τ := τ) (ζ := ζ₁) (s := s) (t := t)
    hlam1 b0 b1 b2 τ0 τ1 τ2 z0
    (fun u hu => (mul_le_mul_of_nonneg_right z1 (m_pos K _).le).trans (hL u hu).2)
    (fun i => by
      have h1 := mul_le_mul_of_nonneg_right A2 (m_pos K i).le
      change 4 * _ ≤ θ ^ 4 * K.m i
      linarith [hW i])
    (fun i => by
      have h1 := mul_le_mul_of_nonneg_right A3 (m_pos K i).le
      change 2 * _ ≤ θ ^ 3 * (ζ₁ * K.m i)
      linarith [hW i])
    (fun i => by
      change (s i : ℝ) ≤ θ ^ 3 * τ / 4 * K.m i
      have h1 : θ ^ 3 * τ / 4 = 2 * σ := by linarith
      rw [h1]
      exact hs2 i)
    (fun i => Nat.ceil_pos.2 (by linarith [hmσ i])) hle
    (fun i => by
      change 2 ≤ θ ^ 3 * (τ * K.m i)
      rw [← mul_assoc, ← σ1]
      linarith [hmσ i])
    (fun i => by
      rw [hZa i]
      have h1 := mul_le_mul_of_nonneg_right κ2 (m_pos K i).le
      linarith [hκm i, ha0 i])
    (fun i => (hκm i).trans (ht1 i)) (by linarith)
  exact ⟨g, h1, h2, fun u hu v hv huv => h3 u hu v hv ⟨huv, hu, hv⟩⟩

end
end OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1.blowup
