import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f59e27b901562c680d47c26e70b6c3d161d3b71f/proofs/BollobasEldridgeCatlinConjecture.bollobas_eldridge_catlin_conjecture.variants.maxDegree_three_large_n.R1.H2.R2.H3.R1.H3.R1.H1.lean
-- License: Apache-2.0 (same as the source repository).
-- Adapted to prove the identical H1 in this reduction.
-- Credit: @MonMothma1ABY
/-!
# Cleaning one sparse quarter of a dense host

This is the host cleaning step in @bigdegenenergy's #367501. The matching
argument below is adapted from the same contributor's #367374.

Discard vertices of high internal degree. Enlarge the trimmed set by the
exceptional vertices that would be difficult to match. Remove the excess
using an internal matching, then match the remaining exceptions greedily.
-/

open Finset

namespace Quarter

theorem trim {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (S : Finset (Fin n))
    (t : ℝ) (ht : 1 ≤ t) (hn : 10000000 * t ≤ n)
    (hd : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1)
    (hS : (n : ℝ) / 4 - t ≤ S.card)
    (he : (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ t ^ 2) :
    ∃ C Y : Finset (Fin n), (n : ℝ) / 4 - 2 * t ≤ C.card ∧
      (C.card : ℝ) ≤ (n : ℝ) / 4 + 2 * t ∧
      (∀ x ∈ C, ((C.filter fun y => H.Adj x y).card : ℝ) ≤ t) ∧
      (Y.card : ℝ) ≤ 250 * t ∧
      (∀ b, b ∉ C → b ∉ Y → 50 * (C.filter fun a => ¬ H.Adj b a).card ≤ n) := by
  let D := S.filter fun x => t < ((S.filter (H.Adj x)).card : ℝ)
  let C := S \ D
  have ds : D ⊆ S := filter_subset _ _
  have small : (D.card : ℝ) ≤ t := by
    apply le_of_mul_le_mul_right _ (show 0 < t by linarith)
    calc
      _ = ∑ _x ∈ D, t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ D, ((S.filter (H.Adj x)).card : ℝ) :=
        sum_le_sum fun _ hx => (mem_filter.mp hx).2.le
      _ ≤ ∑ x ∈ S, ((S.filter (H.Adj x)).card : ℝ) :=
        sum_le_sum_of_subset_of_nonneg ds (fun _ _ _ => Nat.cast_nonneg _)
      _ = (((S ×ˢ S).filter fun p => H.Adj p.1 p.2).card : ℝ) := by
        rw [← sum_boole (fun p : Fin n × Fin n => H.Adj p.1 p.2), sum_product]
        simp only [sum_boole]
      _ ≤ t*t := by rwa [← sq]
  have lower : (n : ℝ) / 4 - 2*t ≤ C.card := by
    have part : (C.card : ℝ) + D.card = S.card := by
      exact_mod_cast card_sdiff_add_card_eq_card ds
    linarith only [part, small, hS]
  have internal (x) (hx : x ∈ C) : ((C.filter (H.Adj x)).card : ℝ) ≤ t := by
    obtain ⟨xs, xd⟩ := mem_sdiff.mp hx
    have lo : ((S.filter (H.Adj x)).card : ℝ) ≤ t :=
      not_lt.mp fun h => xd (mem_filter.mpr ⟨xs, h⟩)
    exact le_trans (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ (show C ⊆ S from sdiff_subset)))) lo
  let Y := univ.filter fun b => b ∉ C ∧ n < 50 * (C.filter fun a => ¬ H.Adj b a).card
  have dis : Disjoint C Y :=
    Finset.disjoint_left.mpr fun _ hc hy => (mem_filter.mp hy).2.1 hc
  -- Count the missing incidences within C and towards Y against the total degree deficit.
  have room (x) (hx : x ∈ C) :
      (C.card : ℝ) + (Y.filter fun b => ¬ H.Adj x b).card ≤ (n : ℝ)/4 + 2*t := by
    let f := fun b => ¬ H.Adj x b
    have cap : (C.filter f).card + (Y.filter f).card ≤ (univ.filter f).card := by
      rw [← card_union_of_disjoint (disjoint_filter_filter dis), ← filter_union]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    have total := card_filter_add_card_filter_not (s := univ) (H.Adj x)
    rw [← H.neighborFinset_eq_filter, H.card_neighborFinset_eq_degree,
      card_univ, Fintype.card_fin] at total
    have inside := card_filter_add_card_filter_not (s := C) (H.Adj x)
    have cap' : 4 * (C.card + (Y.filter f).card) ≤ n + 1 + 4 * (C.filter (H.Adj x)).card := by
      unfold f at cap ⊢
      have := hd x
      omega
    have capR : 4 * ((C.card : ℝ) + (Y.filter f).card) ≤
        (n : ℝ) + 1 + 4 * (C.filter (H.Adj x)).card := by exact_mod_cast cap'
    change (C.card : ℝ) + (Y.filter f).card ≤ _
    linarith only [capR, ht, internal x hx]
  have upper : (C.card : ℝ) ≤ (n : ℝ)/4 + 2*t := by
    have hpos : 0 < (C.card : ℝ) := by linarith only [lower, ht, hn]
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by exact_mod_cast hpos)
    exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) (room x hx)
  have bad : (Y.card : ℝ) ≤ 250*t := by
    have np : 0 < (n : ℝ) := by linarith only [ht, hn]
    apply le_of_mul_le_mul_right _ np
    calc
      _ = ∑ _b ∈ Y, (n : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Y, 50 * ((C.filter fun a => ¬ H.Adj b a).card : ℝ) := by
        refine sum_le_sum fun b hb => ?_
        exact_mod_cast (mem_filter.mp hb).2.2.le
      _ = 50 * ∑ x ∈ C, ((Y.filter fun b => ¬ H.Adj x b).card : ℝ) := by
        rw [← mul_sum]
        simp_rw [← sum_boole]
        rw [sum_comm]
        congr 1
        refine sum_congr rfl fun x _ => sum_congr rfl fun b _ => ?_
        simp only [H.adj_comm (u := b) (v := x)]
      _ ≤ 50 * ∑ _x ∈ C, 4*t := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun x hx => ?_) (by norm_num)
        linarith only [room x hx, lower]
      _ ≤ 250*t*n := by
        rw [sum_const, nsmul_eq_mul]
        have cn : (C.card : ℝ) ≤ n := by
          exact_mod_cast (show C.card ≤ n by simpa using card_le_univ C)
        nlinarith only [mul_le_mul_of_nonneg_right cn (show 0 ≤ t by linarith), mul_nonneg
          (show 0 ≤ t by linarith) np.le]
  refine ⟨C, Y, lower, upper, internal, bad, ?_⟩
  intro b bc by'
  exact not_lt.mp fun h => by' (mem_filter.mpr ⟨mem_univ _,bc,h⟩)

end Quarter

namespace Quarter

/-- Adapted from the matching argument of @bigdegenenergy in #367374.
The two endpoint sets are recorded directly as D and its image under p. -/
theorem extract {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (P : Finset (Fin n)) (s Δ : ℕ)
    (hdeg : ∀ y ∈ P, s ≤ (P.filter fun x => H.Adj y x).card)
    (hΔ : ∀ y ∈ P, (P.filter fun x => H.Adj y x).card ≤ Δ)
    (hsize : 2 * s + 2 * Δ < P.card) :
    ∃ (D : Finset (Fin n)) (p : Fin n → Fin n), D ⊆ P ∧ D.card = s ∧
      (∀ x ∈ D, p x ∈ P \ D ∧ H.Adj x (p x)) ∧
      (∀ x ∈ D, ∀ y ∈ D, p x = p y → x = y) := by
  induction s with
  | zero => exact ⟨∅, id, by simp⟩
  | succ s ih =>
    obtain ⟨D, p, sub, size, partner, inj⟩ :=
      ih (fun y hy => (Nat.le_succ s).trans (hdeg y hy)) (by omega)
    let T := D ∪ D.image p
    have hT : T.card ≤ 2 * s := by
      have h := card_union_le D (D.image p)
      have hi : (D.image p).card ≤ D.card := card_image_le
      unfold T
      omega
    have hTP : T ⊆ P := by
      apply union_subset sub
      intro x hx
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
      exact (mem_sdiff.mp (partner z hz).1).1
    -- If T met every edge, double counting edges between P \ T and T
    -- would contradict the size bound.
    have edge : ∃ y ∈ P, y ∉ T ∧ ∃ x ∈ P, x ∉ T ∧ H.Adj y x := by
      by_contra! none
      let R := P \ T
      have hR : R.card + T.card = P.card := card_sdiff_add_card_eq_card hTP
      have h1 : R.card * (s+1) ≤ T.card * Δ := by
        calc
          R.card * (s+1) = ∑ _y ∈ R, (s+1) := by simp
          _ ≤ ∑ y ∈ R, (T.bipartiteAbove (fun y x => H.Adj y x) y).card := by
            refine sum_le_sum fun y hy => ?_
            obtain ⟨hyP, hyT⟩ := mem_sdiff.mp hy
            refine (hdeg y hyP).trans (card_le_card ?_)
            intro x hx
            obtain ⟨hxP, adj⟩ := mem_filter.mp hx
            exact (mem_bipartiteAbove H.Adj).mpr ⟨Classical.byContradiction fun h => none y hyP hyT x hxP h adj, adj⟩
          _ = ∑ x ∈ T, (R.bipartiteBelow (fun y x => H.Adj y x) x).card :=
            sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := R) (t := T)
              (fun y x => H.Adj y x)
          _ ≤ ∑ _x ∈ T, Δ := by
            refine sum_le_sum fun x hx => (card_le_card ?_).trans (hΔ x (hTP hx))
            intro y hy
            obtain ⟨hyR, adj⟩ := (mem_bipartiteBelow H.Adj).mp hy
            exact mem_filter.mpr ⟨(mem_sdiff.mp hyR).1, adj.symm⟩
          _ = T.card * Δ := by simp
      have h2 : T.card * Δ ≤ (2 * s) * Δ := Nat.mul_le_mul_right _ hT
      have h3 : (2 * Δ + 1) * (s+1) ≤ R.card * (s+1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    obtain ⟨y, hyP, hyT, x, hxP, hxT, adj⟩ := edge
    have hyD : y ∉ D := fun hy => hyT (mem_union_left _ hy)
    have hxD : x ∉ D := fun hx => hxT (mem_union_left _ hx)
    have off (z : Fin n) (hz : z ∈ D) : p z ∈ T :=
      mem_union_right _ (mem_image_of_mem p hz)
    have ne (z : Fin n) (hz : z ∈ D) : z ≠ y := fun h => hyD (h ▸ hz)
    refine ⟨insert y D, Function.update p y x, insert_subset hyP sub,
      by rw [card_insert_of_notMem hyD, size], ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · rw [Function.update_self]
        exact ⟨mem_sdiff.mpr ⟨hxP, by simp [adj.ne.symm, hxD]⟩, adj⟩
      · rw [Function.update_of_ne (ne z hz)]
        obtain ⟨h, a⟩ := partner z hz
        obtain ⟨hp, hd⟩ := mem_sdiff.mp h
        have hpy : p z ≠ y := fun eq => hyT (eq ▸ off z hz)
        exact ⟨mem_sdiff.mpr ⟨hp, by simp [hpy, hd]⟩, a⟩
    · intro u hu v hv eq
      rcases mem_insert.mp hu with rfl | hu' <;> rcases mem_insert.mp hv with rfl | hv'
      · rfl
      · rw [Function.update_self, Function.update_of_ne (ne v hv')] at eq
        exact (hxT (eq.symm ▸ off v hv')).elim
      · rw [Function.update_of_ne (ne u hu'), Function.update_self] at eq
        exact (hxT (eq ▸ off u hu')).elim
      · rw [Function.update_of_ne (ne u hu'), Function.update_of_ne (ne v hv')] at eq
        exact inj u hu' v hv' eq

end Quarter

namespace Quarter

/-- Add the remaining exceptional vertices one at a time. -/
private theorem extend {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (A D : Finset (Fin n)) (p : Fin n → Fin n)
    (hp : ∀ x ∈ D, p x ∈ A ∧ H.Adj x (p x))
    (hi : ∀ x ∈ D, ∀ y ∈ D, p x = p y → x = y)
    (Z : Finset (Fin n))
    (hz : ∀ x ∈ Z, D.card + Z.card ≤ (A.filter fun a => H.Adj x a).card) :
    ∃ q : Fin n → Fin n, (∀ x ∈ D ∪ Z, q x ∈ A ∧ H.Adj x (q x)) ∧
      (∀ x ∈ D ∪ Z, ∀ y ∈ D ∪ Z, q x = q y → x = y) := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨p, by simpa, by simpa⟩
  | @insert x Z hx ih =>
    rw [card_insert_of_notMem hx] at hz
    obtain ⟨q, hq, hqi⟩ := ih fun y hy =>
      le_trans (by omega) (hz y (mem_insert_of_mem hy))
    have hlt : ((D ∪ Z).image q).card < (A.filter fun a => H.Adj x a).card :=
      lt_of_le_of_lt (card_image_le.trans (card_union_le D Z))
        (by have := hz x (mem_insert_self _ _); omega)
    obtain ⟨a, ha, hn⟩ := exists_mem_notMem_of_card_lt_card hlt
    have ne (y) (hy : y ∈ D ∪ Z) : q y ≠ a :=
      fun h => hn (mem_image.mpr ⟨y, hy, h⟩)
    rw [union_insert]
    refine ⟨fun y => if y = x then a else q y, ?_, ?_⟩
    · intro y hy
      by_cases e : y = x
      · subst y; simpa using mem_filter.mp ha
      · simpa [e] using hq y (mem_of_mem_insert_of_ne hy e)
    · intro y hy z hz'
      by_cases ey : y = x <;> by_cases ez : z = x
      · exact fun _ => ey.trans ez.symm
      · simpa [ey, ez] using fun h : a = q z =>
          (ne z (mem_of_mem_insert_of_ne hz' ez) h.symm).elim (C := y = z)
      · simpa [ey, ez] using fun h : q y = a =>
          (ne y (mem_of_mem_insert_of_ne hy ey) h).elim (C := y = z)
      · simpa [ey, ez] using hqi y (mem_of_mem_insert_of_ne hy ey)
          z (mem_of_mem_insert_of_ne hz' ez)
end Quarter

namespace Quarter

/-- Total degree is bounded by the internal degree plus the available exterior. -/
private lemma capacity {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (A : Finset (Fin n)) (x : Fin n) :
    H.degree x + A.card + (univ.filter fun b => b ∉ A ∧ ¬ H.Adj x b).card ≤
      n + (A.filter fun a => H.Adj x a).card := by
  let B := univ.filter fun b => b ∉ A ∧ ¬ H.Adj x b
  have hd : Disjoint (H.neighborFinset x ∪ A) B := by
    refine Finset.disjoint_left.mpr ?_
    intro b hb hB
    obtain ⟨_, h1, h2⟩ := mem_filter.mp hB
    exact (mem_union.mp hb).elim (fun e => h2 ((H.mem_neighborFinset x b).mp e)) h1
  have hi : H.neighborFinset x ∩ A = A.filter fun a => H.Adj x a := by
    ext; simp [and_comm]
  have h := card_union_add_card_inter (H.neighborFinset x) A
  rw [hi, H.card_neighborFinset_eq_degree] at h
  have h' := card_le_univ ((H.neighborFinset x ∪ A) ∪ B)
  rw [Fintype.card_fin, card_union_of_disjoint hd] at h'
  change _ + B.card ≤ _
  omega

private lemma sparse {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (A : Finset (Fin n)) (t : ℝ) (ht : 0 ≤ t)
    (hi : ∀ x ∈ A, ((A.filter fun a => H.Adj x a).card : ℝ) ≤ t) :
    (((A ×ˢ A).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ t * n := by
  have he : ((A ×ˢ A).filter fun p => H.Adj p.1 p.2).card =
      ∑ x ∈ A, (A.filter fun a => H.Adj x a).card := by
    simp only [Finset.card_filter, Finset.sum_product]
  rw [he, Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ A, t := Finset.sum_le_sum hi
    _ = t * A.card := by simp [mul_comm]
    _ ≤ t * n := by
      gcongr
      exact (card_le_univ A).trans_eq (Fintype.card_fin n)

end Quarter

namespace Quarter

/-- The outliers with few neighbours join the quarter. If this makes it too
large, take away one endpoint of each edge in a matching of the excess size. -/
private theorem clean {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (t : ℝ) (ht : 1 ≤ t) (hn : 10000000 * t ≤ n)
    (hd : ∀ v : Fin n, 3 * n ≤ 4 * H.degree v + 1)
    (C Y : Finset (Fin n))
    (hcl : (n : ℝ) / 4 - 2 * t ≤ C.card)
    (hcu : (C.card : ℝ) ≤ (n : ℝ) / 4 + 2 * t)
    (hci : ∀ x ∈ C, ((C.filter fun y => H.Adj x y).card : ℝ) ≤ t)
    (hy : (Y.card : ℝ) ≤ 250 * t)
    (ho : ∀ b, b ∉ C → b ∉ Y → 50 * (C.filter fun a => ¬ H.Adj b a).card ≤ n) :
    ∃ (A X : Finset (Fin n)) (p : Fin n → Fin n),
      (∀ x ∈ X, x ∉ A) ∧ (X.card : ℝ) ≤ 10000 * t ∧
      (n : ℝ) / 4 - 10000 * t ≤ A.card ∧ 4 * A.card ≤ n + 1 ∧
      (((A ×ˢ A).filter fun p => H.Adj p.1 p.2).card : ℝ) ≤ 10000 * t * n ∧
      (∀ x ∈ X, p x ∈ A ∧ H.Adj x (p x) ∧
        ((univ.filter fun b => b ∉ A ∧ ¬ H.Adj (p x) b).card : ℝ) ≤ 10000 * t) ∧
      (∀ x ∈ X, ∀ y ∈ X, p x = p y → x = y) ∧
      (∀ b, b ∉ A → b ∉ X → 40 * (A.filter fun a => ¬ H.Adj b a).card ≤ n) ∧
      (∀ a ∈ A, 30 * (univ.filter fun b => b ∉ A ∧ ¬ H.Adj a b).card ≤ n) := by
  classical
  let P := C ∪ Y.filter fun x => ((C.filter fun a => H.Adj x a).card : ℝ) ≤ 1000 * t
  have hc : C ⊆ P := subset_union_left
  have hP : P ⊆ C ∪ Y := union_subset_union (Subset.refl _) (filter_subset _ _)
  have hpl : (n : ℝ) / 4 - 2 * t ≤ P.card :=
    hcl.trans (by exact_mod_cast card_le_card hc)
  have hpu : (P.card : ℝ) ≤ (n : ℝ) / 4 + 252 * t := by
    have h := (card_le_card hP).trans (card_union_le C Y)
    have h' : (P.card : ℝ) ≤ C.card + (Y.card : ℝ) := by exact_mod_cast h
    linarith only [h', hcu, hy]
  have hpi (x) (hx : x ∈ P) : ((P.filter fun a => H.Adj x a).card : ℝ) ≤ 1250 * t := by
    have h0 : ((C.filter fun a => H.Adj x a).card : ℝ) ≤ 1000 * t := by
      rcases mem_union.mp hx with h | h
      · linarith only [ht, hci x h]
      · exact (mem_filter.mp h).2
    have hsub : P.filter (fun a => H.Adj x a) ⊆ C.filter (fun a => H.Adj x a) ∪ Y := by
      intro y hy'
      obtain ⟨hp, ha⟩ := mem_filter.mp hy'
      exact mem_union.mpr ((mem_union.mp (hP hp)).imp_left fun h => mem_filter.mpr ⟨h, ha⟩)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rify at h
    linarith only [h, h0, hy]
  let s := P.card - (n + 1) / 4
  have hs : (s : ℝ) ≤ 253 * t := by
    by_cases h : s = 0
    · rw [h, Nat.cast_zero]; linarith only [ht]
    have hh : 4 * s + n ≤ 4 * P.card + 3 := by unfold s at h ⊢; omega
    rify at hh
    linarith only [hpu, ht, hh]
  have hdeg (x) (_hx : x ∈ P) : s ≤ (P.filter fun a => H.Adj x a).card := by
    have h := capacity H P x
    have h' := hd x
    unfold s
    omega
  let Δ := ⌊1250 * t⌋₊
  have hΔ : (Δ : ℝ) ≤ 1250 * t := Nat.floor_le (by linarith only [ht])
  have hsize : 2 * s + 2 * Δ < P.card := by
    have : 2 * (s : ℝ) + 2 * Δ < P.card := by linarith only [hpl, hs, hΔ, hn, ht]
    exact_mod_cast this
  obtain ⟨D, p, hdP, hdD, hp, hi⟩ := extract H P s Δ hdeg
    (fun x hx => Nat.le_floor (hpi x hx)) hsize
  let A := P \ D
  let Z := Y \ P
  have hd' : (D.card : ℝ) ≤ 253 * t := by rw [hdD]; exact hs
  have hz : (Z.card : ℝ) ≤ 250 * t :=
    le_trans (by exact_mod_cast card_le_card (show Z ⊆ Y from sdiff_subset)) hy
  have hcA : P.card = A.card + D.card := by
    exact (card_sdiff_add_card_eq_card hdP).symm
  have ha : (n : ℝ) / 4 - 255 * t ≤ A.card := by
    have hh := hcA
    rify at hh
    linarith only [hh, hd', hpl]
  have hzdeg (x) (hx : x ∈ Z) :
      D.card + Z.card ≤ (A.filter fun a => H.Adj x a).card := by
    obtain ⟨hxy, hxp⟩ := mem_sdiff.mp hx
    have hlt : 1000 * t < ((C.filter fun a => H.Adj x a).card : ℝ) := by
      exact lt_of_not_ge fun hh => hxp (mem_union.mpr (.inr (mem_filter.mpr ⟨hxy, hh⟩)))
    have hsub : C.filter (fun a => H.Adj x a) ⊆ A.filter (fun a => H.Adj x a) ∪ D := by
      intro a ha'
      obtain ⟨hac, he⟩ := mem_filter.mp ha'
      by_cases had : a ∈ D
      · exact mem_union_right _ had
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc hac, had⟩, he⟩)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rify at h ⊢
    linarith only [h, hlt, hz, hd', ht]
  obtain ⟨q, hq, hqi⟩ := extend H A D p hp hi Z hzdeg
  have hai (x) (hx : x ∈ A) : ((A.filter fun a => H.Adj x a).card : ℝ) ≤ 1250 * t := by
    have h := card_le_card (filter_subset_filter (fun a => H.Adj x a)
      (show A ⊆ P from sdiff_subset))
    exact le_trans (by exact_mod_cast h) (hpi x (mem_sdiff.mp hx).1)
  have miss (a) (ha' : a ∈ A) :
      ((univ.filter fun b => b ∉ A ∧ ¬ H.Adj a b).card : ℝ) ≤ 10000 * t := by
    have h := capacity H A a
    have h' := hd a
    rify at h h'
    linarith only [h, h', hai a ha', ha, ht]
  refine ⟨A, D ∪ Z, q, ?_, ?_, ?_, ?_, ?_, ?_, hqi, ?_, ?_⟩
  · intro x hx hx'
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hx'
    rcases mem_union.mp hx with h | h
    · exact h2 h
    · exact (mem_sdiff.mp h).2 h1
  · have h := card_union_le D Z
    rify at h
    linarith only [h, ht, hd', hz]
  · linarith only [ha, ht]
  · unfold s at hdD
    omega
  · exact sparse H A _ (by linarith only [ht]) fun a h =>
      by linarith only [hai a h, ht]
  · intro x hx
    exact ⟨(hq x hx).1, (hq x hx).2, miss _ (hq x hx).1⟩
  · intro b hb hx
    have hp' : b ∉ P := fun h => hb (mem_sdiff.mpr ⟨h, fun hh => hx (mem_union_left _ hh)⟩)
    have hb' : b ∉ Y := fun h => hx (mem_union_right _ (mem_sdiff.mpr ⟨h, hp'⟩))
    have h0 := ho b (fun h => hp' (hc h)) hb'
    have hsub : A.filter (fun a => ¬ H.Adj b a) ⊆ C.filter (fun a => ¬ H.Adj b a) ∪ Y := by
      intro a ha'
      obtain ⟨hm, he⟩ := mem_filter.mp ha'
      exact mem_union.mpr ((mem_union.mp (hP (mem_sdiff.mp hm).1)).imp_left
        fun h => mem_filter.mpr ⟨h, he⟩)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rify at h0 h ⊢
    linarith only [h0, h, hy, hn, ht]
  · intro a ha'
    rify
    linarith only [miss a ha', hn, ht]

end Quarter

theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro δ hδ hδ'
  let r := δ / 10000
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; linarith
  have he : r ^ 2 ≤ r := by nlinarith
  obtain ⟨N, hN⟩ := exists_nat_ge (1 / r)
  refine ⟨r ^ 2, by positivity, he.trans (by unfold r; linarith), N, ?_⟩
  intro n hNn H _ hd hS
  obtain ⟨S, hSc, hSe⟩ := hS
  let t := r * n
  have ht : 1 ≤ t := by
    have h := (div_le_iff₀ hr).mp (hN.trans (show (N : ℝ) ≤ n by exact_mod_cast hNn))
    simpa [t, mul_comm] using h
  have hn : 10000000 * t ≤ n := by
    unfold t
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Nat.cast_nonneg n) (by unfold r; linarith)
  have hs : (n : ℝ) / 4 - t ≤ S.card := by
    unfold t
    linarith only [hSc, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg n)]
  rw [← mul_pow] at hSe
  obtain ⟨C, Y, h1, h2, h3, h4, h5⟩ := Quarter.trim H S t ht hn hd hs hSe
  have hx : 10000 * t = δ * (n : ℝ) := by unfold t r; ring
  have hh := Quarter.clean H t ht hn hd C Y h1 h2 h3 h4 h5
  rw [hx, mul_assoc δ, ← sq, show (n : ℝ) / 4 - δ * n = (1 / 4 - δ) * n by ring] at hh
  exact hh
