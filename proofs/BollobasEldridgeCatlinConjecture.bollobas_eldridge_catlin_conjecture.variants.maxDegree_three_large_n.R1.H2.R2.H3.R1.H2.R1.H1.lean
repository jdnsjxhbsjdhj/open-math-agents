import OMAReductions.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H2_R1
import Mathlib

-- Credit: @MonMothma1ABY

/-!
# An exact half inducing a matching, with equitably bipartite remainder

In a maximum cut of a subcubic graph each side induces maximum degree at most one.
Choose the most balanced such cut. If side A has at least two more vertices than B,
moving a single vertex of A must strictly reduce the cut. In particular a vertex of
A with at most one neighbour across has no neighbour in A.

Give each vertex of A weight three minus its number of neighbours in B. The total
weight is at least three times the size difference, plus the sum of internal degrees
in B. Move vertices independently and require at most one new contact per component
of B. Among eligible vertices choose one of greatest weight. Its exclusion cost is
at most six plus the internal degrees of the reserved components. If no move is
possible, all positive weight is accounted for by the remaining matching edges.

This gives enough moves to leave exactly floor(n/2) vertices in A. The other side
is a union of paths, so stripping endpoints in pairs gives a balanced two-colouring.
The argument proves the split directly without using the supplied four-colouring.
-/


namespace SplitThree
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem best_cut (deg : ∀ x : V, G.degree x ≤ 3) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = univ ∧ B.card ≤ A.card ∧
      (∀ x ∈ A, (A.filter (G.Adj x)).card ≤ 1) ∧
      (∀ y ∈ B, (B.filter (G.Adj y)).card ≤ 1) ∧
      (B.card + 2 ≤ A.card → ∀ x ∈ A, (B.filter (G.Adj x)).card ≤ 1 →
        (A.filter (G.Adj x)).card = 0) := by
  let cut (A B : Finset V) := ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else (0 : ℕ)
  have sym (A B : Finset V) : cut A B = cut B A := by
    unfold cut
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    simp only [G.adj_comm (u := x) (v := y)]
  have ins (A B : Finset V) (x : V) (hx : x ∉ A) :
      cut (insert x A) B = (B.filter (G.Adj x)).card + cut A B := by
    simp [cut, sum_insert hx]
  -- Choose a maximum cut, breaking ties by the size of the larger part.
  let parts := univ.filter (fun p : Finset V × Finset V =>
    Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = univ)
  let score (p : Finset V × Finset V) := cut p.1 p.2
  let big (p : Finset V × Finset V) := max p.1.card p.2.card
  obtain ⟨p, hp, best⟩ := exists_max_image parts score ⟨(univ, ∅), by simp [parts]⟩
  obtain ⟨r, hr, tie⟩ := exists_min_image (parts.filter fun p' => score p' = score p) big
    ⟨p, mem_filter.mpr ⟨hp, rfl⟩⟩
  obtain ⟨hr, hrp⟩ := mem_filter.mp hr
  obtain ⟨dr, ur⟩ := (mem_filter.mp hr).2
  have orient : ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = univ ∧ B.card ≤ A.card ∧
      cut A B = score p ∧ max A.card B.card = big r := by
    rcases le_total r.2.card r.1.card with h | h
    · exact ⟨r.1, r.2, dr, ur, h, hrp, rfl⟩
    · exact ⟨r.2, r.1, dr.symm, (union_comm _ _).trans ur, h,
        (sym _ _).trans hrp, max_comm _ _⟩
  obtain ⟨A, B, dis, cover, ba, win, small⟩ := orient
  -- Moving x to the other side changes the cut by its internal minus external degree.
  have move (C D : Finset V) (dc : Disjoint C D) (uc : C ∪ D = univ)
      (wc : cut C D = score p) (bc : max C.card D.card = big r) (x : V) (hx : x ∈ C) :
      (C.filter (G.Adj x)).card ≤ 1 ∧
      (D.card + 2 ≤ C.card → (D.filter (G.Adj x)).card ≤ 1 →
        (C.filter (G.Adj x)).card = 0) := by
    have out : x ∉ D := Finset.disjoint_left.mp dc hx
    have mem : (C.erase x, insert x D) ∈ parts := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro y hy hy'
        obtain ⟨ne, inn⟩ := mem_erase.mp hy
        exact (mem_insert.mp hy').elim ne (Finset.disjoint_left.mp dc inn)
      · change C.erase x ∪ insert x D = univ
        rw [← uc]
        ext y
        by_cases h : y = x
        · simp [h, hx]
        · simp [h]
    have total : (C.filter (G.Adj x)).card + (D.filter (G.Adj x)).card ≤ 3 := by
      have sep := dc.mono (filter_subset (G.Adj x) C) (filter_subset (G.Adj x) D)
      rw [← card_union_of_disjoint sep, ← filter_union, uc,
        ← G.neighborFinset_eq_filter, G.card_neighborFinset_eq_degree]
      exact deg x
    have keep : (C.erase x).filter (G.Adj x) = C.filter (G.Adj x) := by
      ext y
      by_cases h : y = x
      · simp [h]
      · simp [h]
    have orig := ins (C.erase x) D x (notMem_erase _ _)
    rw [insert_erase hx, wc] at orig
    have next : score (C.erase x, insert x D) =
        (C.filter (G.Adj x)).card + cut (C.erase x) D := by
      change cut (C.erase x) (insert x D) = _
      rw [sym, ins D _ x out, keep, sym D]
    have opt := best _ mem
    refine ⟨by omega, ?_⟩
    intro gap low
    by_contra bad
    have eq : score (C.erase x, insert x D) = score p := by omega
    have siz := tie _ (mem_filter.mpr ⟨mem, eq⟩)
    change big r ≤ max (C.erase x).card (insert x D).card at siz
    rw [card_erase_of_mem hx, card_insert_of_notMem out] at siz
    omega
  have left := move A B dis cover win small
  have right := move B A dis.symm ((union_comm _ _).trans cover)
    ((sym B A).trans win) ((max_comm _ _).trans small)
  exact ⟨A, B, dis, cover, ba, fun x hx => (left x hx).1, fun y hy => (right y hy).1,
    fun gap x hx => (left x hx).2 gap⟩

end SplitThree

namespace SplitThree

open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
/-- If the new vertices meet distinct components of the old matching, the
union has maximum degree two and every nonempty subset has a leaf or isolate. -/
theorem transfer_forest (B S : Finset V) (dis : Disjoint B S)
    (hdB : ∀ y ∈ B, (B.filter (G.Adj y)).card ≤ 1)
    (hind : ∀ x ∈ S, ∀ z ∈ S, ¬ G.Adj x z)
    (hdS : ∀ x ∈ S, (B.filter (G.Adj x)).card ≤ 2)
    (uniq : ∀ y ∈ B, ∀ x ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj z y → x = z)
    (pair : ∀ y ∈ B, ∀ t ∈ B, G.Adj y t → ∀ x ∈ S, ∀ z ∈ S, G.Adj x y → ¬ G.Adj z t) :
    (∀ x ∈ B ∪ S, ((B ∪ S).filter (G.Adj x)).card ≤ 2) ∧
    (∀ T : Finset V, T ⊆ B ∪ S → T.Nonempty → ∃ x ∈ T, (T.filter (G.Adj x)).card ≤ 1) := by
  have parts (x : V) : ((B ∪ S).filter (G.Adj x)).card =
      (B.filter (G.Adj x)).card + (S.filter (G.Adj x)).card := by
    rw [filter_union, card_union_of_disjoint]
    exact dis.mono (filter_subset _ _) (filter_subset _ _)
  have noneS (x : V) (hx : x ∈ S) : S.filter (G.Adj x) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro z hz
    exact hind x hx z (mem_filter.mp hz).1 (mem_filter.mp hz).2
  have oneS (y : V) (hy : y ∈ B ∪ S) : (S.filter (G.Adj y)).card ≤ 1 := by
    rcases mem_union.mp hy with h | h
    · apply card_le_one.mpr
      intro x hx z hz
      exact uniq y h x (mem_filter.mp hx).1 z (mem_filter.mp hz).1
        (mem_filter.mp hx).2.symm (mem_filter.mp hz).2.symm
    · simp [noneS y h]
  constructor
  · intro y hy
    rw [parts]
    rcases mem_union.mp hy with h | h
    · exact Nat.add_le_add (hdB y h) (oneS y hy)
    · simpa [noneS y h] using hdS y h
  · intro T sub ne
    by_contra! many
    -- Every vertex has a neighbour in the old matching within T.
    have old (x : V) (hx : x ∈ T) : ∃ y ∈ T, y ∈ B ∧ G.Adj x y := by
      by_contra! miss
      apply (many x hx).not_ge
      refine le_trans (card_le_card ?_) (oneS x (sub hx))
      intro y hy
      obtain ⟨ht, adj⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨(mem_union.mp (sub ht)).resolve_left
        (fun hb => miss y ht hb adj), adj⟩
    -- Both ends of any old edge in T must also meet S, which is forbidden.
    have fresh (y : V) (ht : y ∈ T) (hb : y ∈ B) : ∃ x ∈ S, G.Adj x y := by
      have big := lt_of_lt_of_le (many y ht) (card_le_card (filter_subset_filter (G.Adj y) sub))
      rw [parts] at big
      have bound := hdB y hb
      have pos : 0 < (S.filter (G.Adj y)).card := by omega
      obtain ⟨x, hx⟩ := card_pos.mp pos
      exact ⟨x, (mem_filter.mp hx).1, (mem_filter.mp hx).2.symm⟩
    obtain ⟨a, ha⟩ := ne
    obtain ⟨y, hyt, hyb, _⟩ := old a ha
    obtain ⟨t, htt, htb, e⟩ := old y hyt
    obtain ⟨x, hx, ex⟩ := fresh y hyt hyb
    obtain ⟨z, hz, ez⟩ := fresh t htt htb
    exact pair y hyb t htb e x hx z hz ex ez

end SplitThree

namespace SplitThree
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
theorem path_balance (S : Finset V)
    (hd : ∀ x ∈ S, (S.filter (G.Adj x)).card ≤ 2)
    (hf : ∀ T : Finset V, T ⊆ S → T.Nonempty → ∃ x ∈ T, (T.filter (G.Adj x)).card ≤ 1) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = S ∧
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) ∧
      A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 := by
  have add {a : V} {T : Finset V} (ind : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y)
      (free : ∀ y ∈ T, ¬ G.Adj a y) :
      ∀ x ∈ insert a T, ∀ y ∈ insert a T, ¬ G.Adj x y := by
    intro x hx y hy
    rcases mem_insert.mp hx with rfl | hxT <;> rcases mem_insert.mp hy with rfl | hyT
    · exact G.loopless.irrefl _
    · exact free _ hyT
    · exact fun h => free _ hxT h.symm
    · exact ind _ hxT _ hyT
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · exact ⟨∅, ∅, by simp⟩
    obtain ⟨x, hx, leaf⟩ := hf S (Subset.rfl) hS
    -- Orient the two parts of a smaller solution to meet a specified condition.
    have peel (T : Finset V) (sub : T ⊂ S) (C : Finset V → Finset V → Prop)
        (choice : ∀ A B : Finset V, Disjoint A B → A ∪ B = T → C A B ∨ C B A) :
        ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = T ∧
          (∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) ∧ (∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b) ∧
          A.card ≤ B.card + 1 ∧ B.card ≤ A.card + 1 ∧ C A B := by
      obtain ⟨A, B, dis, eq, ia, ib, ca, cb⟩ := ih T sub
        (fun z hz => (card_le_card (filter_subset_filter _ sub.1)).trans (hd z (sub.1 hz)))
        (fun U hU => hf U (hU.trans sub.1))
      rcases choice A B dis eq with hab | hba
      · exact ⟨A, B, dis, eq, ia, ib, ca, cb, hab⟩
      · exact ⟨B, A, dis.symm, (union_comm _ _).trans eq, ib, ia, cb, ca, hba⟩
    by_cases has : ∃ y ∈ S, G.Adj x y
    · obtain ⟨y, hy, xy⟩ := has
      have one : ((S.erase x).filter (G.Adj y)).card ≤ 1 := by
        rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hx, xy.symm⟩)]
        have := hd y hy
        omega
      have sub : (S.erase x).erase y ⊂ S := (erase_subset _ _).trans_ssubset (erase_ssubset hx)
      -- Only one part can contain a remaining neighbor of y.
      obtain ⟨A, B, dis, eq, ia, ib, ca, cb, free⟩ := peel _ sub
        (fun A _ => ∀ z ∈ A, ¬ G.Adj y z) (by
          intro A B dis eq
          by_cases h : ∃ z ∈ A, G.Adj y z
          · obtain ⟨z, hz, yz⟩ := h
            right
            intro w hw yw
            have incl : A ∪ B ⊆ S.erase x := eq ▸ erase_subset _ _
            have same := card_le_one.mp one z (mem_filter.mpr ⟨incl (mem_union_left _ hz), yz⟩)
              w (mem_filter.mpr ⟨incl (mem_union_right _ hw), yw⟩)
            exact disjoint_left.mp dis hz (same.symm ▸ hw)
          · exact Or.inl fun z hz yz => h ⟨z, hz, yz⟩)
      have ha (z : V) (hz : z ∈ A) := mem_erase.mp (eq ▸ mem_union_left B hz :
        z ∈ (S.erase x).erase y)
      have hb (z : V) (hz : z ∈ B) := mem_erase.mp (eq ▸ mem_union_right A hz :
        z ∈ (S.erase x).erase y)
      have xa : x ∉ A := fun h => notMem_erase _ _ (ha _ h).2
      have xb : x ∉ B := fun h => notMem_erase _ _ (hb _ h).2
      have ya : y ∉ A := fun h => (ha _ h).1 rfl
      have yb : y ∉ B := fun h => (hb _ h).1 rfl
      refine ⟨insert y A, insert x B, ?_, ?_, add ia free, add ib ?_, ?_, ?_⟩
      · simp [disjoint_insert_left, disjoint_insert_right, xy.ne, yb, xa, dis]
      · rw [insert_union, union_insert, eq, insert_comm y x, insert_erase (mem_erase.mpr
          ⟨xy.ne.symm, hy⟩), insert_erase hx]
      · intro z hz xz
        exact (hb _ hz).1 (card_le_one.mp leaf z
          (mem_filter.mpr ⟨(mem_erase.mp (hb _ hz).2).2, xz⟩) y (mem_filter.mpr ⟨hy, xy⟩))
      · rw [card_insert_of_notMem ya, card_insert_of_notMem xb]; omega
      · rw [card_insert_of_notMem ya, card_insert_of_notMem xb]; omega
    · -- Isolated vertices go on the smaller side.
      obtain ⟨A, B, dis, eq, ia, ib, _, cb, le⟩ := peel _ (erase_ssubset hx)
        (fun A B => A.card ≤ B.card) (fun _ _ _ _ => le_total _ _)
      have incl : A ∪ B ⊆ S.erase x := eq.subset
      have xa : x ∉ A := fun h => notMem_erase _ _ (incl (mem_union_left _ h))
      have xb : x ∉ B := fun h => notMem_erase _ _ (incl (mem_union_right _ h))
      refine ⟨insert x A, B, disjoint_insert_left.mpr ⟨xb, dis⟩,
        by rw [insert_union, eq, insert_erase hx], add ia ?_, ib, ?_, ?_⟩
      · exact fun z hz xz => has ⟨z, (mem_erase.mp (incl (mem_union_left _ hz))).2, xz⟩
      · rw [card_insert_of_notMem xa]; omega
      · rw [card_insert_of_notMem xa]; omega

end SplitThree

namespace SplitThree
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]

def Enough (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ A B : Finset V, Disjoint A B → A ∪ B = univ → B.card + 2 ≤ A.card →
    (∀ x ∈ A, (A.filter (G.Adj x)).card ≤ 1) →
    (∀ y ∈ B, (B.filter (G.Adj y)).card ≤ 1) →
    (∀ x ∈ A, (B.filter (G.Adj x)).card ≤ 1 → (A.filter (G.Adj x)).card = 0) →
    ∃ S : Finset V, S ⊆ A ∧ S.card = A.card - Fintype.card V / 2 ∧
      (∀ x ∈ S, ∀ z ∈ S, ¬ G.Adj x z) ∧
      (∀ x ∈ S, (B.filter (G.Adj x)).card ≤ 2) ∧
      (∀ y ∈ B, ∀ x ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj z y → x = z) ∧
      (∀ y ∈ B, ∀ t ∈ B, G.Adj y t → ∀ x ∈ S, ∀ z ∈ S, G.Adj x y → ¬ G.Adj z t)

theorem finish {n : ℕ} (F : SimpleGraph (Fin n)) [DecidableRel F.Adj]
    (deg : ∀ x : Fin n, F.degree x ≤ 3) (h : Enough F) :
    ∃ d : Fin n → Fin 3,
      (∀ u v : Fin n, F.Adj u v → d u = d v → d u = 2) ∧
      (∀ u v w : Fin n, d u = 2 → d v = 2 → d w = 2 → F.Adj u v → F.Adj u w → v = w) ∧
      (Finset.univ.filter fun v => d v = 2).card = n / 2 ∧
      (Finset.univ.filter fun v => d v = 0).card ≤ (Finset.univ.filter fun v => d v = 1).card + 1 ∧
      (Finset.univ.filter fun v => d v = 1).card ≤ (Finset.univ.filter fun v => d v = 0).card + 1 := by
  -- Separate a matching of the required size from a union of paths.
  have split : ∃ H R : Finset (Fin n), Disjoint H R ∧ H ∪ R = univ ∧ H.card = n / 2 ∧
      (∀ x ∈ H, (H.filter (F.Adj x)).card ≤ 1) ∧
      (∀ x ∈ R, (R.filter (F.Adj x)).card ≤ 2) ∧
      (∀ T : Finset (Fin n), T ⊆ R → T.Nonempty → ∃ x ∈ T, (T.filter (F.Adj x)).card ≤ 1) := by
    obtain ⟨A, B, dis, cover, ba, da, db, low⟩ := best_cut F deg
    have total : A.card + B.card = n := by
      rw [← card_union_of_disjoint dis, cover, card_univ, Fintype.card_fin]
    by_cases gap : B.card + 2 ≤ A.card
    · obtain ⟨S, sub, size, ind, ds, uniq, pair⟩ := h A B dis cover gap da db (low gap)
      rw [Fintype.card_fin] at size
      refine ⟨A \ S, B ∪ S, ?_, ?_, ?_, ?_,
        transfer_forest F B S (dis.symm.mono_right sub) db ind ds uniq pair⟩
      · exact disjoint_union_right.mpr
          ⟨dis.mono_left sdiff_subset, disjoint_left.mpr fun _ hx => (mem_sdiff.mp hx).2⟩
      · rw [union_comm B S, ← union_assoc, sdiff_union_of_subset sub, cover]
      · rw [card_sdiff_of_subset sub, size]; omega
      · intro x hx
        exact (card_le_card (filter_subset_filter _ (show A \ S ⊆ A from sdiff_subset))).trans
          (da x (mem_sdiff.mp hx).1)
    · refine ⟨B, A, dis.symm, (union_comm B A).trans cover, by omega, db,
        fun x hx => (da x hx).trans (by decide), ?_⟩
      rintro T sub ⟨x, hx⟩
      exact ⟨x, hx, (card_le_card (filter_subset_filter _ sub)).trans (da x (sub hx))⟩
  obtain ⟨H, R, dis, cover, size, matchH, dr, leaf⟩ := split
  obtain ⟨X, Y, sep, eq, ix, iy, cx, cy⟩ := path_balance F R dr leaf
  let d (v : Fin n) : Fin 3 := if v ∈ X then 0 else if v ∈ Y then 1 else 2
  have zero (v : Fin n) : d v = 0 ↔ v ∈ X := by
    by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;> simp [d, hx, hy]
  have one (v : Fin n) : d v = 1 ↔ v ∈ Y := by
    by_cases hx : v ∈ X
    · simp [d, hx, disjoint_left.mp sep hx]
    · simp [d, hx]
  have two (v : Fin n) : d v = 2 ↔ v ∈ H := by
    by_cases hv : v ∈ H
    · have out := disjoint_left.mp dis hv
      rw [← eq, mem_union, not_or] at out
      simp [d, hv, out.1, out.2]
    · have hin : v ∈ H ∪ R := cover.symm ▸ mem_univ _
      have hr := (mem_union.mp hin).resolve_left hv
      rw [← eq, mem_union] at hr
      rcases hr with hx | hy
      · simp [d, hx, hv]
      · simp [d, hy, hv, disjoint_right.mp sep hy]
  have classes {j : Fin 3} {T : Finset (Fin n)} (ht : ∀ v, d v = j ↔ v ∈ T) :
      (univ.filter fun v => d v = j) = T := by ext v; simp [ht]
  refine ⟨d, ?_, ?_, ?_⟩
  · intro u v adj same
    by_cases hx : u ∈ X
    · exact (ix u hx v ((zero v).mp (same.symm.trans ((zero u).mpr hx))) adj).elim
    by_cases hy : u ∈ Y
    · exact (iy u hy v ((one v).mp (same.symm.trans ((one u).mpr hy))) adj).elim
    · simp [d, hx, hy]
  · intro u v w hu hv hw uv uw
    exact card_le_one.mp (matchH u ((two u).mp hu))
      v (mem_filter.mpr ⟨(two v).mp hv, uv⟩) w (mem_filter.mpr ⟨(two w).mp hw, uw⟩)
  · rw [classes two, classes zero, classes one]
    exact ⟨size, cx, cy⟩

end SplitThree
open Finset SimpleGraph

namespace SplitThree
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev N (B : Finset V) (x : V) := B.filter (G.Adj x)

omit [Fintype V] [DecidableEq V] in
private lemma incidences (X Y : Finset V) :
    ∑ x ∈ X, #(N G Y x) = ∑ y ∈ Y, #(N G X y) := by
  simp only [N, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm x y]

private lemma cross_cap (deg : ∀ x : V, G.degree x ≤ 3) {A B : Finset V} (dis : Disjoint A B)
    (x : V) : #(N G A x) + #(N G B x) ≤ 3 := by
  rw [← card_union_of_disjoint (dis.mono (filter_subset (G.Adj x) A)
    (filter_subset (G.Adj x) B)), ← filter_union]
  apply le_trans _ (deg x)
  rw [← G.card_neighborFinset_eq_degree]
  exact card_le_card fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2

private def W (B X : Finset V) := ∑ x ∈ X, (3 - #(N G B x))
private def rent (B Y : Finset V) := ∑ y ∈ Y, #(N G B y)

private lemma weight_eq (deg : ∀ x : V, G.degree x ≤ 3) {X B : Finset V}
    (dis : Disjoint X B) :
    W G B X + (∑ x ∈ X, #(N G B x)) = 3 * X.card := by
  unfold W
  rw [← sum_add_distrib]
  calc
    _ = ∑ _x ∈ X, 3 := sum_congr rfl fun x _ => Nat.sub_add_cancel
      (le_trans (Nat.le_add_left _ _) (cross_cap G deg dis x))
    _ = _ := by simp [mul_comm]

private lemma overall (deg : ∀ x : V, G.degree x ≤ 3) {A B : Finset V}
    (dis : Disjoint A B) :
    3 * A.card + rent G B B ≤ 3 * B.card + W G B A := by
  have h := weight_eq G deg dis
  rw [incidences] at h
  have h' := sum_le_sum (s := B) (fun y _ => cross_cap G deg dis y)
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h'
  unfold rent
  omega

private def Free (B : Finset V) (x : V) : Prop :=
  ∀ y ∈ N G B x, ∀ z ∈ N G B x, ¬ G.Adj y z

omit [Fintype V] in
private lemma not_free_pair {B : Finset V} {x : V} (hx : ¬ Free G B x) :
    2 ≤ #(N G B x) ∧
      (∀ y ∈ N G B x, #(N G B x) ≤ 2 → 1 ≤ #(N G B y)) := by
  unfold Free at hx
  push Not at hx
  obtain ⟨u, hu, v, hv, huv⟩ := hx
  have hs : ({u,v} : Finset V) ⊆ N G B x := by
    simp only [insert_subset_iff, singleton_subset_iff]; exact ⟨hu, hv⟩
  have hc : #({u,v} : Finset V) = 2 := card_pair huv.ne
  refine ⟨hc ▸ card_le_card hs, ?_⟩
  intro y hy h
  rw [← eq_of_subset_of_card_le hs (h.trans_eq hc.symm)] at hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact card_pos.mpr ⟨v, mem_filter.mpr ⟨(mem_filter.mp hv).1, huv⟩⟩
  · exact card_pos.mpr ⟨u, mem_filter.mpr ⟨(mem_filter.mp hu).1, huv.symm⟩⟩


/-- If every candidate meets both ends of an edge of B, each candidate
uses two incidences and each endpoint can supply at most two. -/
private lemma blocked_bound (deg : ∀ x : V, G.degree x ≤ 3)
    {B X Y : Finset V} (dis : Disjoint X B) (hy : Y ⊆ B)
    (small : ∀ x ∈ X, #(N G B x) ≤ 2)
    (stay : ∀ x ∈ X, N G B x ⊆ Y)
    (bad : ∀ x ∈ X, ¬ Free G B x) : W G B X ≤ rent G B Y := by
  have eq (x : V) (hx : x ∈ X) : #(N G B x) = 2 :=
    le_antisymm (small x hx) (not_free_pair G (bad x hx)).1
  have hW : W G B X = X.card := by
    unfold W
    rw [sum_congr rfl (g := fun _ => 1) (fun x hx => by rw [eq x hx])]
    simp
  have bound (y : V) (h : y ∈ Y) : #(N G X y) ≤ 2 * #(N G B y) := by
    by_cases hz : (N G X y).Nonempty
    · obtain ⟨x, hx⟩ := hz
      obtain ⟨hx, hxy⟩ := mem_filter.mp hx
      have hp := (not_free_pair G (bad x hx)).2 y (mem_filter.mpr ⟨hy h, hxy.symm⟩) (small x hx)
      have hcap := cross_cap G deg dis y
      omega
    · rw [not_nonempty_iff_eq_empty.mp hz, card_empty]
      exact Nat.zero_le _
  have cnt : ∑ x ∈ X, #(N G Y x) = 2 * X.card := by
    calc
      _ = ∑ _x ∈ X, 2 := by
        apply sum_congr rfl
        intro x hx
        have ex : N G Y x = N G B x := Subset.antisymm (filter_subset_filter _ hy)
          (fun _ h => mem_filter.mpr ⟨stay x hx h, (mem_filter.mp h).2⟩)
        rw [ex, eq x hx]
      _ = _ := by simp [mul_comm]
  rw [incidences] at cnt
  have hall := sum_le_sum bound
  rw [← mul_sum, cnt] at hall
  rw [hW]
  unfold rent
  omega

private def near (B D : Finset V) : Finset V :=
  D ∪ D.biUnion (N G B)

omit [Fintype V] in
/-- If D consists of the neighbours of the vertex we move, reserve D and
all their B-partners. Every extra vertex accounts for two internal incidences. -/
private lemma near_cost {B D : Finset V} (sub : D ⊆ B)
    (ind : ∀ y ∈ D, ∀ z ∈ D, ¬ G.Adj y z) :
    2 * (#(near G B D) - D.card) ≤ rent G B (near G B D) := by
  let U := D.biUnion (N G B)
  have hdis : Disjoint D U := by
    apply Finset.disjoint_left.mpr
    intro z hz h
    obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp h
    exact ind y hy z hz (mem_filter.mp hyz).2
  have hu : U.card ≤ ∑ y ∈ D, #(N G B y) := card_biUnion_le
  have hu' : U.card ≤ ∑ z ∈ U, #(N G B z) := by
    calc
      _ = ∑ _z ∈ U, 1 := by simp
      _ ≤ _ := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨y, hy, hyz⟩ := mem_biUnion.mp hz
        exact card_pos.mpr ⟨y, mem_filter.mpr ⟨sub hy, (mem_filter.mp hyz).2.symm⟩⟩
  change 2 * (#(D ∪ U) - D.card) ≤ ∑ y ∈ D ∪ U, #(N G B y)
  rw [card_union_of_disjoint hdis, sum_union hdis]
  omega


private def Remove (X R : Finset V) (x : V) :=
  X.filter fun z => z = x ∨ G.Adj x z ∨ (N G R z).Nonempty

omit [Fintype V] in
private lemma near_closed {B D : Finset V} (sub : D ⊆ B)
    (matchB : ∀ y ∈ B, #(N G B y) ≤ 1)
    (y : V) (hy : y ∈ near G B D) : N G B y ⊆ near G B D := by
  intro t ht
  rcases mem_union.mp hy with h | h
  · exact mem_union_right _ (mem_biUnion.mpr ⟨y, h, ht⟩)
  · obtain ⟨a, ha, hay⟩ := mem_biUnion.mp h
    obtain ⟨hyB,hya⟩ := mem_filter.mp hay
    have e : t = a := card_le_one.mp (matchB y hyB) _ ht _ (mem_filter.mpr ⟨sub ha, hya.symm⟩)
    exact mem_union_left _ (e.symm ▸ ha)

omit [Fintype V] in
private lemma removal_count {X R : Finset V} {x : V} (hx : x ∈ X) :
    #(Remove G X R x) + #(N G R x) ≤ 1 + #(N G X x) + ∑ z ∈ X, #(N G R z) := by
  let T := (X.erase x).filter (fun z => (N G R z).Nonempty)
  have hsub : Remove G X R x ⊆ insert x (N G X x ∪ T) := by
    intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    by_cases e : z = x
    · exact mem_insert.mpr (Or.inl e)
    refine mem_insert.mpr (Or.inr ?_)
    rcases h with h|h|h
    · exact (e h).elim
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨e, hz⟩, h⟩)
  have ht : T.card ≤ ∑ z ∈ X.erase x, #(N G R z) := by
    calc
      _ = ∑ _z ∈ T, 1 := by simp
      _ ≤ ∑ z ∈ T, #(N G R z) := sum_le_sum fun z hz => card_pos.mpr (mem_filter.mp hz).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have h := (card_le_card hsub).trans (card_insert_le _ _)
  have hc := card_union_le (N G X x) T
  have he := sum_erase_add _ (fun z => #(N G R z)) hx
  omega

/-- The cost of choosing a candidate and excluding all conflicting candidates
is at most six plus the incidence count of the B-edges removed. -/
private lemma choose_cost (deg : ∀ x : V, G.degree x ≤ 3)
    {X B : Finset V} (dis : Disjoint X B)
    {x : V} (hx : x ∈ X) (free : Free G B x) (small : #(N G B x) ≤ 2)
    (best : ∀ z ∈ X, #(N G B x) ≤ #(N G B z))
    (ma : #(N G X x) ≤ 1) (strict : #(N G B x) ≤ 1 → #(N G X x) = 0) :
    let R := near G B (N G B x)
    W G B (Remove G X R x) ≤ 6 + rent G B R := by
  intro R
  have hD : N G B x ⊆ R := subset_union_left
  have hR : R ⊆ B := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨_, _, hz⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hz).1
  have he : N G R x = N G B x :=
    Subset.antisymm (filter_subset_filter _ hR) (fun _ h => mem_filter.mpr ⟨hD h, (mem_filter.mp h).2⟩)
  have hbound := near_cost G (filter_subset (G.Adj x) B) free
  change 2 * (#R - #(N G B x)) ≤ rent G B R at hbound
  have hcap : (∑ z ∈ X, #(N G R z)) + rent G B R ≤ 3 * #R := by
    rw [incidences]
    unfold rent
    rw [← sum_add_distrib]
    exact (sum_le_sum fun y _ => cross_cap G deg dis y).trans_eq (by simp [mul_comm])
  have hr := removal_count G (R := R) hx
  rw [he] at hr
  have hw : W G B (Remove G X R x) ≤ #(Remove G X R x) * (3 - #(N G B x)) := by
    unfold W
    simpa only [sum_const, smul_eq_mul] using
      (sum_le_sum (s := Remove G X R x) fun z hz =>
        Nat.sub_le_sub_left (best z (mem_filter.mp hz).1) 3)
  have he0 : #(N G B x) = 0 → #R = 0 := by
    intro h
    simp [R, near, card_eq_zero.mp h]
  interval_cases h : #(N G B x)
  · have := he0 rfl
    have := strict (by decide)
    omega
  · have := strict (by decide)
    omega
  · omega


/-- A set of transferable vertices. Each component of B (an edge or a vertex)
has at most one edge to the chosen vertices. -/
private def Safe (B S : Finset V) : Prop :=
  (∀ x ∈ S, ∀ z ∈ S, ¬ G.Adj x z) ∧
  (∀ x ∈ S, #(N G B x) ≤ 2) ∧
  (∀ y ∈ B, ∀ x ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj z y → x = z) ∧
  (∀ y ∈ B, ∀ t ∈ B, G.Adj y t → ∀ x ∈ S, ∀ z ∈ S, G.Adj x y → ¬ G.Adj z t)

omit [Fintype V] in
private lemma safe_insert {B S : Finset V} {x : V}
    (free : Free G B x) (small : #(N G B x) ≤ 2)
    (safe : Safe G B S) (nonadj : ∀ z ∈ S, ¬ G.Adj x z)
    (avoid : ∀ z ∈ S, ∀ y ∈ near G B (N G B x), ¬ G.Adj z y) :
    Safe G B (insert x S) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    rcases mem_insert.mp hu with rfl|huS <;> rcases mem_insert.mp hv with rfl|hvS
    · exact G.loopless.irrefl _
    · exact nonadj _ hvS
    · exact fun h => nonadj _ huS h.symm
    · exact safe.1 _ huS _ hvS
  · intro u hu
    rcases mem_insert.mp hu with rfl|huS
    · exact small
    · exact safe.2.1 _ huS
  · intro y hy u hu v hv huy hvy
    rcases mem_insert.mp hu with rfl|huS <;> rcases mem_insert.mp hv with rfl|hvS
    · rfl
    · exact (avoid _ hvS _ (mem_union_left _ (mem_filter.mpr ⟨hy, huy⟩)) hvy).elim
    · exact (avoid _ huS _ (mem_union_left _ (mem_filter.mpr ⟨hy, hvy⟩)) huy).elim
    · exact safe.2.2.1 _ hy _ huS _ hvS huy hvy
  · intro y hy t ht hyt u hu v hv huy hvt
    rcases mem_insert.mp hu with rfl|huS <;> rcases mem_insert.mp hv with rfl|hvS
    · exact free _ (mem_filter.mpr ⟨hy, huy⟩) _ (mem_filter.mpr ⟨ht, hvt⟩) hyt
    · exact avoid _ hvS _ (mem_union_right _ (mem_biUnion.mpr
        ⟨y, mem_filter.mpr ⟨hy, huy⟩, mem_filter.mpr ⟨ht, hyt⟩⟩)) hvt
    · exact avoid _ huS _ (mem_union_right _ (mem_biUnion.mpr
        ⟨t, mem_filter.mpr ⟨ht, hvt⟩, mem_filter.mpr ⟨hy, hyt.symm⟩⟩)) huy
    · exact safe.2.2.2 y hy t ht hyt u huS v hvS huy hvt


private lemma greedy (deg : ∀ x : V, G.degree x ≤ 3)
    {A B : Finset V} (dis : Disjoint A B)
    (ma : ∀ x ∈ A, #(N G A x) ≤ 1)
    (mb : ∀ y ∈ B, #(N G B y) ≤ 1)
    (strict : ∀ x ∈ A, #(N G B x) ≤ 1 → #(N G A x) = 0)
    (X Y : Finset V) (xa : X ⊆ A) (yb : Y ⊆ B)
    (small : ∀ x ∈ X, #(N G B x) ≤ 2)
    (stay : ∀ x ∈ X, N G B x ⊆ Y)
    (closed : ∀ y ∈ Y, N G B y ⊆ Y) :
    ∃ S ⊆ X, Safe G B S ∧ W G B X ≤ 6 * S.card + rent G B Y := by
  classical
  induction X using Finset.strongInductionOn generalizing Y with
  | _ X ih =>
  by_cases can : (X.filter (Free G B)).Nonempty
  · obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image _ (fun z => #(N G B z)) can
    obtain ⟨hx, free⟩ := mem_filter.mp hx
    have best : ∀ z ∈ X, #(N G B x) ≤ #(N G B z) := by
      intro z hz
      by_cases h : Free G B z
      · exact hmin z (mem_filter.mpr ⟨hz, h⟩)
      · exact (small x hx).trans (not_free_pair G h).1
    let R := near G B (N G B x)
    let K := Remove G X R x
    have kx : K ⊆ X := filter_subset _ _
    have hk : x ∈ K := mem_filter.mpr ⟨hx, Or.inl rfl⟩
    have ry : R ⊆ Y := by
      intro t ht
      rcases mem_union.mp ht with h|h
      · exact stay x hx h
      · obtain ⟨y, hy, ht⟩ := mem_biUnion.mp h
        exact closed y (stay x hx hy) ht
    have rem : X \ K ⊂ X :=
      ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hx)).2 hk⟩
    have outside (z : V) (hz : z ∈ X \ K) :
        ¬ G.Adj x z ∧ ∀ y ∈ R, ¬ G.Adj z y := by
      obtain ⟨hz, h⟩ := mem_sdiff.mp hz
      exact ⟨fun e => h (mem_filter.mpr ⟨hz, Or.inr (Or.inl e)⟩), fun y hy e =>
        h (mem_filter.mpr ⟨hz, Or.inr (Or.inr ⟨y, mem_filter.mpr ⟨hy, e⟩⟩)⟩)⟩
    have hstay : ∀ z ∈ X \ K, N G B z ⊆ Y \ R := by
      intro z hz t ht
      exact mem_sdiff.mpr ⟨stay z (mem_sdiff.mp hz).1 ht,
        fun h => (outside z hz).2 t h (mem_filter.mp ht).2⟩
    have hclosed : ∀ z ∈ Y \ R, N G B z ⊆ Y \ R := by
      intro z hz t ht
      obtain ⟨hy, hr⟩ := mem_sdiff.mp hz
      refine mem_sdiff.mpr ⟨closed z hy ht, fun h => hr ?_⟩
      exact near_closed G (filter_subset (G.Adj x) B) mb t h
        (mem_filter.mpr ⟨yb hy, (mem_filter.mp ht).2.symm⟩)
    obtain ⟨S, hs, safe, hw⟩ := ih _ rem (Y \ R) (sdiff_subset.trans xa) (sdiff_subset.trans yb)
      (fun z hz => small z (mem_sdiff.mp hz).1) hstay hclosed
    have step := safe_insert G free (small x hx) safe
      (fun z hz => (outside z (hs hz)).1) (fun z hz => (outside z (hs hz)).2)
    refine ⟨insert x S, insert_subset hx (hs.trans sdiff_subset), step, ?_⟩
    have hdeg : #(N G X x) ≤ #(N G A x) := card_le_card (filter_subset_filter _ xa)
    have hcost : W G B K ≤ 6 + rent G B R :=
      choose_cost G deg (dis.mono_left xa) hx free (small x hx) best (hdeg.trans (ma x (xa hx)))
        (fun h => Nat.eq_zero_of_le_zero (hdeg.trans_eq (strict x (xa hx) h)))
    have wx : W G B (X \ K) + W G B K = W G B X := sum_sdiff kx
    have wy : rent G B (Y \ R) + rent G B R = rent G B Y := sum_sdiff ry
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (hs h)).2 hk)]
    omega
  · have bad : ∀ x ∈ X, ¬ Free G B x :=
      fun x hx h => can ⟨x, mem_filter.mpr ⟨hx, h⟩⟩
    refine ⟨∅, empty_subset _, by simp [Safe], ?_⟩
    simpa using blocked_bound G deg (dis.mono_left xa) yb small stay bad


theorem enough_moves (deg : ∀ x : V, G.degree x ≤ 3) : Enough G := by
  intro A B dis cover _ ma mb strict
  let X := A.filter (fun x => #(N G B x) ≤ 2)
  have hx : X ⊆ A := filter_subset _ _
  have heq : W G B X = W G B A := by
    apply sum_subset hx
    intro x h h'
    have hb : ¬ #(N G B x) ≤ 2 := fun k => h' (mem_filter.mpr ⟨h, k⟩)
    omega
  obtain ⟨S, hs, safe, bound⟩ := greedy G deg dis ma mb strict X B hx (Subset.refl _)
    (fun _ h => (mem_filter.mp h).2) (fun _ _ => filter_subset _ _) (fun _ _ => filter_subset _ _)
  rw [heq] at bound
  have total : A.card + B.card = Fintype.card V := by
    rw [← card_union_of_disjoint dis, cover, card_univ]
  have h := overall G deg dis
  have big : A.card - Fintype.card V / 2 ≤ S.card := by omega
  obtain ⟨T, sub, size⟩ := exists_subset_card_eq big
  refine ⟨T, sub.trans (hs.trans hx), size, fun x ex z ez => safe.1 _ (sub ex) _ (sub ez),
    fun x ex => safe.2.1 x (sub ex), ?_, ?_⟩
  · exact fun y hy x ex z ez => safe.2.2.1 y hy x (sub ex) z (sub ez)
  · exact fun y hy t ht e x ex z ez => safe.2.2.2 y hy t ht e x (sub ex) z (sub ez)

end SplitThree


theorem OMA.solution : OMA.R_BollobasEldridgeCatlinConjecture_bollobas_eldridge_catlin_conjecture_variants_maxDegree_three_large_n_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro n F _ _ hΔ _ _
  have deg : ∀ x, F.degree x ≤ 3 := fun x => (F.degree_le_maxDegree x).trans hΔ
  exact SplitThree.finish F deg (SplitThree.enough_moves F deg)

