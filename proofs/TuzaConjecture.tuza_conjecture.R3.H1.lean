import OMAReductions.R_TuzaConjecture_tuza_conjecture_R3

/-
A cover from marked triangles with private pages. This implements the
exchange in the R3 reduction, inspired by Vuong (arXiv:2612.12882, §6).

After a missed triangle J is fixed, d packing triangles share an edge
with J. Each has at least d available tips outside J. When d = 3, all
three edges of J are used and privacy rules out every tip inside J.
When two bases meet, avoid the previous tip. For disjoint bases avoid
the previous base's vertex outside J. Both rules cost at most one tip.
-/

namespace TuzaExchange

open scoped BigOperators

variable {V : Type*}

def Sep (t u : Finset V) : Prop :=
  ∀ e : Finset V, e.card = 2 → e ⊆ t → e ⊆ u → False

def Pack (T : Finset V → Prop) (P : Finset (Finset V)) : Prop :=
  (∀ t ∈ P, T t) ∧
  ∀ t ∈ P, ∀ u ∈ P, t ≠ u → Sep t u

private theorem flipSep {t u : Finset V} (h : Sep t u) : Sep u t :=
  fun e he hu ht => h e he ht hu

private theorem common {t u : Finset V} (h : ¬ Sep t u) :
    ∃ e : Finset V, e.card = 2 ∧ e ⊆ t ∧ e ⊆ u := by
  by_contra hn
  exact h (fun e he ht hu => hn ⟨e, he, ht, hu⟩)

private theorem outside {α : Type*} {A C : Finset α} (h : C.card < A.card) :
    ∃ x ∈ A, x ∉ C := by
  classical
  by_contra hn
  have hs : A ⊆ C := by
    intro x hx
    by_contra hxc
    exact hn ⟨x, hx, hxc⟩
  exact (not_le_of_gt h) (Finset.card_le_card hs)

private theorem edgeCount {t : Finset V} (ht : t.card = 3) :
    (t.powersetCard 2).card = 3 := by
  rw [Finset.card_powersetCard, ht]
  decide

private theorem noSelf {t : Finset V} (ht : t.card = 3) : ¬ Sep t t := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (show 0 < (t.powersetCard 2).card by
    rw [edgeCount ht]
    decide)
  obtain ⟨hes, hec⟩ := Finset.mem_powersetCard.mp he
  exact fun h => h e hec hes hes

variable [DecidableEq V]

-- If x is absent from the opposite side, delete it from this side.
private theorem strip {e b s : Finset V} {x : V}
    (h : e ⊆ insert x b) (hs : e ⊆ s) (hx : x ∉ s) : e ⊆ b := by
  intro z hz
  rcases Finset.mem_insert.mp (h hz) with rfl | hb
  · exact (hx (hs hz)).elim
  · exact hb

-- One finite union estimate, used both for forbidden vertices and for edges.
private theorem unionBound {α β : Type*} [DecidableEq β]
    (A : Finset α) (f : α → Finset β) (c : ℕ)
    (h : ∀ i ∈ A, (f i).card ≤ c) :
    (A.biUnion f).card ≤ A.card * c := by
  calc
    _ ≤ ∑ i ∈ A, (f i).card := by apply Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ A, c := Finset.sum_le_sum h
    _ = _ := by simp

-- A total function keeps the induction independent of subtype transports.
private theorem greedy {I : Type*} [DecidableEq I]
    (v : V) (D : Finset I) (A : I → Finset V)
    (R : I → V → Finset V) (ban : I → I → V → Finset V)
    (size : ∀ t ∈ D, D.card ≤ (A t).card)
    (small : ∀ t ∈ D, ∀ u ∈ D, ∀ y, (ban t u y).card ≤ 1)
    (safe : ∀ t ∈ D, ∀ u ∈ D, t ≠ u →
      ∀ x ∈ A t, ∀ y ∈ A u, x ∉ ban t u y → Sep (R t x) (R u y)) :
    ∀ F : Finset I, F ⊆ D → ∃ f : I → V,
      (∀ t ∈ F, f t ∈ A t) ∧
      (∀ t ∈ F, ∀ u ∈ F, t ≠ u → Sep (R t (f t)) (R u (f u))) := by
  intro F
  induction F using Finset.induction_on with
  | empty => exact fun _ => ⟨fun _ => v, by simp⟩
  | @insert t F ht ih =>
    intro hF
    have htd : t ∈ D := hF (Finset.mem_insert_self _ _)
    have hfd : F ⊆ D := fun _ h => hF (Finset.mem_insert.mpr (Or.inr h))
    obtain ⟨f, hmem, hpair⟩ := ih hfd
    let U := F.biUnion (fun u => ban t u (f u))
    have hu : U.card ≤ F.card * 1 :=
      unionBound F (fun u => ban t u (f u)) 1 (fun u h => small t htd u (hfd h) (f u))
    have hc := Finset.card_le_card hF
    rw [Finset.card_insert_of_notMem ht] at hc
    have hs := size t htd
    obtain ⟨x, hx, hxu⟩ := outside (A := A t) (C := U) (by omega)
    have hnew : ∀ u ∈ F, Sep (R t x) (R u (f u)) := by
      intro u h
      have hne : t ≠ u := fun eq => ht (eq.symm ▸ h)
      exact safe t htd u (hfd h) hne x hx (f u) (hmem u h)
        (fun hb => hxu (Finset.mem_biUnion.mpr ⟨u, h, hb⟩))
    let g := fun i => if i = t then x else f i
    have gt : g t = x := by simp [g]
    have gf : ∀ u ∈ F, g u = f u := by
      intro u h
      have hne : u ≠ t := fun eq => ht (eq ▸ h)
      simp [g, hne]
    refine ⟨g, ?_, ?_⟩
    · intro u hu'
      rcases Finset.mem_insert.mp hu' with rfl | h
      · rwa [gt]
      · rw [gf u h]
        exact hmem u h
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact (hab rfl).elim
        · rw [gt, gf b hb']
          exact hnew b hb'
      · rcases Finset.mem_insert.mp hb with rfl | hb'
        · rw [gf a ha', gt]
          exact flipSep (hnew a ha')
        · rw [gf a ha', gf b hb']
          exact hpair a ha' b hb' hab

-- Every distinct pair in the image is separated. Since a triangle
-- cannot be separated from itself, image cardinality follows for free.
private theorem improve
    {T : Finset V → Prop} (three : ∀ t, T t → t.card = 3)
    {P : Finset (Finset V)} {J : Finset V} (hj : T J)
    (r : Finset V → Finset V)
    (hr : ∀ t ∈ P, T (r t))
    (avoidJ : ∀ t ∈ P, Sep (r t) J)
    (pair : ∀ t ∈ P, ∀ u ∈ P, t ≠ u → Sep (r t) (r u)) :
    ∃ Q, Pack T Q ∧ P.card < Q.card := by
  have hc : (P.image r).card = P.card := by
    apply Finset.card_image_iff.mpr
    intro t ht u hu he
    by_contra hne
    have hh := pair t ht u hu hne
    rw [he] at hh
    exact noSelf (three _ (hr u hu)) hh
  have hjout : J ∉ P.image r := by
    intro h
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp h
    have hh := avoidJ t ht
    rw [he] at hh
    exact noSelf (three _ hj) hh
  refine ⟨insert J (P.image r), ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact hj
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs'
      exact hr t ht
  · intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with rfl | ha'
    · rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact (hab rfl).elim
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb'
        exact flipSep (avoidJ u hu)
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha'
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact avoidJ t ht
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hb'
        exact pair t ht u hu (fun e => hab (congrArg r e))
  · rw [Finset.card_insert_of_notMem hjout, hc]
    omega

/-- The hypotheses about the external vertices, in a reusable form. -/
def Fans (P S : Finset (Finset V)) (T : Finset V → Prop)
    (B X : Finset V → Finset V) : Prop :=
  ∀ t ∈ S, B t ⊆ t ∧ (B t).card = 2 ∧ 3 ≤ (X t).card ∧
    ∀ x ∈ X t, x ∉ t ∧ T (insert x (B t)) ∧
      ∀ a ∈ B t, ∀ u ∈ P, a ∈ u → x ∉ u

-- Local exchange with a missed triangle. D is supplied by the cover argument.
set_option maxHeartbeats 1000000 in
theorem exchange
    {T : Finset V → Prop} (three : ∀ t, T t → t.card = 3)
    {P S D : Finset (Finset V)} {B X : Finset V → Finset V}
    (pack : Pack T P) (fans : Fans P S T B X)
    {J : Finset V} (hj : T J)
    (hd : ∀ t, t ∈ D ↔ t ∈ P ∧ ¬ Sep t J)
    (ds : D ⊆ S) (miss : ∀ t ∈ S, ¬ B t ⊆ J) :
    ∃ Q, Pack T Q ∧ P.card < Q.card := by
  classical
  have dp : D ⊆ P := fun t ht => ((hd t).mp ht).1
  have cj := three J hj
  have c3 : ∀ t ∈ D, t.card = 3 := fun t ht => three _ (pack.1 t (dp ht))
  have sub : ∀ t ∈ D, B t ⊆ t := fun t ht => (fans t (ds ht)).1
  have c2 : ∀ t ∈ D, (B t).card = 2 := fun t ht => (fans t (ds ht)).2.1
  let e := fun t : Finset V => t ∩ J
  have et : ∀ t, e t ⊆ t := fun _ _ h => (Finset.mem_inter.mp h).1
  have ej : ∀ t, e t ⊆ J := fun _ _ h => (Finset.mem_inter.mp h).2
  have ce : ∀ t ∈ D, (e t).card = 2 := by
    intro t ht
    obtain ⟨w, cw, wt, wj⟩ := common ((hd t).mp ht).2
    have we : w ⊆ e t := fun _ h => Finset.mem_inter.mpr ⟨wt h, wj h⟩
    have low := Finset.card_le_card we
    have ct := c3 t ht
    have high : (e t).card < t.card := by
      by_contra hn
      have heq := Finset.eq_of_subset_of_card_le (et t) (le_of_not_gt hn)
      have ts : t ⊆ J := by
        have hs := ej t
        rw [heq] at hs
        exact hs
      exact miss t (ds ht) (fun _ h => ts (sub t ht h))
    omega
  have imageSub : D.image e ⊆ J.powersetCard 2 := by
    intro w hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_powersetCard.mpr ⟨ej t, ce t ht⟩
  have imageCard : (D.image e).card = D.card := by
    apply Finset.card_image_iff.mpr
    intro t ht u hu he
    by_contra hne
    have eu : e t ⊆ u := by
      rw [he]
      exact et u
    exact pack.2 t (dp ht) u (dp hu) hne (e t) (ce t ht) (et t) eu
  have cJedges := edgeCount cj
  have cd : D.card ≤ 3 := by
    have := Finset.card_le_card imageSub
    omega
  have bout : ∀ t ∈ D, (B t \ J).card ≤ 1 := by
    intro t ht
    have hs : B t \ J ⊆ t \ e t := by
      intro z hz
      obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hz
      exact Finset.mem_sdiff.mpr ⟨sub t ht hb, fun h => hn (ej t h)⟩
    have h := Finset.card_le_card hs
    rw [Finset.card_sdiff_of_subset (et t), c3 t ht, ce t ht] at h
    exact h
  let A := fun t => X t \ J
  have size : ∀ t ∈ D, D.card ≤ (A t).card := by
    intro t ht
    have cx := (fans t (ds ht)).2.2.1
    have hx := (fans t (ds ht)).2.2.2
    by_cases hfull : D.card = 3
    · have heq : D.image e = J.powersetCard 2 :=
        Finset.eq_of_subset_of_card_le imageSub (by omega)
      obtain ⟨a, ha, han⟩ := outside (A := B t) (C := B t \ J)
        (lt_of_le_of_lt (bout t ht) (by rw [c2 t ht]; decide))
      have haj : a ∈ J := by
        by_contra hn
        exact han (Finset.mem_sdiff.mpr ⟨ha, hn⟩)
      have hsub : X t ⊆ A t := by
        intro x hxt
        refine Finset.mem_sdiff.mpr ⟨hxt, ?_⟩
        intro hxj
        have hne : a ≠ x := by
          intro h
          apply (hx x hxt).1
          rw [← h]
          exact sub t ht ha
        have hp : ({a, x} : Finset V) ∈ J.powersetCard 2 :=
          Finset.mem_powersetCard.mpr ⟨by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | h
            · exact haj
            · rw [Finset.mem_singleton.mp h]
              exact hxj, Finset.card_pair_eq_two_iff.mpr hne⟩
        rw [← heq] at hp
        obtain ⟨u, hu, hue⟩ := Finset.mem_image.mp hp
        have hsu : ({a, x} : Finset V) ⊆ u := by
          rw [← hue]
          exact et u
        exact (hx x hxt).2.2 a ha u (dp hu) (hsu (by simp)) (hsu (by simp))
      exact le_trans cd (le_trans cx (Finset.card_le_card hsub))
    · have hsub : X t ⊆ A t ∪ (J \ e t) := by
        intro x hxt
        by_cases hxj : x ∈ J
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr
            ⟨hxj, fun he => (hx x hxt).1 (et t he)⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hxt, hxj⟩))
      have hu := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      rw [Finset.card_sdiff_of_subset (ej t), cj, ce t ht] at hu
      omega

  let R := fun (t : Finset V) (x : V) => insert x (B t)
  let ban := fun (t u : Finset V) (y : V) =>
    if ∃ a ∈ B t, a ∈ B u then ({y} : Finset V) else B u \ J
  have small : ∀ t ∈ D, ∀ u ∈ D, ∀ y, (ban t u y).card ≤ 1 := by
    intro t ht u hu y
    dsimp only [ban]
    split
    · simp
    · exact bout u hu
  have safe : ∀ t ∈ D, ∀ u ∈ D, t ≠ u →
      ∀ x ∈ A t, ∀ y ∈ A u, x ∉ ban t u y → Sep (R t x) (R u y) := by
    intro t ht u hu hne x hx y hy hban
    obtain ⟨hxt, hxj⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyu, _⟩ := Finset.mem_sdiff.mp hy
    by_cases h : ∃ a ∈ B t, a ∈ B u
    · have hxy : x ≠ y := by simpa [ban, h] using hban
      obtain ⟨a, hat, hau⟩ := h
      have hxu := ((fans t (ds ht)).2.2.2 x hxt).2.2 a hat u (dp hu) (sub u hu hau)
      have hyt := ((fans u (ds hu)).2.2.2 y hyu).2.2 a hau t (dp ht) (sub t ht hat)
      have hxr : x ∉ R u y := by
        intro hh
        exact (Finset.mem_insert.mp hh).elim hxy (fun hb => hxu (sub u hu hb))
      have hyr : y ∉ R t x := by
        intro hh
        exact (Finset.mem_insert.mp hh).elim (Ne.symm hxy) (fun hb => hyt (sub t ht hb))
      intro w cw wl wr
      exact pack.2 t (dp ht) u (dp hu) hne w cw
        (fun _ hmem => sub t ht (strip wl wr hxr hmem))
        (fun _ hmem => sub u hu (strip wr wl hyr hmem))
    · have hbu : x ∉ B u \ J := by simpa [ban, h] using hban
      have hxbu : x ∉ B u := fun hh => hbu (Finset.mem_sdiff.mpr ⟨hh, hxj⟩)
      intro w cw wl wr
      have hsingle : w ⊆ ({y} : Finset V) := by
        intro z hz
        rcases Finset.mem_insert.mp (wr hz) with hzy | hzu
        · exact Finset.mem_singleton.mpr hzy
        · rcases Finset.mem_insert.mp (wl hz) with rfl | hzt
          · exact (hxbu hzu).elim
          · exact (h ⟨z, hzt, hzu⟩).elim
      have hh := Finset.card_le_card hsingle
      rw [Finset.card_singleton, cw] at hh
      omega

  obtain ⟨v, _⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  obtain ⟨f, hf, pair⟩ := greedy v D A R ban size small safe D (fun _ h => h)
  have old : ∀ t ∈ D, ∀ u ∈ P, t ≠ u → Sep (R t (f t)) u := by
    intro t ht u hu hne w cw wl wr
    have hft := (Finset.mem_sdiff.mp (hf t ht)).1
    by_cases h : ∃ a ∈ B t, a ∈ u
    · obtain ⟨a, ha, hau⟩ := h
      have hfu := ((fans t (ds ht)).2.2.2 (f t) hft).2.2 a ha u hu hau
      exact pack.2 t (dp ht) u hu hne w cw (fun _ h => sub t ht (strip wl wr hfu h)) wr
    · have hsingle : w ⊆ ({f t} : Finset V) := by
        intro z hz
        rcases Finset.mem_insert.mp (wl hz) with he | hb
        · exact Finset.mem_singleton.mpr he
        · exact (h ⟨z, hb, wr hz⟩).elim
      have hh := Finset.card_le_card hsingle
      rw [Finset.card_singleton, cw] at hh
      omega
  let r := fun t => if t ∈ D then R t (f t) else t
  apply improve three hj r
  · intro t ht
    by_cases h : t ∈ D
    · rw [show r t = R t (f t) by simp [r, h]]
      exact ((fans t (ds h)).2.2.2 _ (Finset.mem_sdiff.mp (hf t h)).1).2.1
    · simpa only [r, if_neg h] using pack.1 t ht
  · intro t ht
    by_cases h : t ∈ D
    · rw [show r t = R t (f t) by simp [r, h]]
      intro w cw wl wr
      have wb : w ⊆ B t := strip wl wr (Finset.mem_sdiff.mp (hf t h)).2
      have we := Finset.eq_of_subset_of_card_le wb (by rw [cw, c2 t h])
      rw [we] at wr
      exact miss t (ds h) wr
    · rw [show r t = t by simp [r, h]]
      by_contra hn
      exact h ((hd t).mpr ⟨ht, hn⟩)
  · intro t ht u hu hne
    by_cases h : t ∈ D <;> by_cases g : u ∈ D
    · simpa only [r, if_pos h, if_pos g] using pair t h u g hne
    · simpa only [r, if_pos h, if_neg g] using old t h u hu hne
    · simpa only [r, if_neg h, if_pos g] using flipSep (old u g t ht (Ne.symm hne))
    · simpa only [r, if_neg h, if_neg g] using pack.2 t ht u hu hne

/-- Only edges occurring in a triangle are used. -/
def Covers (T : Finset V → Prop) (C : Finset (Finset V)) : Prop :=
  (∀ e ∈ C, e.card = 2 ∧ ∃ t, T t ∧ e ⊆ t) ∧
  (∀ J, T J → ∃ e ∈ C, e ⊆ J)

theorem cover
    {T : Finset V → Prop} (three : ∀ t, T t → t.card = 3)
    {P S : Finset (Finset V)} {B X : Finset V → Finset V}
    (pack : Pack T P) (maximalCard : ∀ Q, Pack T Q → Q.card ≤ P.card)
    (sp : S ⊆ P) (fans : Fans P S T B X) :
    ∃ C, Covers T C ∧ C.card + 2*S.card ≤ 3*P.card := by
  classical
  let U := (P \ S).biUnion (fun t => t.powersetCard 2)
  let C := S.image B ∪ U
  refine ⟨C, ⟨?_, ?_⟩, ?_⟩
  · intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact ⟨(fans t ht).2.1, t, pack.1 t (sp ht), (fans t ht).1⟩
    · obtain ⟨t, ht, he'⟩ := Finset.mem_biUnion.mp h
      obtain ⟨hes, hec⟩ := Finset.mem_powersetCard.mp he'
      exact ⟨hec, t, pack.1 t (Finset.mem_sdiff.mp ht).1, hes⟩
  · intro J hj
    by_contra hn
    let D := P.filter (fun t => ¬ Sep t J)
    have hd : ∀ t, t ∈ D ↔ t ∈ P ∧ ¬ Sep t J := fun _ => Finset.mem_filter
    have ds : D ⊆ S := by
      intro t ht
      by_contra hns
      obtain ⟨htp, hh⟩ := (hd t).mp ht
      obtain ⟨w, cw, wt, wj⟩ := common hh
      have hw : w ∈ U := Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_sdiff.mpr ⟨htp, hns⟩, Finset.mem_powersetCard.mpr ⟨wt, cw⟩⟩
      exact hn ⟨w, Finset.mem_union.mpr (Or.inr hw), wj⟩
    have miss : ∀ t ∈ S, ¬ B t ⊆ J := by
      intro t ht hsub
      have hB : B t ∈ S.image B := Finset.mem_image.mpr ⟨t, ht, rfl⟩
      exact hn ⟨B t, Finset.mem_union.mpr (Or.inl hB), hsub⟩
    obtain ⟨Q, hQ, hlt⟩ := exchange three pack fans hj hd ds miss
    exact (not_le_of_gt hlt) (maximalCard _ hQ)
  · have hu : U.card ≤ (P \ S).card * 3 := by
      apply unionBound (P \ S) (fun t => t.powersetCard 2) 3
      intro t ht
      exact le_of_eq (edgeCount (three _ (pack.1 t (Finset.mem_sdiff.mp ht).1)))
    have hc : C.card ≤ (S.image B).card + U.card := Finset.card_union_le _ _
    have hi : (S.image B).card ≤ S.card := Finset.card_image_le
    have hs := Finset.card_le_card sp
    rw [Finset.card_sdiff_of_subset sp] at hu
    omega

theorem tau_bound
    {T : Finset V → Prop} (three : ∀ t, T t → t.card = 3)
    {P S : Finset (Finset V)} {B X : Finset V → Finset V}
    (pack : Pack T P) (maximalCard : ∀ Q, Pack T Q → Q.card ≤ P.card)
    (sp : S ⊆ P) (fans : Fans P S T B X)
    (tau : ℕ) (upper : ∀ C, Covers T C → tau ≤ C.card) :
    tau + 2*S.card ≤ 3*P.card := by
  obtain ⟨C, hC, hc⟩ := cover three pack maximalCard sp fans
  have h := upper C hC
  omega

end TuzaExchange

open TuzaConjecture

namespace TuzaExchange

variable {V : Type} [DecidableEq V] {G : SimpleGraph V}

/-- The two encodings of edge-disjointness agree. -/
private lemma sep_iff (t u : Finset V) :
    Sep t u ↔ ((t : Set V) ∩ (u : Set V)).ncard ≤ 1 := by
  rw [← Finset.coe_inter, Set.ncard_coe_finset]
  constructor
  · intro hs
    by_contra! h
    obtain ⟨e, he, ht⟩ := Finset.exists_subset_card_eq (show 2 ≤ (t ∩ u).card from h)
    exact hs e ht (he.trans Finset.inter_subset_left) (he.trans Finset.inter_subset_right)
  · intro h e hc ht hu
    have hle := Finset.card_le_card (Finset.subset_inter ht hu)
    omega

private lemma pack_iff (P : Finset (Finset V)) :
    Pack (G.IsNClique 3) P ↔ IsTrianglePacking G (P : Set (Finset V)) := by
  simp only [Pack, IsTrianglePacking, Finset.mem_coe, sep_iff]

private lemma maximum [Fintype V] (Q : Finset (Finset V)) (hq : Pack (G.IsNClique 3) Q) :
    Q.card ≤ trianglePackingNumber G := by
  refine le_csSup ?_ ⟨(Q : Set (Finset V)), (pack_iff Q).mp hq, Set.ncard_coe_finset _⟩
  refine ⟨Nat.card (Finset V), ?_⟩
  rintro n ⟨T, _, rfl⟩
  exact Set.ncard_le_card T

/-- Convert the two-element sets back to unordered pairs on the graph. -/
private lemma upper (C : Finset (Finset V)) (hc : Covers (G.IsNClique 3) C) :
    triangleCoverNumber G ≤ C.card := by
  classical
  have rep : ∀ e : {e // e ∈ C}, ∃ p : Sym2 V,
      p ∈ G.edgeSet ∧ ∀ x ∈ p, x ∈ e.val := by
    rintro ⟨e, he⟩
    obtain ⟨c, t, ht, et⟩ := hc.1 e he
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp c
    refine ⟨s(a, b), (G.mem_edgeSet).mpr ?_, ?_⟩
    · exact ht.isClique (et (Finset.mem_insert_self _ _))
        (et (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) hab
    · intro z hz
      exact Finset.mem_insert.mpr ((Sym2.mem_iff.mp hz).imp_right Finset.mem_singleton.mpr)
  choose F hf using rep
  let D := C.attach.image F
  have coverD : IsTriangleCover G D := by
    constructor
    · intro p hp
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
      exact (hf e).1
    · intro t ht
      obtain ⟨e, he, het⟩ := hc.2 t ht
      let q : {a // a ∈ C} := ⟨e, he⟩
      exact ⟨F q, Finset.mem_image.mpr ⟨q, Finset.mem_attach _ _, rfl⟩,
        fun x hx => het ((hf q).2 x hx)⟩
  have hsize : D.card ≤ C.attach.card := Finset.card_image_le
  rw [Finset.card_attach] at hsize
  exact le_trans (Nat.sInf_le ⟨(D : Set (Sym2 V)), coverD, Set.ncard_coe_finset _⟩) hsize

end TuzaExchange

open TuzaExchange

theorem OMA.solution : OMA.R_TuzaConjecture_tuza_conjecture_R3.H1 := by
  intro V _ _ G P S B X hp hmax hs hf
  apply tau_bound (T := G.IsNClique 3) (B := B) (X := X)
    (fun _ h => h.card_eq) ((pack_iff P).mpr hp) _ hs hf
  · exact upper
  · intro Q hQ
    rw [hmax]
    exact maximum Q hQ
