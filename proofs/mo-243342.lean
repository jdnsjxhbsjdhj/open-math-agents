import OMAStatements.S_mo_243342

open OMA.S_mo_243342

namespace P243342

theorem mem_lim {U : Ultrafilter ℕ} {V : ℕ → Ultrafilter ℕ} {A : Set (ℕ × ℕ)} :
    A ∈ lim U V ↔ {i | {n | (i, n) ∈ A} ∈ V i} ∈ U := Iff.rfl

theorem rk (P : Type) [PartialOrder P] (X Y : Type) (f : X → Y) (U : Ultrafilter X)
    (h : Preserves P U) : Preserves P (U.map f) := by
  intro x p
  obtain ⟨q, hq, A, hA, h1⟩ := h (fun n => x (f n)) p
  refine ⟨q, hq, f '' A, ?_, ?_⟩
  · rw [Ultrafilter.mem_map]
    exact Filter.mem_of_superset hA (Set.subset_preimage_image f A)
  · rcases h1 with h1 | h1
    · left; rintro _ ⟨n, hn, rfl⟩; exact h1 n hn
    · right; rintro _ ⟨n, hn, rfl⟩; exact h1 n hn

theorem limit (P : Type) [PartialOrder P] (hP : FiniteCovering P)
    (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ)
    (hU : Preserves P U) (hV : ∀ i, Preserves P (V i)) : Preserves P (lim U V) := by
  classical
  intro x p
  -- the ways to decide the section at i
  let Y := Set ℕ × Bool
  let D : ℕ → Y → P → Prop := fun i y r => y.1 ∈ V i ∧
    ∀ n ∈ y.1, if y.2 = true then Forces r (x (i, n)) else ForcesNot r (x (i, n))
  have Dlow : ∀ i y r s, s ≤ r → D i y r → D i y s := by
    rintro i ⟨A, b⟩ r s hs ⟨h1, h2⟩
    refine ⟨h1, fun n hn => ?_⟩
    have := h2 n hn
    cases b
    · exact fun t ht => this t (ht.trans hs)
    · exact fun t ht => this t (ht.trans hs)
  have Dtot : ∀ i r, ∃ s ≤ r, ∃ y, D i y s := by
    intro i r
    obtain ⟨s, hs, A, hA, h⟩ := hV i (fun n => x (i, n)) r
    rcases h with h | h
    · exact ⟨s, hs, (A, true), hA, fun n hn => by simpa using h n hn⟩
    · exact ⟨s, hs, (A, false), hA, fun n hn => by simpa using h n hn⟩
  let lt : Y → Y → Prop := WellOrderingRel
  have wf : WellFounded lt := (inferInstance : IsWellOrder Y WellOrderingRel).wf
  let g : ℕ → Y → LowerSet P := fun i y =>
    ⟨{r | D i y r ∧ ∀ y', lt y' y → ∀ s ≤ r, ¬ D i y' s}, by
      rintro r s hs ⟨h1, h2⟩
      exact ⟨Dlow i y r s hs h1, fun y' hy t ht => h2 y' hy t (ht.trans hs)⟩⟩
  have gfun : ∀ i y y' r, r ∈ g i y → r ∈ g i y' → y = y' := by
    rintro i y y' r ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases trichotomous_of WellOrderingRel y y' with h | h | h
    · exact absurd h1 (h4 y h r le_rfl)
    · exact h
    · exact absurd h3 (h2 y' h r le_rfl)
  have gtot : ∀ i r, ∃ s ≤ r, ∃ y, s ∈ g i y := by
    intro i r
    have hne : {y | ∃ s ≤ r, D i y s}.Nonempty := by
      obtain ⟨s, hs, y, hy⟩ := Dtot i r
      exact ⟨y, s, hs, hy⟩
    obtain ⟨s, hs, hy⟩ := wf.min_mem _ hne
    refine ⟨s, hs, wf.min _ hne, hy, fun y' hy' t ht h => ?_⟩
    exact wf.not_lt_min _ (show y' ∈ {y | ∃ s ≤ r, D i y s} from ⟨t, ht.trans hs, h⟩) hy'
  obtain ⟨q, hq, F, hF⟩ := hP Y g gfun gtot p
  let B : ℕ → Set ℕ := fun i => ⋂ y ∈ (F i).filter (fun y => y.1 ∈ V i), y.1
  have hB : ∀ i, B i ∈ V i := by
    intro i
    refine (Filter.biInter_finset_mem _).2 fun y hy => ?_
    exact (Finset.mem_filter.1 hy).2
  let z : ℕ → LowerSet P := fun i =>
    ⟨{r | ∀ n ∈ B i, Forces r (x (i, n))}, fun r s hs h n hn t ht => h n hn t (ht.trans hs)⟩
  obtain ⟨q', hq', C, hC, h⟩ := hU z q
  refine ⟨q', hq'.trans hq, {a | a.1 ∈ C ∧ a.2 ∈ B a.1}, ?_, ?_⟩
  · rw [mem_lim]
    refine Filter.mem_of_superset hC fun i hi => ?_
    exact Filter.mem_of_superset (hB i) fun n hn => ⟨hi, hn⟩
  · rcases h with h | h
    · left
      rintro ⟨i, n⟩ ⟨hi, hn⟩ r hr
      obtain ⟨s, hs, h1⟩ := h i hi r hr
      obtain ⟨t, ht, h2⟩ := h1 n hn s le_rfl
      exact ⟨t, ht.trans hs, h2⟩
    · right
      rintro ⟨i, n⟩ ⟨hi, hn⟩ r hr hx
      obtain ⟨s, hs, y, hy, h1, -⟩ := hF i r (hr.trans hq')
      have hBy : B i ⊆ y.1 :=
        Set.biInter_subset_of_mem (Finset.mem_filter.2 ⟨hy, h1.1⟩)
      by_cases hb : y.2 = true
      · refine h i hi s (hs.trans hr) fun m hm => ?_
        have := h1.2 m (hBy hm)
        rwa [if_pos hb] at this
      · have := h1.2 n (hBy hn)
        rw [if_neg hb] at this
        exact this s le_rfl ((x (i, n)).lower hs hx)

theorem map_fst (U V : Ultrafilter ℕ) : (lim U fun _ => V).map Prod.fst = U := by
  ext A
  rw [Ultrafilter.mem_map, mem_lim]
  have : {i | {n | (i, n) ∈ Prod.fst ⁻¹' A} ∈ V} = A := by
    ext i
    by_cases hi : i ∈ A
    · simp only [Set.mem_preimage, hi, Set.ofPred_true, Set.mem_ofPred_eq, iff_true]
      exact Filter.univ_mem
    · simp [hi]
  rw [this]

theorem map_snd (U V : Ultrafilter ℕ) : (lim U fun _ => V).map Prod.snd = V := by
  ext A
  rw [Ultrafilter.mem_map, mem_lim]
  have : {i : ℕ | {n | (i, n) ∈ Prod.snd ⁻¹' A} ∈ V} = {_i | A ∈ V} := rfl
  rw [this]
  by_cases h : A ∈ V
  · simp only [h, Set.ofPred_true, iff_true]
    exact Filter.univ_mem
  · simp [h]

theorem not_finite_mem {U : Ultrafilter ℕ} (hU : Nonprincipal U) {A : Set ℕ} (hA : A ∈ U) :
    A.Infinite := by
  intro hf
  obtain ⟨a, -, h⟩ := Ultrafilter.eq_pure_of_finite_mem hf hA
  exact hU a (h ▸ (Ultrafilter.mem_pure.2 rfl))

theorem not_ppoint (U : Ultrafilter ℕ) (V : ℕ → Ultrafilter ℕ) (hU : Nonprincipal U)
    (hV : ∀ i, Nonprincipal (V i)) : Nonprincipal (lim U V) ∧ ¬ IsPPoint (lim U V) := by
  constructor
  · rintro ⟨a, b⟩ h
    rw [mem_lim] at h
    obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem h
    refine hV i b (Filter.mem_of_superset hi ?_)
    intro n hn
    have : (i, n) = (a, b) := hn
    exact (Prod.ext_iff.1 this).2
  · intro h
    obtain ⟨A, hA, h⟩ := h Prod.fst
    rw [mem_lim] at hA
    rcases h with ⟨c, hc⟩ | h
    · refine hU c (Filter.mem_of_superset hA ?_)
      intro i hi
      obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem hi
      exact hc _ hn
    · obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem hA
      refine not_finite_mem (hV i) hi ?_
      refine ((h i).image Prod.snd).subset ?_
      intro n hn
      exact ⟨(i, n), ⟨hn, rfl⟩, rfl⟩

theorem cohen (U : Ultrafilter ℕ) (hU : Nonprincipal U) : ¬ Preserves Cohen U := by
  classical
  intro h
  let x : ℕ → LowerSet Cohen := fun n =>
    ⟨{p | (n, true) ∈ OrderDual.ofDual p.1}, fun p q hq hp => (show
      OrderDual.ofDual p.1 ⊆ OrderDual.ofDual q.1 from hq) hp⟩
  obtain ⟨q, -, A, hA, h⟩ := h x ⟨OrderDual.toDual ∅, by simp⟩
  obtain ⟨n, hn, hq⟩ := (not_finite_mem hU hA).exists_notMem_finset
    ((OrderDual.ofDual q.1).image Prod.fst)
  have hq' : ∀ b, (n, b) ∉ OrderDual.ofDual q.1 := fun b hb =>
    hq (Finset.mem_image.2 ⟨_, hb, rfl⟩)
  have key : ∀ b : Bool, ∃ r ≤ q, (n, b) ∈ OrderDual.ofDual r.1 := by
    intro b
    refine ⟨⟨OrderDual.toDual (insert (n, b) (OrderDual.ofDual q.1)), ?_⟩, ?_, ?_⟩
    · rintro m ⟨h1, h2⟩
      simp only [OrderDual.ofDual_toDual, Finset.mem_insert, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, h1⟩ | h1
      · rcases h2 with ⟨-, h2⟩ | h2
        · rw [← h1] at h2; exact absurd h2 (by decide)
        · exact hq' _ h2
      · rcases h2 with ⟨rfl, h2⟩ | h2
        · exact hq' _ h1
        · exact q.2 m ⟨h1, h2⟩
    · exact Finset.subset_insert (n, b) (OrderDual.ofDual q.1)
    · exact Finset.mem_insert_self _ _
  rcases h with h | h
  · obtain ⟨r, hr, hb⟩ := key false
    obtain ⟨s, hs, h1⟩ := h n hn r hr
    exact s.2 n ⟨h1, (show OrderDual.ofDual r.1 ⊆ OrderDual.ofDual s.1 from hs) hb⟩
  · obtain ⟨r, hr, hb⟩ := key true
    exact h n hn r hr hb

end P243342

theorem OMA.solution : type_of% @OMA.S_mo_243342.main := by
  refine ⟨fun P _ X Y f U => P243342.rk P X Y f U, fun P _ hP U V => P243342.limit P hP U V,
    fun P _ hP U V => ⟨fun h => ⟨?_, ?_⟩, fun h => P243342.limit P hP U _ h.1 fun _ => h.2⟩,
    P243342.not_ppoint, P243342.cohen⟩
  · have := P243342.rk P _ _ Prod.fst _ h
    rwa [P243342.map_fst] at this
  · have := P243342.rk P _ _ Prod.snd _ h
    rwa [P243342.map_snd] at this
