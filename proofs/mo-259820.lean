import OMAStatements.S_mo_259820

open OMA.S_mo_259820 Filter

namespace OMA.P_mo_259820

abbrev Node := List Bool
abbrev Tag := Node × (Node → Prop)

def Good (T : Set Node) (L : ℕ → ℕ) (P : Node → Prop) (s : Node) : Prop :=
  ∀ t ∈ T, s <+: t → ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
    ∃ u ∈ T, t <+: u ∧ u.length = L n ∧ P u

variable {T : Set Node} {L : ℕ → ℕ} {P : Node → Prop} {s : Node}

theorem extend (h : IsPerfect T) {t : Node} (ht : t ∈ T) (k : ℕ) :
    ∃ u ∈ T, t <+: u ∧ k ≤ u.length := by
  induction k with
  | zero => exact ⟨t, ht, List.prefix_rfl, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨u, hu, htu, hk⟩ := ih
    obtain ⟨v, _, huv, hv, _⟩ := h.2.2 u hu
    exact ⟨v ++ [false], hv, htu.trans (huv.trans (List.prefix_append _ _)),
      by simpa using Nat.succ_le_succ (hk.trans huv.length_le)⟩

theorem good_true (h : IsPerfect T) (hL : StrictMono L) : Good T L (fun _ => True) s := by
  intro t ht _
  filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop t.length)] with n hn
  have hlen : t.length ≤ L n := hn.trans (hL.id_le n)
  obtain ⟨u, hu, htu, hk⟩ := extend h ht (L n)
  exact ⟨u.take (L n), h.1 (List.take_prefix _ _) hu,
    List.prefix_take_iff.mpr ⟨htu, hlen⟩, by simp [List.length_take, Nat.min_eq_left hk], trivial⟩

theorem Good.forward (h : Good T L P s) {t : Node} (hst : s <+: t) : Good T L P t :=
  fun u hu htu => h u hu (hst.trans htu)

theorem refine_color (hs : s ∈ T) (h : Good T L P s) (f : Node → Bool) :
    ∃ w ∈ T, s <+: w ∧ ∃ c, Good T L (fun u => P u ∧ f u = c) w := by
  classical
  by_cases hf : Good T L (fun u => P u ∧ f u = false) s
  · exact ⟨s, hs, List.prefix_rfl, false, hf⟩
  unfold Good at hf
  push Not at hf
  obtain ⟨w, hw, hsw, hbad⟩ := hf
  refine ⟨w, hw, hsw, true, fun t ht hwt => ?_⟩
  filter_upwards [h t ht (hsw.trans hwt), hbad] with n hn hb
  obtain ⟨u, hu, htu, hlen, hp⟩ := hn
  refine ⟨u, hu, htu, hlen, hp, ?_⟩
  cases he : f u
  · exact (hb u hu (hwt.trans htu) hlen hp he).elim
  · rfl

structure Layer (T : Set Node) (L : ℕ → ℕ) where
  idx : ℕ
  tags : Finset Tag
  valid : ∀ x ∈ tags, x.1 ∈ T ∧ x.1.length = L idx ∧ x.2 x.1 ∧ Good T L x.2 x.1

theorem advance (h : IsPerfect T) (a : Layer T L) (f : Node → Bool) :
    ∃ b : Layer T L, a.idx < b.idx ∧
      (∀ x ∈ a.tags, ∃ v, x.1 <+: v ∧
        ∀ d : Bool, ∃ y ∈ b.tags, v ++ [d] <+: y.1) ∧
      (∀ y ∈ b.tags, ∃ x ∈ a.tags, x.1 <+: y.1 ∧
        ∀ u, y.2 u → x.2 u ∧ f u = f y.1) := by
  classical
  have split : ∀ x : a.tags, ∃ v : Node, x.val.1 <+: v ∧ ∀ d : Bool, v ++ [d] ∈ T := by
    intro x
    obtain ⟨v, _, hv, hf, ht⟩ := h.2.2 x.val.1 (a.valid _ x.property).1
    exact ⟨v, hv, fun d => by cases d <;> assumption⟩
  choose v hv hd using split
  have refineBranch : ∀ q : a.tags × Bool, ∃ w ∈ T, v q.1 ++ [q.2] <+: w ∧
      ∃ c, Good T L (fun u => q.1.val.2 u ∧ f u = c) w := by
    intro q
    exact refine_color (hd q.1 q.2)
      ((a.valid _ q.1.property).2.2.2.forward ((hv q.1).trans (List.prefix_append _ _))) f
  choose w hw hp c hc using refineBranch
  have all : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ q : a.tags × Bool,
      ∃ u ∈ T, w q <+: u ∧ u.length = L n ∧ (q.1.val.2 u ∧ f u = c q) :=
    eventually_all.mpr fun q => hc q _ (hw q) List.prefix_rfl
  have late : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), a.idx < n :=
    Nat.hyperfilter_le_atTop (eventually_gt_atTop a.idx)
  obtain ⟨n, hn, hall⟩ := (late.and all).exists
  choose u hu hwu hlen hcolor using hall
  let label (q : a.tags × Bool) : Tag := (u q, fun t => q.1.val.2 t ∧ f t = c q)
  refine ⟨⟨n, Finset.univ.image label, ?_⟩, hn, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨hu q, hlen q, hcolor q, (hc q).forward (hwu q)⟩
  · intro x hx
    refine ⟨v ⟨x, hx⟩, hv ⟨x, hx⟩, fun d => ?_⟩
    exact ⟨label (⟨x, hx⟩, d), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      (hp (⟨x, hx⟩, d)).trans (hwu (⟨x, hx⟩, d))⟩
  · intro y hy
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨q.1.val, q.1.property, (hv _).trans ((List.prefix_append _ _).trans
      ((hp _).trans (hwu _))), fun t ht => ⟨ht.1, ht.2.trans (hcolor q).2.symm⟩⟩

theorem fusion (h : IsPerfect T) (hL : StrictMono L) (hs : s ∈ T)
    (hg : Good T L P s) (f : ℕ → Node → Bool) :
    ∃ (S : Set Node) (σ : ℕ → ℕ), S ⊆ T ∧ IsPerfect S ∧ StrictMono σ ∧
      (∀ t ∈ S, t.length ∈ Set.range (L ∘ σ) → P t) ∧
      ∀ i, ∃ k ∈ Set.range (L ∘ σ), ∀ t ∈ S, t.length ∈ Set.range (L ∘ σ) →
        k < t.length → f i t = f i (t.take k) := by
  classical
  obtain ⟨n, u, hu, hsu, hlen, hpu⟩ := (hg s hs List.prefix_rfl).exists
  let A : ℕ → Layer T L := Nat.rec
    ⟨n, {(u, P)}, fun x hx => by
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨hu, hlen, hpu, hg.forward hsu⟩⟩
    (fun i a => (advance h a (f i)).choose)
  have step (i : ℕ) := (advance h (A i) (f i)).choose_spec
  let σ := fun i => (A i).idx
  have hm : StrictMono σ := strictMono_nat_of_lt_succ fun i => (step i).1
  have anc (k j : ℕ) (hkj : k ≤ j) (y : Tag) (hy : y ∈ (A j).tags) :
      ∃ x ∈ (A k).tags, x.1 <+: y.1 ∧ ∀ t, y.2 t → x.2 t := by
    induction j, hkj using Nat.le_induction generalizing y with
    | base => exact ⟨y, hy, List.prefix_rfl, fun _ ht => ht⟩
    | succ j _ ih =>
      obtain ⟨z, hz, hzy, hp⟩ := (step j).2.2 y hy
      obtain ⟨x, hx, hxz, hq⟩ := ih z hz
      exact ⟨x, hx, hxz.trans hzy, fun t ht => hq t (hp t ht).1⟩
  let S : Set Node := {t | ∃ (j : ℕ) (y : Tag), y ∈ (A j).tags ∧ t <+: y.1}
  have atLevel (t : Node) (ht : t ∈ S) (k : ℕ) (hk : L (σ k) = t.length) :
      ∃ x ∈ (A k).tags, x.1 = t := by
    obtain ⟨j, y, hy, hty⟩ := ht
    have hj := ((A j).valid y hy).2.1
    have hkj : k ≤ j := (hL.comp hm).le_iff_le.mp (by
      change L (σ k) ≤ L (σ j)
      rw [hk, show L (σ j) = y.1.length from hj.symm]
      exact hty.length_le)
    obtain ⟨x, hx, hxy, _⟩ := anc k j hkj y hy
    refine ⟨x, hx, ?_⟩
    rw [List.prefix_iff_eq_take.mp hxy, ((A k).valid x hx).2.1, show L (A k).idx = t.length from hk]
    exact (List.prefix_iff_eq_take.mp hty).symm
  refine ⟨S, σ, ?_, ⟨?_, ?_, ?_⟩, hm, ?_, ?_⟩
  · rintro t ⟨j, y, hy, ht⟩
    exact h.1 ht ((A j).valid y hy).1
  · rintro t v htv ⟨j, y, hy, hv⟩
    exact ⟨j, y, hy, htv.trans hv⟩
  · exact ⟨0, (u, P), Finset.mem_singleton.mpr rfl, List.nil_prefix⟩
  · rintro t ⟨j, y, hy, ht⟩
    obtain ⟨v, hv, hd⟩ := (step j).2.1 y hy
    have child (d : Bool) : v ++ [d] ∈ S := by
      obtain ⟨z, hz, hdz⟩ := hd d
      exact ⟨j + 1, z, hz, hdz⟩
    obtain ⟨z, hz, hf⟩ := hd false
    exact ⟨v, ⟨j + 1, z, hz, (List.prefix_append _ _).trans hf⟩, ht.trans hv, child false, child true⟩
  · rintro t ht ⟨k, hk⟩
    obtain ⟨x, hx, rfl⟩ := atLevel t ht k hk
    obtain ⟨z, hz, _, hp⟩ := anc 0 k (Nat.zero_le _) x hx
    have he : z = (u, P) := Finset.mem_singleton.mp hz
    simpa [he] using hp x.1 ((A k).valid x hx).2.2.1
  · refine fun i => ⟨L (σ (i + 1)), ⟨i + 1, rfl⟩, ?_⟩
    rintro t ht ⟨j, hj⟩ hlt
    have hij : i + 1 ≤ j := (hL.comp hm).le_iff_le.mp (by
      change L (σ (i + 1)) ≤ L (σ j)
      exact hlt.le.trans_eq hj.symm)
    obtain ⟨y, hy, rfl⟩ := atLevel t ht j hj
    obtain ⟨x, hx, hxy, hp⟩ := anc (i + 1) j hij y hy
    obtain ⟨z, hz, _, hcolor⟩ := (step i).2.2 x hx
    have he : x.1 = y.1.take (L (σ (i + 1))) := by
      simpa only [((A (i + 1)).valid x hx).2.1] using List.prefix_iff_eq_take.mp hxy
    rw [← he]
    exact (hcolor y.1 (hp y.1 ((A j).valid y hy).2.2.1)).2

theorem single (T : Set Node) (L : ℕ → ℕ) (f : Node → Bool) (h : IsPerfect T)
    (hL : StrictMono L) :
    ∃ (c : Bool) (S : Set Node) (σ : ℕ → ℕ), S ⊆ T ∧ IsPerfect S ∧ StrictMono σ ∧
      ∀ t ∈ S, t.length ∈ Set.range (L ∘ σ) → f t = c := by
  obtain ⟨w, hw, _, c, hg⟩ := refine_color h.2.1 (good_true h hL) f
  obtain ⟨S, σ, hS, hperf, hσ, hc, _⟩ := fusion h hL hw hg (fun _ => f)
  exact ⟨c, S, σ, hS, hperf, hσ, fun t ht htlen => (hc t ht htlen).2⟩

theorem finite_colors (m : ℕ) (T : Set Node) (f : Fin m → Node → Bool) (h : IsPerfect T) :
    ∃ (c : Fin m → Bool) (S : Set Node) (a : ℕ → ℕ), S ⊆ T ∧ IsPerfect S ∧ StrictMono a ∧
      ∀ (j : Fin m) (t : Node), t ∈ S → t.length ∈ Set.range a → f j t = c j := by
  induction m generalizing T with
  | zero => exact ⟨Fin.elim0, T, id, fun _ ht => ht, h, strictMono_id, fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨c, S, a, hS, hp, ha, hc⟩ := ih T (fun j => f j.castSucc) h
    obtain ⟨d, U, σ, hU, hperf, hσ, hd⟩ := single S a (f (Fin.last m)) hp ha
    refine ⟨Fin.lastCases d c, U, a ∘ σ, hU.trans hS, hperf, ha.comp hσ, ?_⟩
    intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa using hd
    · intro t ht hlen
      simpa using hc k t (hU ht) (by obtain ⟨n, hn⟩ := hlen; exact ⟨σ n, hn⟩)

end OMA.P_mo_259820

open OMA.P_mo_259820

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_259820.main := by
  refine ⟨single, fun T m => finite_colors m T, ?_⟩
  intro T f h
  obtain ⟨S, σ, hS, hp, hm, _, hf⟩ := fusion h strictMono_id h.2.1 (good_true h strictMono_id) f
  exact ⟨S, σ, hS, hp, hm, hf⟩
