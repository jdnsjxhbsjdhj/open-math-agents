import OMAStatements.S_mo_315216

namespace OMA.Aux315216

open Cardinal Ordinal Set Filter OMA.S_mo_315216
open Classical

noncomputable section

noncomputable abbrev K : Ordinal.{0} := (ℵ_ (ω + 1)).ord
noncomputable abbrev L : Ordinal.{0} := (ℵ_ ω).ord
noncomputable abbrev θ (n : ℕ) : Ordinal.{0} := (ℵ_ ((n + 2 : ℕ) : Ordinal)).ord
noncomputable abbrev lc (c : Cardinal.{0}) : Cardinal.{1} := Cardinal.lift.{1} c

lemma reg (n : ℕ) : (ℵ_ (n : Ordinal.{0})).IsRegular := by
  cases n with
  | zero => simpa using isRegular_aleph0
  | succ m => simpa using isRegular_aleph_add_one (m : Ordinal)

lemma regK : (ℵ_ (ω + 1) : Cardinal.{0}).IsRegular := isRegular_aleph_add_one _

lemma nat_lt_om (n : ℕ) : (n : Ordinal.{0}) < ω := nat_lt_omega0 n

lemma aln (n : ℕ) : (ℵ_ (n : Ordinal.{0})) < ℵ_ ω := aleph_lt_aleph.2 (nat_lt_om n)

lemma alK : (ℵ_ ω : Cardinal.{0}) < ℵ_ (ω + 1) := aleph_lt_aleph.2 (lt_add_one _)

lemma LK : L < K := ord_lt_ord.2 alK

lemma θL (n : ℕ) : θ n < L := ord_lt_ord.2 (aln _)

lemma succK {a : Ordinal.{0}} (ha : a < K) : a + 1 < K :=
  (isSuccLimit_ord (aleph0_le_aleph _)).add_one_lt ha

lemma supLt (a : Ordinal.{0}) (s : Set Ordinal.{0}) (hs : #s < lc a.cof) (h : ∀ x ∈ s, x < a) :
    sSup s < a := by
  apply sSup_lt_of_lt_cof _ h
  rw [← Ordinal.lift_cof]
  exact hs

lemma supReg (c : Cardinal.{0}) (hc : c.IsRegular) (s : Set Ordinal.{0}) (hs : #s < lc c)
    (h : ∀ x ∈ s, x < c.ord) : sSup s < c.ord :=
  supLt _ s (by rwa [hc.cof_ord]) h

lemma supK (s : Set Ordinal.{0}) (hs : #s ≤ lc (ℵ_ ω)) (h : ∀ x ∈ s, x < K) : sSup s < K :=
  supReg _ regK s (hs.trans_lt (Cardinal.lift_lt.2 alK)) h

lemma bdd {s : Set Ordinal.{0}} {b : Ordinal.{0}} (h : ∀ x ∈ s, x ≤ b) : BddAbove s := ⟨b, h⟩

lemma mkIio (a : Ordinal.{0}) : #(Iio a) = lc a.card := Cardinal.mk_Iio_ordinal a

lemma mkIio_ord (c : Cardinal.{0}) : #(Iio c.ord) = lc c := by rw [mkIio, card_ord]

lemma card_le_of_lt_K {a : Ordinal.{0}} (ha : a < K) : a.card ≤ ℵ_ ω := by
  have := lt_ord.1 ha
  rwa [← succ_aleph, Order.lt_succ_iff] at this

lemma mk_le_of_lt_K {a : Ordinal.{0}} (ha : a < K) : #(Iio a) ≤ lc (ℵ_ ω) := by
  rw [mkIio]; exact Cardinal.lift_le.2 (card_le_of_lt_K ha)

lemma lt_aleph_om {c : Cardinal.{0}} (h : c < ℵ_ ω) : ∃ n : ℕ, c < ℵ_ (n : Ordinal) := by
  rw [aleph_limit isSuccLimit_omega0] at h
  obtain ⟨⟨a, ha⟩, h'⟩ := exists_lt_of_lt_ciSup' h
  obtain ⟨n, rfl⟩ := lt_omega0.1 ha
  exact ⟨n, h'⟩

lemma cover (a : Ordinal.{0}) (ha : a < K) : ∃ B : ℕ → Set Ordinal.{0},
    (∀ n, #(B n) ≤ lc (ℵ_ (n : Ordinal))) ∧ (∀ n, B n ⊆ Iio a) ∧
    (∀ x < a, ∀ᶠ n in atTop, x ∈ B n) := by
  have h : #(Iio a) ≤ #(Iio L) := by rw [mkIio_ord]; exact mk_le_of_lt_K ha
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h
  refine ⟨fun n => {x | ∃ hx : x < a, (e ⟨x, hx⟩).1 < (ℵ_ (n : Ordinal)).ord}, ?_, ?_, ?_⟩
  · intro n
    rw [← mkIio_ord]
    refine mk_le_of_injective (f := fun x => ⟨(e ⟨x.1, x.2.choose⟩).1, x.2.choose_spec⟩) ?_
    intro x y hxy
    have h1 := e.injective (Subtype.ext (congrArg (fun z : Iio (ℵ_ (n : Ordinal)).ord => z.1) hxy))
    exact Subtype.ext (congrArg (fun z : Iio a => z.1) h1)
  · intro n x hx
    exact hx.choose
  · intro x hx
    have h1 : (e ⟨x, hx⟩).1 < L := (e ⟨x, hx⟩).2
    obtain ⟨m, hm⟩ := lt_aleph_om (lt_ord.1 h1)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact ⟨hx, lt_ord.2 (hm.trans_le (aleph_le_aleph.2 (Nat.cast_le.2 hn)))⟩

/-- A closed cofinal subset of x of size at most its cofinality. -/
lemma small_club (x : Ordinal.{0}) (hx : ℵ₀ < x.cof) : ∃ E : Set Ordinal.{0}, E ⊆ Iio x ∧
    #E ≤ lc x.cof ∧ (∀ a < x, ∃ e ∈ E, a < e) ∧
    (∀ s ⊆ E, s.Nonempty → sSup s < x → sSup s ∈ E) := by
  have hlim : Order.IsSuccLimit x := one_lt_cof_iff.1 (one_lt_aleph0.trans hx)
  obtain ⟨t, ht, ht'⟩ := Order.exists_cof_eq (Iio x)
  set s : Set Ordinal.{0} := Subtype.val '' t with hs
  have hsx : ∀ c ∈ s, c < x := by
    rintro c ⟨d, _, rfl⟩; exact d.2
  have hcof : ∀ a < x, ∃ c ∈ s, a < c := by
    intro a ha
    obtain ⟨d, hd, had⟩ := ht ⟨a + 1, hlim.add_one_lt ha⟩
    exact ⟨d.1, ⟨d, hd, rfl⟩, (lt_add_one a).trans_le had⟩
  have hsc : #s ≤ lc x.cof := by
    refine mk_image_le.trans ?_
    rw [ht', Ordinal.cof_Iio, ← Ordinal.lift_cof]
  set E : Set Ordinal.{0} := {a | a < x ∧ ∃ u ⊆ s, u.Nonempty ∧ a = sSup u} with hE
  have hsE : s ⊆ E := fun c hc =>
    ⟨hsx c hc, {c}, by simpa using hc, singleton_nonempty c, by simp⟩
  refine ⟨E, fun a ha => ha.1, ?_, ?_, ?_⟩
  · have hnext : ∀ a ∈ E, ∃ c, c ∈ s ∧ a < c ∧ ∀ d ∈ s, a < d → c ≤ d := by
      intro a ha
      have hne : {c | c ∈ s ∧ a < c}.Nonempty := hcof a ha.1
      obtain ⟨h1, h2⟩ := csInf_mem hne
      exact ⟨_, h1, h2, fun d hd had => csInf_le' ⟨hd, had⟩⟩
    choose nx h1 h2 h3 using hnext
    refine le_trans (mk_le_of_injective (f := fun a : E => (⟨nx a.1 a.2, h1 a.1 a.2⟩ : s)) ?_) hsc
    have key : ∀ a b : E, a.1 < b.1 → nx a.1 a.2 = nx b.1 b.2 → False := by
      intro a b hab heq
      obtain ⟨_, u, hu, hune, hbu⟩ := b.2
      have hle : sSup u ≤ a.1 := by
        apply csSup_le hune
        intro d hd
        by_contra hcon
        have hdb : d ≤ b.1 := by
          rw [hbu]; exact le_csSup (bdd fun z hz => (hsx z (hu hz)).le) hd
        have := h3 a.1 a.2 d (hu hd) (not_le.1 hcon)
        rw [heq] at this
        exact absurd (h2 b.1 b.2) (not_lt.2 (this.trans hdb))
      rw [← hbu] at hle
      exact absurd hab (not_lt.2 hle)
    intro a b hab
    have heq : nx a.1 a.2 = nx b.1 b.2 := congrArg (fun z : s => z.1) hab
    rcases lt_trichotomy a.1 b.1 with h | h | h
    · exact (key a b h heq).elim
    · exact Subtype.ext h
    · exact (key b a h heq.symm).elim
  · intro a ha
    obtain ⟨c, hc, hac⟩ := hcof a ha
    exact ⟨c, hsE hc, hac⟩
  · intro v hv hvne hlt
    have hvx : BddAbove v := bdd fun z hz => (hv hz).1.le
    set u : Set Ordinal.{0} := {c | c ∈ s ∧ c ≤ sSup v} with hu
    have hub : BddAbove u := bdd fun c hc => hc.2
    by_cases hz : sSup v ∈ v
    · exact hv hz
    have hstep : ∀ a ∈ v, a ≤ sSup u := by
      intro a ha
      obtain ⟨_, w, hw, hwne, haw⟩ := hv ha
      rw [haw]
      apply csSup_le hwne
      intro d hd
      apply le_csSup hub
      refine ⟨hw hd, le_trans ?_ (le_csSup hvx ha)⟩
      rw [haw]
      exact le_csSup (bdd fun z hz => (hsx z (hw hz)).le) hd
    have heq : sSup v = sSup u := by
      apply le_antisymm (csSup_le hvne hstep)
      exact csSup_le' fun c hc => hc.2
    have hune : u.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      apply hz
      obtain ⟨a, ha⟩ := hvne
      have h0 : sSup v = 0 := by rw [heq, hemp, csSup_empty]; rfl
      have : a = sSup v := by
        apply le_antisymm (le_csSup hvx ha)
        rw [h0]; exact _root_.zero_le
      rwa [← this]
    exact ⟨hlt, u, fun c hc => hc.1, hune, heq⟩

def IsClubO (l : Ordinal.{0}) (E : Set Ordinal.{0}) : Prop :=
  E ⊆ Iio l ∧ (∀ a < l, ∃ e ∈ E, a < e) ∧ (∀ s ⊆ E, s.Nonempty → sSup s < l → sSup s ∈ E)

/-- Closure points of a function below a regular uncountable cardinal form a club. -/
lemma closure_club (c : Cardinal.{0}) (hc : c.IsRegular) (hunc : ℵ₀ < c)
    (H : Ordinal.{0} → Ordinal.{0}) (hH : ∀ a < c.ord, H a < c.ord) :
    IsClubO c.ord {d | d < c.ord ∧ ∀ a < d, H a < d} := by
  have hlim : Order.IsSuccLimit c.ord := isSuccLimit_ord hc.aleph0_le
  refine ⟨fun d hd => hd.1, ?_, ?_⟩
  · intro a ha
    have hM : ∀ b < c.ord, sSup ((fun z => H z + 1) '' Iio b) < c.ord := by
      intro b hb
      apply supReg c hc
      · refine mk_image_le.trans_lt ?_
        rw [mkIio]
        exact Cardinal.lift_lt.2 (lt_ord.1 hb)
      · rintro x ⟨z, hz, rfl⟩
        exact hlim.add_one_lt (hH z (hz.trans hb))
    let g : ℕ → Ordinal.{0} := fun n =>
      Nat.rec (a + 1) (fun _ p => max (p + 1) (sSup ((fun z => H z + 1) '' Iio p))) n
    have gs : ∀ n, g (n + 1) = max (g n + 1) (sSup ((fun z => H z + 1) '' Iio (g n))) :=
      fun n => rfl
    have gl : ∀ n, g n < c.ord := by
      intro n
      induction n with
      | zero => exact hlim.add_one_lt ha
      | succ n ih => rw [gs]; exact max_lt (hlim.add_one_lt ih) (hM _ ih)
    have hsup : sSup (range g) < c.ord := by
      apply supReg c hc
      · have := mk_range_le_lift (f := g)
        simp only [mk_nat, lift_aleph0, Cardinal.lift_uzero] at this
        refine this.trans_lt ?_
        rw [← lift_aleph0.{1, 0}]
        exact Cardinal.lift_lt.2 hunc
      · rintro x ⟨n, rfl⟩; exact gl n
    have hbdd : BddAbove (range g) := bdd (b := c.ord) (by rintro x ⟨n, rfl⟩; exact (gl n).le)
    refine ⟨sSup (range g), ⟨hsup, ?_⟩, ?_⟩
    · intro b hb
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ := exists_lt_of_lt_csSup (range_nonempty g) hb
      have h1 : H b + 1 ≤ sSup ((fun z => H z + 1) '' Iio (g n)) := by
        apply le_csSup
        · refine bdd (b := c.ord) ?_
          rintro x ⟨z, hz, rfl⟩
          exact (hlim.add_one_lt (hH z (lt_trans hz (gl n)))).le
        · exact ⟨b, hn, rfl⟩
      have h2 : H b + 1 ≤ g (n + 1) := by rw [gs]; exact h1.trans (le_max_right _ _)
      exact (lt_add_one _).trans_le (h2.trans (le_csSup hbdd ⟨n + 1, rfl⟩))
    · exact (lt_add_one a).trans_le (le_csSup hbdd ⟨0, rfl⟩)
  · intro s hs hne hlt
    refine ⟨hlt, fun a ha => ?_⟩
    obtain ⟨d, hd, had⟩ := exists_lt_of_lt_csSup hne ha
    exact ((hs hd).2 a had).trans_le (le_csSup (bdd fun z hz => (hs hz).1.le) hd)

/-- Shelah club guessing. -/
lemma guessing (l th : Cardinal.{0}) (hl : l.IsRegular) (hthr : th.IsRegular) (hlt : Order.succ th < l) :
    ∃ Cg : Ordinal.{0} → Set Ordinal.{0}, (∀ d, #(Cg d) ≤ lc th) ∧
      ∀ E, IsClubO l.ord E → ∃ d < l.ord, d.cof = th ∧ Cg d ⊆ E ∧ Cg d ⊆ Iio d ∧
        (∀ a < d, ∃ c ∈ Cg d, a < c) := by
  have hth : ℵ₀ ≤ th := hthr.aleph0_le
  have hthl : th < l := (Order.le_succ th).trans_lt hlt
  have h0th : ℵ₀ < Order.succ th := hth.trans_lt (Order.lt_succ th)
  have hsreg : (Order.succ th).IsRegular := isRegular_succ hth
  have hc : ∀ d : Ordinal.{0}, ∃ c : Set Ordinal.{0}, #c ≤ lc th ∧
      (d.cof = th → c ⊆ Iio d ∧ ∀ a < d, ∃ x ∈ c, a < x) := by
    intro d
    by_cases h : d.cof = th
    · have hlim : Order.IsSuccLimit d := one_lt_cof_iff.1 (by rw [h]; exact one_lt_aleph0.trans_le hth)
      obtain ⟨t, ht, ht'⟩ := Order.exists_cof_eq (Iio d)
      refine ⟨Subtype.val '' t, ?_, fun _ => ⟨?_, ?_⟩⟩
      · refine mk_image_le.trans ?_
        rw [ht', Ordinal.cof_Iio, ← Ordinal.lift_cof, h]
      · rintro x ⟨y, _, rfl⟩; exact y.2
      · intro a ha
        obtain ⟨y, hy, hay⟩ := ht ⟨a + 1, hlim.add_one_lt ha⟩
        exact ⟨y.1, ⟨y, hy, rfl⟩, (lt_add_one a).trans_le hay⟩
    · exact ⟨∅, by simp, fun h' => (h h').elim⟩
  choose c hcard hcof using hc
  let T : Set Ordinal.{0} → Ordinal.{0} → Set Ordinal.{0} := fun E d =>
    (fun a => sSup (E ∩ Iic a)) '' {a | a ∈ c d ∧ (E ∩ Iic a).Nonempty}
  have hT : ∀ E d, #(T E d) ≤ lc th := fun E d =>
    mk_image_le.trans ((mk_le_mk_of_subset fun a ha => ha.1).trans (hcard d))
  by_contra hcon
  have bad : ∀ E, IsClubO l.ord E → ∃ E', IsClubO l.ord E' ∧
      ∀ d < l.ord, d.cof = th → T E d ⊆ E' → T E d ⊆ Iio d → (∀ a < d, ∃ x ∈ T E d, a < x) → False := by
    intro E _
    by_contra h
    apply hcon
    refine ⟨T E, hT E, fun E' hE' => ?_⟩
    by_contra h'
    apply h
    exact ⟨E', hE', fun d hd h1 h2 h3 h4 => h' ⟨d, hd, h1, h2, h3, h4⟩⟩
  choose nxt hnxt hbad using bad
  have hunc : ℵ₀ < l := h0th.trans hlt
  let U : {E // IsClubO l.ord E} → {E // IsClubO l.ord E} := fun E => ⟨nxt E.1 E.2, hnxt E.1 E.2⟩
  have inter : ∀ (F : Set (Set Ordinal.{0})), #F < lc l → F.Nonempty → (∀ E ∈ F, IsClubO l.ord E) →
      IsClubO l.ord {a | ∀ E ∈ F, a ∈ E} := by
    intro F hF hne hE
    obtain ⟨E0, hE0⟩ := hne
    refine ⟨fun a ha => (hE E0 hE0).1 (ha E0 hE0), ?_, ?_⟩
    · intro a ha
      have hnx : ∀ E ∈ F, ∀ b < l.ord, ∃ e ∈ E, b < e := fun E hEF => (hE E hEF).2.1
      have hlim : Order.IsSuccLimit l.ord := isSuccLimit_ord hl.aleph0_le
      choose! nx hnx1 hnx2 using hnx
      let H : Ordinal.{0} → Ordinal.{0} := fun b => sSup ((fun E => nx E b + 1) '' F)
      have hsm : ∀ b < l.ord, ∀ E ∈ F, nx E b + 1 < l.ord := fun b hb E hEF =>
        hlim.add_one_lt ((hE E hEF).1 (hnx1 E hEF b hb))
      have hH : ∀ b < l.ord, H b < l.ord := by
        intro b hb
        apply supReg l hl
        · exact mk_image_le.trans_lt hF
        · rintro x ⟨E, hEF, rfl⟩; exact hsm b hb E hEF
      have cl := closure_club l hl hunc H hH
      have hbig : ∀ a < l.ord, ∃ d ∈ {d | d < l.ord ∧ ∀ a < d, H a < d}, a < d := cl.2.1
      obtain ⟨d, ⟨hdl, hd⟩, had⟩ := hbig a ha
      refine ⟨d, fun E hEF => ?_, had⟩
      have hsub : ∀ b < d, ∃ e ∈ E, b < e ∧ e < d := by
        intro b hb
        have hbl := hb.trans hdl
        refine ⟨nx E b, hnx1 E hEF b hbl, hnx2 E hEF b hbl, ?_⟩
        refine lt_of_lt_of_le (lt_add_one _) (le_trans ?_ (hd b hb).le)
        apply le_csSup
        · refine bdd (b := l.ord) ?_
          rintro x ⟨E', hE', rfl⟩; exact (hsm b hbl E' hE').le
        · exact ⟨E, hEF, rfl⟩
      have heq : sSup (E ∩ Iio d) = d := by
        apply le_antisymm (csSup_le' fun x hx => le_of_lt hx.2)
        by_contra hh
        obtain ⟨e, he, h1, h2⟩ := hsub _ (not_le.1 hh)
        have : e ≤ sSup (E ∩ Iio d) := le_csSup (bdd fun x hx => le_of_lt hx.2) ⟨he, h2⟩
        exact absurd h1 (not_lt.2 this)
      have hne' : (E ∩ Iio d).Nonempty := by
        obtain ⟨e, he, _, h2⟩ := hsub a had
        exact ⟨e, he, h2⟩
      have := (hE E hEF).2.2 (E ∩ Iio d) inter_subset_left hne' (by rw [heq]; exact hdl)
      rwa [heq] at this
    · intro s hs hne hlt' E hEF
      exact (hE E hEF).2.2 s (fun a ha => hs ha E hEF) hne hlt'
  have huniv : IsClubO l.ord (Iio l.ord) := by
    refine ⟨Subset.rfl, ?_, fun s _ _ h => h⟩
    intro a ha
    exact ⟨a + 1, (isSuccLimit_ord hl.aleph0_le).add_one_lt ha, lt_add_one a⟩
  let I := (Order.succ th).ord
  have wf : WellFounded (fun a b : Ordinal.{0} => a < b) := wellFounded_lt
  let step : (i : Ordinal.{0}) → ((j : Ordinal.{0}) → j < i → Set Ordinal.{0}) → Set Ordinal.{0} :=
    fun i prev =>
      {a | a < l.ord ∧ ∀ j, ∀ h : j < i, ∀ hc : IsClubO l.ord (prev j h),
        a ∈ prev j h ∧ a ∈ nxt (prev j h) hc}
  let Es : Ordinal.{0} → Set Ordinal.{0} := wf.fix step
  have hEs : ∀ i, Es i = step i (fun j _ => Es j) := fun i => wf.fix_eq step i
  have hmem : ∀ i a, a ∈ Es i ↔ a < l.ord ∧ ∀ j < i, ∀ hc : IsClubO l.ord (Es j),
      a ∈ Es j ∧ a ∈ nxt (Es j) hc := by
    intro i a; rw [hEs i]; rfl
  have hclub : ∀ i < I, IsClubO l.ord (Es i) := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro hi
      let F : Set (Set Ordinal.{0}) := insert (Iio l.ord)
        ((fun j => Es j) '' Iio i ∪ (fun j => if h : IsClubO l.ord (Es j) then nxt (Es j) h else Iio l.ord) '' Iio i)
      have hF : #F < lc l := by
        have hIi : #(Iio i) ≤ lc th := by
          rw [mkIio]; exact Cardinal.lift_le.2 (Order.lt_succ_iff.1 (lt_ord.1 hi))
        have hinf : ℵ₀ ≤ lc l := by
          rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_le.2 hl.aleph0_le
        refine mk_insert_le.trans_lt (add_lt_of_lt hinf ?_ (one_lt_aleph0.trans_le hinf))
        refine (mk_union_le _ _).trans_lt (add_lt_of_lt hinf ?_ ?_) <;>
          exact mk_image_le.trans_lt (hIi.trans_lt (Cardinal.lift_lt.2 hthl))
      have hFc : ∀ E ∈ F, IsClubO l.ord E := by
        rintro E (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact huniv
        · exact ih j hj (lt_trans hj hi)
        · have := ih j hj (lt_trans hj hi)
          simp only [dif_pos this]
          exact hnxt _ _
      have key := inter F hF ⟨_, mem_insert _ _⟩ hFc
      have heq : Es i = {a | ∀ E ∈ F, a ∈ E} := by
        ext a
        rw [hmem]
        constructor
        · rintro ⟨ha, h⟩ E (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
          · exact ha
          · exact (h j hj (ih j hj (lt_trans hj hi))).1
          · have hcj := ih j hj (lt_trans hj hi)
            simp only [dif_pos hcj]
            exact (h j hj hcj).2
        · intro h
          refine ⟨h _ (mem_insert _ _), fun j hj hcj => ⟨?_, ?_⟩⟩
          · exact h _ (Or.inr (Or.inl ⟨j, hj, rfl⟩))
          · have := h _ (Or.inr (Or.inr ⟨j, hj, rfl⟩))
            simpa only [dif_pos hcj] using this
      rw [heq]; exact key
  have hIlim : Order.IsSuccLimit I := isSuccLimit_ord h0th.le
  have hImk : #(Iio I) = lc (Order.succ th) := mkIio_ord _
  let F : Set (Set Ordinal.{0}) := (fun j => Es j) '' Iio I
  have hF : #F < lc l := by
    refine mk_image_le.trans_lt ?_
    rw [hImk]; exact Cardinal.lift_lt.2 hlt
  have h0I : (0 : Ordinal) < I := hIlim.bot_lt
  have key := inter F hF ⟨_, 0, h0I, rfl⟩ (by rintro E ⟨j, hj, rfl⟩; exact hclub j hj)
  set Z : Set Ordinal.{0} := {a | ∀ E ∈ F, a ∈ E} with hZ
  have hacc : ∃ d < l.ord, d.cof = th ∧ ∀ a < d, ∃ z ∈ Z, a < z ∧ z < d := by
    have hz : ∀ b < l.ord, ∃ z ∈ Z, b < z := key.2.1
    choose! nz hz1 hz2 using hz
    have hlim : Order.IsSuccLimit l.ord := isSuccLimit_ord hl.aleph0_le
    let g : Ordinal.{0} → Ordinal.{0} := wellFounded_lt.fix
      (fun i prev => nz (sSup (range fun j : Iio i => prev j.1 j.2 + 1)))
    have hg : ∀ i, g i = nz (sSup (range fun j : Iio i => g j.1 + 1)) :=
      fun i => wellFounded_lt.fix_eq _ i
    have hrange : ∀ i : Ordinal.{0}, (range fun j : Iio i => g j.1 + 1) = (fun j => g j + 1) '' Iio i := by
      intro i; exact (image_eq_range (fun j => g j + 1) (Iio i)).symm
    have hthord : th.ord < l.ord := ord_lt_ord.2 hthl
    have hgb : ∀ i < th.ord, g i < l.ord ∧ sSup (range fun j : Iio i => g j.1 + 1) < l.ord := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        intro hi
        have hs : sSup (range fun j : Iio i => g j.1 + 1) < l.ord := by
          apply supReg l hl
          · rw [hrange]
            refine mk_image_le.trans_lt ?_
            rw [mkIio]
            exact Cardinal.lift_lt.2 ((lt_ord.1 hi).trans hthl)
          · rw [hrange]
            rintro x ⟨j, hj, rfl⟩
            exact hlim.add_one_lt (ih j hj (lt_trans hj hi)).1
        refine ⟨?_, hs⟩
        rw [hg i]; exact key.1 (hz1 _ hs)
    have hmono : ∀ i j, i < j → j < th.ord → g i < g j := by
      intro i j hij hj
      have h1 : g i + 1 ≤ sSup (range fun k : Iio j => g k.1 + 1) := by
        rw [hrange]
        apply le_csSup
        · refine bdd (b := l.ord) ?_
          rintro x ⟨k, hk, rfl⟩
          exact (hlim.add_one_lt (hgb k (lt_trans hk hj)).1).le
        · exact ⟨i, hij, rfl⟩
      rw [hg j]
      exact (lt_add_one _).trans_le (h1.trans (le_of_lt (hz2 _ (hgb j hj).2)))
    have hthlim : Order.IsSuccLimit th.ord := isSuccLimit_ord hth
    let G : Set Ordinal.{0} := g '' Iio th.ord
    have hGmk : #G ≤ lc th := by
      refine mk_image_le.trans ?_
      rw [mkIio_ord]
    have hGb : BddAbove G := bdd (b := l.ord) (by
      rintro x ⟨i, hi, rfl⟩; exact (hgb i hi).1.le)
    have hdl : sSup G < l.ord := by
      apply supReg l hl
      · exact hGmk.trans_lt (Cardinal.lift_lt.2 hthl)
      · rintro x ⟨i, hi, rfl⟩; exact (hgb i hi).1
    have hlt_d : ∀ i < th.ord, g i < sSup G := by
      intro i hi
      have h1 := hthlim.add_one_lt hi
      exact (hmono i _ (lt_add_one i) h1).trans_le (le_csSup hGb ⟨_, h1, rfl⟩)
    have hbelow : ∀ a < sSup G, ∃ i < th.ord, a < g i := by
      intro a ha
      obtain ⟨x, ⟨i, hi, rfl⟩, h⟩ := exists_lt_of_lt_csSup
        (show G.Nonempty from ⟨g 0, 0, hthlim.bot_lt, rfl⟩) ha
      exact ⟨i, hi, h⟩
    refine ⟨sSup G, hdl, ?_, ?_⟩
    swap
    · intro a ha
      obtain ⟨i, hi, hai⟩ := hbelow a ha
      refine ⟨g i, ?_, hai, hlt_d i hi⟩
      rw [hg i]; exact hz1 _ (hgb i hi).2
    apply le_antisymm
    · apply Cardinal.lift_le.{1}.1
      rw [Ordinal.lift_cof, ← Ordinal.cof_Iio]
      refine (Order.cof_le (s := {x : Iio (sSup G) | x.1 ∈ G}) ?_).trans
        (le_trans ?_ hGmk)
      · intro x
        obtain ⟨i, hi, h⟩ := hbelow x.1 x.2
        exact ⟨⟨g i, hlt_d i hi⟩, ⟨i, hi, rfl⟩, Subtype.coe_le_coe.1 h.le⟩
      · refine mk_le_of_injective (f := fun x => (⟨x.1.1, x.2⟩ : G)) ?_
        intro x y h
        exact Subtype.ext (Subtype.ext (congrArg (fun z : G => z.1) h))
    · by_contra hcon
      rw [not_le] at hcon
      obtain ⟨t, ht, ht'⟩ := Order.exists_cof_eq (Iio (sSup G))
      have htc : #t < lc th := by
        rw [ht', Ordinal.cof_Iio, ← Ordinal.lift_cof]
        exact Cardinal.lift_lt.2 hcon
      have hix : ∀ x : Iio (sSup G), ∃ i < th.ord, x.1 < g i := fun x => hbelow x.1 x.2
      choose ix hix1 hix2 using hix
      set w := sSup ((fun x => ix x + 1) '' t) with hw
      have hwlt : w < th.ord := by
        apply supReg th hthr
        · exact mk_image_le.trans_lt htc
        · rintro y ⟨x, _, rfl⟩; exact hthlim.add_one_lt (hix1 x)
      obtain ⟨x, hx, hle⟩ := ht ⟨g w, hlt_d w hwlt⟩
      have h1 : ix x < w := by
        refine (lt_add_one _).trans_le (le_csSup ?_ ⟨x, hx, rfl⟩)
        refine bdd (b := th.ord) ?_
        rintro y ⟨z, _, rfl⟩; exact (hthlim.add_one_lt (hix1 z)).le
      have h2 : g w ≤ x.1 := hle
      exact absurd ((hix2 x).trans (hmono _ _ h1 hwlt)) (not_lt.2 h2)
  obtain ⟨d, hdl, hdcof, hd⟩ := hacc
  obtain ⟨hcsub, hccof⟩ := hcof d hdcof
  have hZE : ∀ i < I, Z ⊆ Es i := fun i hi z hz => hz _ ⟨i, hi, rfl⟩
  have hdlim : Order.IsSuccLimit d :=
    one_lt_cof_iff.1 (by rw [hdcof]; exact one_lt_aleph0.trans_le hth)
  have hbelow_mono : ∀ i j, i ≤ j → j < I → Es j ⊆ Es i := by
    intro i j hij hj a ha
    rcases hij.eq_or_lt with rfl | h
    · exact ha
    · exact ((hmem j a).1 ha |>.2 i h (hclub i (h.trans hj))).1
  have hTE : ∀ i < I, T (Es i) d ⊆ Es i := by
    rintro i hi x ⟨a, ⟨ha, hne⟩, rfl⟩
    refine (hclub i hi).2.2 _ inter_subset_left hne ?_
    exact (csSup_le hne fun y hy => hy.2).trans_lt ((hcsub ha).trans hdl)
  have hattain : ∀ i < I, ∀ a ∈ c d, (Es i ∩ Iic a).Nonempty → sSup (Es i ∩ Iic a) ∈ Es i ∩ Iic a := by
    intro i hi a ha hne
    have hle : sSup (Es i ∩ Iic a) ≤ a := csSup_le hne fun y hy => hy.2
    exact ⟨(hclub i hi).2.2 _ inter_subset_left hne (hle.trans_lt ((hcsub ha).trans hdl)), hle⟩
  let v : Ordinal.{0} → Ordinal.{0} → Ordinal.{0} := fun i a =>
    sSup ((fun x => x + 1) '' (Es i ∩ Iic a))
  have vbdd : ∀ i a, BddAbove ((fun x => x + 1) '' (Es i ∩ Iic a)) := by
    intro i a
    refine bdd (b := a + 1) ?_
    rintro y ⟨x, hx, rfl⟩
    have hxa : x ≤ a := hx.2
    exact add_le_add_left hxa 1
  have hstab : ∀ a ∈ c d, ∃ i < I, ∀ j, i ≤ j → j < I → v j a = v i a := by
    intro a _
    let V : Set Ordinal.{0} := (fun i => v i a) '' Iio I
    have hVne : V.Nonempty := ⟨_, 0, h0I, rfl⟩
    obtain ⟨i, hi, hiv⟩ := csInf_mem hVne
    refine ⟨i, hi, fun j hij hj => ?_⟩
    apply le_antisymm
    · exact csSup_le_csSup' (vbdd i a) (image_mono (inter_subset_inter_left _ (hbelow_mono i j hij hj)))
    · exact (show v i a = sInf V from hiv).le.trans (csInf_le' ⟨j, hj, rfl⟩)
  choose! st hst1 hst2 using hstab
  have hstar : sSup ((fun a => st a + 1) '' c d) < I := by
    apply supReg _ hsreg
    · exact mk_image_le.trans_lt ((hcard d).trans_lt (Cardinal.lift_lt.2 (Order.lt_succ th)))
    · rintro x ⟨a, ha, rfl⟩; exact hIlim.add_one_lt (hst1 a ha)
  set i := sSup ((fun a => st a + 1) '' c d) with hidef
  have hsti : ∀ a ∈ c d, st a ≤ i := by
    intro a ha
    refine (lt_add_one _).le.trans (le_csSup ?_ ⟨a, ha, rfl⟩)
    refine bdd (b := I) ?_
    rintro x ⟨b, hb, rfl⟩; exact (hIlim.add_one_lt (hst1 b hb)).le
  have hiI : i < I := hstar
  have hi1 : i + 1 < I := hIlim.add_one_lt hstar
  have hveq : ∀ a ∈ c d, v (i + 1) a = v i a := by
    intro a ha
    rw [hst2 a ha (i + 1) ((hsti a ha).trans (lt_add_one i).le) hi1, hst2 a ha i (hsti a ha) hiI]
  have hsame : ∀ a ∈ c d, (Es i ∩ Iic a).Nonempty →
      (Es (i + 1) ∩ Iic a).Nonempty ∧ sSup (Es (i + 1) ∩ Iic a) = sSup (Es i ∩ Iic a) := by
    intro a ha hne
    have hm := hattain i hiI a ha hne
    have h1 : sSup (Es i ∩ Iic a) < v (i + 1) a := by
      rw [hveq a ha]
      exact (lt_add_one _).trans_le (le_csSup (vbdd i a) ⟨_, hm, rfl⟩)
    have hne' : (Es (i + 1) ∩ Iic a).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have : v (i + 1) a = 0 := by
        show sSup _ = 0
        rw [hemp, image_empty, csSup_empty]; rfl
      rw [this] at h1
      exact absurd h1 (by simp)
    refine ⟨hne', le_antisymm ?_ ?_⟩
    · exact csSup_le_csSup (bdd fun y hy => hy.2) hne'
        (inter_subset_inter_left _ (hbelow_mono i (i + 1) (lt_add_one i).le hi1))
    · obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hne'.image _) h1
      exact (Order.lt_add_one_iff.1 hy).trans (le_csSup (bdd fun y hy => hy.2) hx)
  have hsub : T (Es i) d ⊆ T (Es (i + 1)) d := by
    rintro x ⟨a, ⟨ha, hne⟩, rfl⟩
    exact ⟨a, ⟨ha, (hsame a ha hne).1⟩, (hsame a ha hne).2⟩
  refine hbad (Es i) (hclub i hiI) d hdl hdcof ?_ ?_ ?_
  · intro x hx
    have := hTE (i + 1) hi1 (hsub hx)
    exact (((hmem _ x).1 this).2 i (lt_add_one i) (hclub i hiI)).2
  · rintro x ⟨a, ⟨ha, hne⟩, rfl⟩
    exact (csSup_le hne fun y hy => hy.2).trans_lt (hcsub ha)
  · intro b hb
    obtain ⟨z, hz, hbz, hzd⟩ := hd b hb
    obtain ⟨a, ha, hza⟩ := hccof z hzd
    have hzm : z ∈ Es i ∩ Iic a := ⟨hZE i hiI hz, hza.le⟩
    exact ⟨_, ⟨a, ⟨ha, z, hzm⟩, rfl⟩, hbz.trans_le (le_csSup (bdd fun y hy => hy.2) hzm)⟩

lemma limit_of (o : Ordinal.{0}) (h0 : 0 < o) (h : ∀ a < o, a + 1 < o) : Order.IsSuccLimit o :=
  ⟨not_isMin_of_lt h0, Order.isSuccPrelimit_of_succ_lt fun a ha => by
    rw [Order.succ_eq_add_one]; exact h a ha⟩

noncomputable def Ec (x : Ordinal.{0}) : Set Ordinal.{0} :=
  if h : ℵ₀ < x.cof then (small_club x h).choose else ∅

noncomputable def Bc (x : Ordinal.{0}) : ℕ → Set Ordinal.{0} :=
  if h : x < K then (cover x h).choose else fun _ => ∅

lemma Ec_spec (x : Ordinal.{0}) (h : ℵ₀ < x.cof) : Ec x ⊆ Iio x ∧ #(Ec x) ≤ lc x.cof ∧
    (∀ a < x, ∃ e ∈ Ec x, a < e) ∧ (∀ s ⊆ Ec x, s.Nonempty → sSup s < x → sSup s ∈ Ec x) := by
  rw [Ec, dif_pos h]; exact (small_club x h).choose_spec

lemma Ec_sub (x : Ordinal.{0}) : Ec x ⊆ Iio x := by
  by_cases h : ℵ₀ < x.cof
  · exact (Ec_spec x h).1
  · rw [Ec, dif_neg h]; exact empty_subset _

lemma Bc_spec (x : Ordinal.{0}) (h : x < K) : (∀ n, #(Bc x n) ≤ lc (ℵ_ (n : Ordinal))) ∧
    (∀ n, Bc x n ⊆ Iio x) ∧ (∀ a < x, ∀ᶠ n in atTop, a ∈ Bc x n) := by
  rw [Bc, dif_pos h]; exact (cover x h).choose_spec

lemma Bc_sub (x : Ordinal.{0}) (n : ℕ) : Bc x n ⊆ Iio x := by
  by_cases h : x < K
  · exact (Bc_spec x h).2.1 n
  · rw [Bc, dif_neg h]; exact empty_subset _

noncomputable def As (x : Ordinal.{0}) (n : ℕ) : Set Ordinal.{0} :=
  Bc x n ∪ {e | e ∈ Ec x ∧ x.cof ≤ ℵ_ ((n + 1 : ℕ) : Ordinal)}

lemma As_sub (x : Ordinal.{0}) (n : ℕ) : As x n ⊆ Iio x := by
  rintro e (h | h)
  · exact Bc_sub x n h
  · exact Ec_sub x h.1

noncomputable def f : Ordinal.{0} → ℕ → Ordinal.{0} :=
  wellFounded_lt.fix (fun x prev n =>
    sSup (range fun e : As x n => prev e.1 (As_sub x n e.2) n + 1))

lemma f_eq (x : Ordinal.{0}) (n : ℕ) : f x n = sSup ((fun e => f e n + 1) '' As x n) := by
  rw [image_eq_range]
  exact congrFun (wellFounded_lt.fix_eq (C := fun _ => ℕ → Ordinal.{0}) _ x) n

lemma θlim (n : ℕ) : Order.IsSuccLimit (θ n) := isSuccLimit_ord (aleph0_le_aleph _)

lemma f_lt (x : Ordinal.{0}) (hx : x < K) (n : ℕ) : f x n < θ n := by
  induction x using WellFoundedLT.induction with
  | _ x ih =>
    rw [f_eq]
    apply supReg _ (reg (n + 2))
    · refine mk_image_le.trans_lt ?_
      have hinf : ℵ₀ ≤ lc (ℵ_ ((n + 2 : ℕ) : Ordinal)) := by
        rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_le.2 (aleph0_le_aleph _)
      refine (mk_union_le _ _).trans_lt (add_lt_of_lt hinf ?_ ?_)
      · exact ((Bc_spec x hx).1 n).trans_lt
          (Cardinal.lift_lt.2 (aleph_lt_aleph.2 (Nat.cast_lt.2 (by omega))))
      · by_cases hc : x.cof ≤ ℵ_ ((n + 1 : ℕ) : Ordinal)
        · have hlt : lc (ℵ_ ((n + 1 : ℕ) : Ordinal)) < lc (ℵ_ ((n + 2 : ℕ) : Ordinal)) :=
            Cardinal.lift_lt.2 (aleph_lt_aleph.2 (Nat.cast_lt.2 (by omega)))
          refine lt_of_le_of_lt ?_ hlt
          by_cases h0 : ℵ₀ < x.cof
          · exact (mk_le_mk_of_subset fun e he => he.1).trans
              ((Ec_spec x h0).2.1.trans (Cardinal.lift_le.2 hc))
          · have : {e | e ∈ Ec x ∧ x.cof ≤ ℵ_ ((n + 1 : ℕ) : Ordinal)} = ∅ := by
              rw [Ec, dif_neg h0]; simp
            rw [this]; simp
        · have : {e | e ∈ Ec x ∧ x.cof ≤ ℵ_ ((n + 1 : ℕ) : Ordinal)} = ∅ := by
            ext e; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]; exact fun _ => hc
          rw [this, mk_emptyCollection]
          exact lt_of_lt_of_le aleph0_pos hinf
    · rintro y ⟨e, he, rfl⟩
      have hex := As_sub x n he
      exact (θlim n).add_one_lt (ih e hex (lt_trans hex hx))

lemma f_step (x : Ordinal.{0}) (hx : x < K) (n : ℕ) (e : Ordinal.{0}) (he : e ∈ As x n) :
    f e n < f x n := by
  refine (lt_add_one _).trans_le ?_
  rw [f_eq x]
  refine le_csSup (bdd (b := θ n) ?_) ⟨e, he, rfl⟩
  rintro y ⟨z, hz, rfl⟩
  have hzx := As_sub x n hz
  exact ((θlim n).add_one_lt (f_lt z (lt_trans hzx hx) n)).le

lemma f_mono (a x : Ordinal.{0}) (h : a < x) (hx : x < K) : ∀ᶠ n in atTop, f a n < f x n := by
  filter_upwards [(Bc_spec x hx).2.2 a h] with n hn
  exact f_step x hx n a (Or.inl hn)

/-- The interleaving property supplied by club guessing. -/
lemma interleave (mu : Cardinal.{0}) (hmu : mu.IsRegular) (h0 : ℵ₀ < mu) (hsmall : mu < ℵ_ ω)
    (g : Ordinal.{0} → Ordinal.{0}) (hg : ∀ x < K, g x < K) (x0 : Ordinal.{0}) (hx0 : x0 < K) :
    ∃ (J : Set Ordinal.{0}) (eta : Ordinal.{0} → Ordinal.{0}) (s : Ordinal.{0} → ℕ → Ordinal.{0}),
      (∀ A ⊆ J, #A < lc mu → ∃ j ∈ J, ∀ a ∈ A, a < j) ∧
      (∀ j ∈ J, eta j < K) ∧
      (∀ j ∈ J, ∀ j' ∈ J, j < j' → g (eta j) < eta j' ∧ eta j < eta j') ∧
      (∀ j ∈ J, ∀ j' ∈ J, j ≤ j' → ∀ n, s j n ≤ s j' n) ∧
      (∀ j ∈ J, ∀ n, s j n ≤ θ n) ∧
      (∀ j ∈ J, ∀ n, f (eta j) n ≤ s j n) ∧
      (∀ j ∈ J, ∀ j' ∈ J, j < j' → ∀ᶠ n in atTop, s j n < f (eta j') n) := by
  set lam := Order.succ (Order.succ mu) with hlam
  have hlreg : lam.IsRegular := isRegular_succ (h0.le.trans (Order.le_succ mu))
  have hmulam : Order.succ mu < lam := Order.lt_succ _
  have h0lam : ℵ₀ < lam := h0.trans_le ((Order.le_succ mu).trans (Order.le_succ _))
  obtain ⟨m, hm⟩ := lt_aleph_om hsmall
  have hlamm : lam ≤ ℵ_ ((m + 2 : ℕ) : Ordinal) := by
    have h1 : Order.succ mu ≤ ℵ_ ((m + 1 : ℕ) : Ordinal) := by
      refine Order.succ_le_of_lt (hm.trans (aleph_lt_aleph.2 (Nat.cast_lt.2 (by omega))))
    have h2 : ℵ_ ((m + 1 : ℕ) : Ordinal) < ℵ_ ((m + 2 : ℕ) : Ordinal) :=
      aleph_lt_aleph.2 (Nat.cast_lt.2 (by omega))
    exact Order.succ_le_of_lt (h1.trans_lt h2)
  have hlamom : lam < ℵ_ ω := hlamm.trans_lt (aln _)
  have hlamK : lam < ℵ_ (ω + 1) := hlamom.trans alK
  have hlamlim : Order.IsSuccLimit lam.ord := isSuccLimit_ord hlreg.aleph0_le
  obtain ⟨Cg, _, hguess⟩ := guessing lam mu hlreg hmu hmulam
  have hKlim : Order.IsSuccLimit K := isSuccLimit_ord (aleph0_le_aleph _)
  have hLK : ∀ a < K, #(Iio a) ≤ lc (ℵ_ ω) := fun a ha => mk_le_of_lt_K ha
  have hlamordK : lam.ord < K := ord_lt_ord.2 hlamK
  let E0 : (i : Ordinal.{0}) → ((k : Ordinal.{0}) → k < i → Ordinal.{0}) → Ordinal.{0} → Ordinal.{0} :=
    fun i prev j => max (x0 + 1) (sSup {y | ∃ k, ∃ h : k < i, k < j ∧ y = prev k h})
  let pick : (ℕ → Ordinal.{0}) → Ordinal.{0} := fun s =>
    if h : ∃ x < K, ∀ᶠ n in atTop, s n < f x n then h.choose else 0
  let S0 : (Ordinal.{0} → Ordinal.{0}) → Ordinal.{0} → Ordinal.{0} → ℕ → Ordinal.{0} :=
    fun eta d j n => sSup ((fun j' => f (eta j') n) '' (Cg d ∩ Iic j))
  let body : (i : Ordinal.{0}) → ((k : Ordinal.{0}) → k < i → Ordinal.{0}) → Ordinal.{0} :=
    fun i prev => sSup (insert (g (E0 i prev i)) (insert (E0 i prev i)
      ((fun d => pick (S0 (E0 i prev) d i)) '' Iio lam.ord))) + 1
  let step : Ordinal.{0} → Ordinal.{0} := wellFounded_lt.fix body
  let eta : Ordinal.{0} → Ordinal.{0} := fun j => max (x0 + 1) (sSup (step '' Iio j))
  have hE0 : ∀ i j, j ≤ i → E0 i (fun k _ => step k) j = eta j := by
    intro i j hji
    have : {y | ∃ k, ∃ _ : k < i, k < j ∧ y = step k} = step '' Iio j := by
      ext y
      constructor
      · rintro ⟨k, _, hk, rfl⟩; exact ⟨k, hk, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨k, lt_of_lt_of_le hk hji, hk, rfl⟩
    show max (x0 + 1) _ = max (x0 + 1) _
    rw [this]
  have hS0 : ∀ i d, S0 (E0 i (fun k _ => step k)) d i = S0 eta d i := by
    intro i d
    funext n
    refine congrArg sSup (image_congr fun j hj => ?_)
    show f (E0 i (fun k _ => step k) j) n = f (eta j) n
    rw [hE0 i j hj.2]
  have hstep : ∀ i, step i = sSup (insert (g (eta i)) (insert (eta i)
      ((fun d => pick (S0 eta d i)) '' Iio lam.ord))) + 1 := by
    intro i
    have h1 : step i = body i (fun k _ => step k) := wellFounded_lt.fix_eq body i
    rw [h1]
    show sSup (insert (g (E0 i (fun k _ => step k) i)) (insert (E0 i (fun k _ => step k) i)
      ((fun d => pick (S0 (E0 i (fun k _ => step k)) d i)) '' Iio lam.ord))) + 1 = _
    rw [hE0 i i le_rfl]
    simp only [hS0]
  have hpickK : ∀ s, pick s < K := by
    intro s
    simp only [pick]
    split
    next h => exact h.choose_spec.1
    next => exact hKlim.bot_lt
  have hfin : ∀ i, BddAbove (insert (g (eta i)) (insert (eta i)
      ((fun d => pick (S0 eta d i)) '' Iio lam.ord))) := by
    intro i
    exact ((Ordinal.bddAbove_of_small (s := (fun d => pick (S0 eta d i)) '' Iio lam.ord)).insert _).insert _
  have hstep_eta : ∀ i, eta i < step i := by
    intro i
    rw [hstep]
    exact (le_csSup (hfin i) (mem_insert_of_mem _ (mem_insert _ _))).trans_lt (lt_add_one _)
  have hstep_g : ∀ i, g (eta i) < step i := by
    intro i
    rw [hstep]
    exact (le_csSup (hfin i) (mem_insert _ _)).trans_lt (lt_add_one _)
  have hstep_pick : ∀ i, ∀ d < lam.ord, pick (S0 eta d i) < step i := by
    intro i d hd
    rw [hstep i]
    exact (le_csSup (hfin i) (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨d, hd, rfl⟩))).trans_lt
      (lt_add_one _)
  have hsb : ∀ j, BddAbove (step '' Iio j) := fun j => Ordinal.bddAbove_of_small
  have hle : ∀ i j, i < j → step i ≤ eta j := by
    intro i j h
    exact (le_csSup (hsb j) ⟨i, h, rfl⟩).trans (le_max_right _ _)
  have hmono : StrictMono eta := fun i j h => (hstep_eta i).trans_le (hle i j h)
  have hnormal : Order.IsNormal eta := by
    rw [Order.isNormal_iff]
    refine ⟨hmono, fun o ho a ha => ?_⟩
    refine max_le ?_ (csSup_le' ?_)
    · exact (le_max_left _ _).trans (ha 0 ho.bot_lt)
    · rintro y ⟨k, hk, rfl⟩
      have hk1 : k + 1 < o := ho.add_one_lt hk
      exact (hle k (k + 1) (lt_add_one k)).trans (ha _ hk1)
  have hetaK : ∀ i ≤ lam.ord, eta i < K := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      intro hi
      have hiK : i < K := hi.trans_lt hlamordK
      refine max_lt (hKlim.add_one_lt hx0) (supK _ (mk_image_le.trans (hLK i hiK)) ?_)
      rintro y ⟨k, hk, rfl⟩
      have hkl : k < lam.ord := lt_of_lt_of_le hk hi
      have hek := ih k hk hkl.le
      rw [hstep]
      refine hKlim.add_one_lt (supK _ ?_ ?_)
      · have hinf : ℵ₀ ≤ lc (ℵ_ ω) := by
          rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_le.2 (aleph0_le_aleph _)
        have h1 : (1 : Cardinal.{1}) ≤ lc (ℵ_ ω) := one_le_aleph0.trans hinf
        refine mk_insert_le.trans (add_le_of_le hinf (mk_insert_le.trans (add_le_of_le hinf ?_ h1)) h1)
        refine mk_image_le.trans ?_
        rw [mkIio_ord]; exact Cardinal.lift_le.2 hlamom.le
      · rintro z (rfl | rfl | ⟨d, _, rfl⟩)
        · exact hg _ hek
        · exact hek
        · exact hpickK _
  set xs := eta lam.ord with hxs
  have hxsK : xs < K := hetaK _ le_rfl
  have hxscof : xs.cof = lam := by
    rw [hxs, Ordinal.cof_map_of_isNormal hnormal hlamlim, hlreg.cof_ord]
  have h0xs : ℵ₀ < xs.cof := by rw [hxscof]; exact h0lam
  obtain ⟨_, _, hEcof, hEcl⟩ := Ec_spec xs h0xs
  have hreach : ∀ e < xs, ∃ b < lam.ord, e < eta b := by
    intro e he
    by_contra h
    have : eta lam.ord ≤ e :=
      (Order.isNormal_iff.1 hnormal).2 _ hlamlim e fun b hb => not_lt.1 fun hh => h ⟨b, hb, hh⟩
    exact absurd he (not_lt.2 this)
  have hclubE : IsClubO lam.ord {i | i < lam.ord ∧ eta i ∈ Ec xs} := by
    refine ⟨fun i hi => hi.1, ?_, ?_⟩
    · intro a ha
      have hnx : ∀ i : Iio lam.ord, ∃ b : Iio lam.ord, ∃ e ∈ Ec xs, eta i.1 < e ∧ e < eta b.1 := by
        intro i
        obtain ⟨e, he, h1⟩ := hEcof (eta i.1) (hmono i.2)
        obtain ⟨b, hb, h2⟩ := hreach e (Ec_sub xs he)
        exact ⟨⟨b, hb⟩, e, he, h1, h2⟩
      choose nb ee hee h1 h2 using hnx
      let q : ℕ → Iio lam.ord := fun k =>
        Nat.rec (motive := fun _ => Iio lam.ord) ⟨a + 1, hlamlim.add_one_lt ha⟩ (fun _ p => nb p) k
      have qs : ∀ k, q (k + 1) = nb (q k) := fun k => rfl
      have qlt : ∀ k, (q k).1 < (q (k + 1)).1 := by
        intro k
        rw [qs]
        exact hmono.lt_iff_lt.1 ((h1 (q k)).trans (h2 (q k)))
      set o := sSup (range fun k => (q k).1) with ho
      have hqb : BddAbove (range fun k => (q k).1) := bdd (b := lam.ord)
        (by rintro y ⟨k, rfl⟩; exact (q k).2.le)
      have hqo : ∀ k, (q k).1 < o := fun k => (qlt k).trans_le (le_csSup hqb ⟨k + 1, rfl⟩)
      have hol : o < lam.ord := by
        apply supReg lam hlreg
        · have := mk_range_le_lift (f := fun k => (q k).1)
          simp only [mk_nat, lift_aleph0, Cardinal.lift_uzero] at this
          refine this.trans_lt ?_
          rw [← lift_aleph0.{1, 0}]
          exact Cardinal.lift_lt.2 h0lam
        · rintro y ⟨k, rfl⟩; exact (q k).2
      have holim : Order.IsSuccLimit o := by
        refine limit_of o (lt_of_le_of_lt _root_.zero_le (hqo 0)) fun b hb => ?_
        obtain ⟨y, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (range_nonempty _) hb
        exact (Order.add_one_le_of_lt hk).trans_lt (hqo k)
      have hebdd : BddAbove (range fun k => ee (q k)) := Ordinal.bddAbove_of_small
      have heta : eta o = sSup (range fun k => ee (q k)) := by
        apply le_antisymm
        · refine (Order.isNormal_iff.1 hnormal).2 _ holim _ fun b hb => ?_
          obtain ⟨y, ⟨k, rfl⟩, hk⟩ := exists_lt_of_lt_csSup (range_nonempty _) hb
          exact (hmono hk).le.trans ((h1 (q k)).le.trans (le_csSup hebdd ⟨k, rfl⟩))
        · refine csSup_le (range_nonempty _) ?_
          rintro y ⟨k, rfl⟩
          exact ((h2 (q k)).trans (hmono (hqo (k + 1)))).le
      refine ⟨o, ⟨hol, ?_⟩, ?_⟩
      · rw [heta]
        refine hEcl _ (by rintro y ⟨k, rfl⟩; exact hee _) (range_nonempty _) ?_
        rw [← heta]; exact hmono hol
      · exact (lt_add_one a).trans (hqo 0)
    · intro v hv hvne hlt
      refine ⟨hlt, ?_⟩
      have hvb : BddAbove v := bdd fun y hy => (hv hy).1.le
      by_cases hz : sSup v ∈ v
      · exact (hv hz).2
      have hbelow : ∀ b < sSup v, ∃ y ∈ v, b < y ∧ y < sSup v := by
        intro b hb
        obtain ⟨y, hy, hby⟩ := exists_lt_of_lt_csSup hvne hb
        exact ⟨y, hy, hby, lt_of_le_of_ne (le_csSup hvb hy) (fun h => hz (h ▸ hy))⟩
      have h0v : 0 < sSup v := by
        by_contra h
        have h00 : sSup v = 0 := le_antisymm (not_lt.1 h) _root_.zero_le
        obtain ⟨y, hy⟩ := hvne
        have : y = sSup v := le_antisymm (le_csSup hvb hy) (by rw [h00]; exact _root_.zero_le)
        exact hz (this ▸ hy)
      have hlimv : Order.IsSuccLimit (sSup v) := by
        refine limit_of _ h0v fun b hb => ?_
        obtain ⟨y, _, hby, hy⟩ := hbelow b hb
        exact (Order.add_one_le_of_lt hby).trans_lt hy
      have hib : BddAbove (eta '' v) := hmono.monotone.map_bddAbove hvb
      have heta : eta (sSup v) = sSup (eta '' v) := by
        apply le_antisymm
        · refine (Order.isNormal_iff.1 hnormal).2 _ hlimv _ fun b hb => ?_
          obtain ⟨y, hy, hby, _⟩ := hbelow b hb
          exact (hmono hby).le.trans (le_csSup hib ⟨y, hy, rfl⟩)
        · refine csSup_le (hvne.image _) ?_
          rintro y ⟨z, hz', rfl⟩
          exact hmono.monotone (le_csSup hvb hz')
      rw [heta]
      refine hEcl _ (by rintro y ⟨z, hz', rfl⟩; exact (hv hz').2) (hvne.image _) ?_
      rw [← heta]; exact hmono hlt
  obtain ⟨d, hdl, hdcof, hCE, hCd, hCcof⟩ := hguess _ hclubE
  have hJl : ∀ j ∈ Cg d, j < lam.ord := fun j hj => (hCE hj).1
  have hfθ : ∀ j ∈ Cg d, ∀ n, f (eta j) n ≤ θ n := fun j hj n =>
    (f_lt _ (hetaK _ (hJl j hj).le) n).le
  have hSb : ∀ j n, BddAbove ((fun j' => f (eta j') n) '' (Cg d ∩ Iic j)) := by
    intro j n
    refine bdd (b := θ n) ?_
    rintro y ⟨z, hz, rfl⟩; exact hfθ z hz.1 n
  refine ⟨Cg d, eta, S0 eta d, ?_, fun j hj => hetaK _ (hJl j hj).le, ?_, ?_, ?_, ?_, ?_⟩
  · intro A hA hcard
    have hAd : sSup A < d := supLt d A (by rwa [hdcof]) fun a ha => hCd (hA ha)
    obtain ⟨j, hj, hlt⟩ := hCcof _ hAd
    refine ⟨j, hj, fun a ha => lt_of_le_of_lt (le_csSup (bdd (b := d) ?_) ha) hlt⟩
    intro y hy
    exact le_of_lt (hCd (hA hy))
  · intro j _ j' _ hlt
    exact ⟨(hstep_g j).trans_le (hle j j' hlt), hmono hlt⟩
  · intro j _ j' _ hjj n
    exact csSup_le_csSup' (hSb j' n) (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hjj)))
  · intro j _ n
    exact csSup_le' (by rintro y ⟨z, hz, rfl⟩; exact hfθ z hz.1 n)
  · intro j hj n
    exact le_csSup (hSb j n) ⟨j, ⟨hj, le_refl j⟩, rfl⟩
  · intro j _ j' _ hlt
    have hex : ∃ x < K, ∀ᶠ n in atTop, S0 eta d j n < f x n := by
      refine ⟨xs + 1, hKlim.add_one_lt hxsK, ?_⟩
      filter_upwards [f_mono xs (xs + 1) (lt_add_one _) (hKlim.add_one_lt hxsK),
        eventually_ge_atTop (m + 1)] with n hn hmn
      refine lt_of_le_of_lt (csSup_le' ?_) hn
      rintro y ⟨z, hz, rfl⟩
      refine le_of_lt (f_step xs hxsK n (eta z) (Or.inr ⟨(hCE hz.1).2, ?_⟩))
      rw [hxscof]
      exact hlamm.trans (aleph_le_aleph.2 (Nat.cast_le.2 (by omega)))
    have hp : pick (S0 eta d j) = hex.choose := dif_pos hex
    have h1 : pick (S0 eta d j) < eta j' := (hstep_pick j d hdl).trans_le (hle j j' hlt)
    have h2 := f_mono _ _ h1 (hetaK _ (hJl j' (by assumption)).le)
    rw [hp] at h2
    filter_upwards [hex.choose_spec.2, h2] with n a b
    exact a.trans b

noncomputable def proj (S : ℕ → Set Ordinal.{0}) (x : ℕ → Ordinal.{0}) (n : ℕ) : Ordinal.{0} :=
  sInf {t | t ∈ S n ∧ x n ≤ t}

lemma proj_spec (S : ℕ → Set Ordinal.{0}) (hθ : ∀ n, θ n ∈ S n) (x : ℕ → Ordinal.{0}) (n : ℕ)
    (h : x n ≤ θ n) : proj S x n ∈ S n ∧ x n ≤ proj S x n ∧ proj S x n ≤ θ n :=
  ⟨(csInf_mem (s := {t | t ∈ S n ∧ x n ≤ t}) ⟨θ n, hθ n, h⟩).1,
    (csInf_mem (s := {t | t ∈ S n ∧ x n ≤ t}) ⟨θ n, hθ n, h⟩).2, csInf_le' ⟨hθ n, h⟩⟩

lemma proj_mono (S : ℕ → Set Ordinal.{0}) (hθ : ∀ n, θ n ∈ S n) (x y : ℕ → Ordinal.{0}) (n : ℕ)
    (h : x n ≤ y n) (hy : y n ≤ θ n) : proj S x n ≤ proj S y n := by
  have h1 := proj_spec S hθ y n hy
  exact csInf_le' ⟨h1.1, h.trans h1.2.1⟩

lemma stab (mu : Cardinal.{0}) (hmu : mu.IsRegular) (h0 : ℵ₀ < mu) (hsmall : mu < ℵ_ ω)
    (S : ℕ → Set Ordinal.{0}) (hS : ∀ n, #(S n) < lc mu) (hθ : ∀ n, θ n ∈ S n) :
    ∃ x0 < K, ∀ x < K, ∀ᶠ n in atTop, proj S (f x) n ≤ proj S (f x0) n := by
  have hKlim : Order.IsSuccLimit K := isSuccLimit_ord (aleph0_le_aleph _)
  by_contra hcon
  have h1 : ∀ x0, ∃ x, x0 < K → x < K ∧ ¬ ∀ᶠ n in atTop, proj S (f x) n ≤ proj S (f x0) n := by
    intro x0
    by_cases h : x0 < K
    · by_contra h2
      apply hcon
      refine ⟨x0, h, fun x hx => ?_⟩
      by_contra h3
      exact h2 ⟨x, fun _ => ⟨hx, h3⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose g0 hg0 using h1
  let g : Ordinal.{0} → Ordinal.{0} := fun x => if x < K then g0 x else 0
  have hg : ∀ x < K, g x < K := by
    intro x hx
    simp only [g, if_pos hx]; exact (hg0 x hx).1
  obtain ⟨J, eta, s, hJ, hK, hinc, hsm, hsθ, hfs, hsf⟩ :=
    interleave mu hmu h0 hsmall g hg 0 hKlim.bot_lt
  have hJne : ∃ j, j ∈ J := by
    obtain ⟨j, hj, _⟩ := hJ ∅ (empty_subset _) (by
      rw [mk_emptyCollection]
      have : ℵ₀ < lc mu := by rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_lt.2 h0
      exact aleph0_pos.trans this)
    exact ⟨j, hj⟩
  obtain ⟨jj, hjj⟩ := hJne
  have hcount : ℵ₀ < lc mu := by rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_lt.2 h0
  have hnext : ∀ A : Set Ordinal.{0}, A ⊆ J → A.Countable → ∃ j ∈ J, ∀ a ∈ A, a < j :=
    fun A hA hc => hJ A hA ((le_aleph0_iff_set_countable.2 hc).trans_lt hcount)
  let p : Ordinal.{0} → ℕ → Ordinal.{0} := fun j => proj S (s j)
  have pmono : ∀ j ∈ J, ∀ j' ∈ J, j ≤ j' → ∀ n, p j n ≤ p j' n := fun j hj j' hj' h n =>
    proj_mono S hθ _ _ n (hsm j hj j' hj' h n) (hsθ j' hj' n)
  have hst : ∀ n, ∃ jn ∈ J, ∀ j ∈ J, jn ≤ j → p j n = p jn n := by
    intro n
    let V : Set Ordinal.{0} := (fun j => p j n) '' J
    have hVS : V ⊆ S n := by
      rintro y ⟨j, hj, rfl⟩; exact (proj_spec S hθ _ n (hsθ j hj n)).1
    have hw : ∀ y : V, ∃ j ∈ J, p j n = y.1 := fun y => y.2
    choose w hwJ hwp using hw
    obtain ⟨jn, hjn, hlt⟩ := hJ (range w) (by rintro y ⟨z, rfl⟩; exact hwJ z) (by
      exact mk_range_le.trans_lt ((mk_le_mk_of_subset hVS).trans_lt (hS n)))
    refine ⟨jn, hjn, fun j hj h => le_antisymm ?_ (pmono jn hjn j hj h n)⟩
    have hy : p j n ∈ V := ⟨j, hj, rfl⟩
    have h2 := pmono _ (hwJ ⟨_, hy⟩) jn hjn (hlt _ ⟨_, rfl⟩).le n
    rwa [hwp ⟨_, hy⟩] at h2
  choose jn hjnJ hjn using hst
  obtain ⟨j0, hj0, h00⟩ := hnext (range jn) (by rintro y ⟨n, rfl⟩; exact hjnJ n) (countable_range _)
  obtain ⟨j1, hj1, h01⟩ := hnext {j0} (by simpa using hj0) (countable_singleton _)
  obtain ⟨j2, hj2, h12⟩ := hnext {j1} (by simpa using hj1) (countable_singleton _)
  have l01 : j0 < j1 := h01 j0 rfl
  have l12 : j1 < j2 := h12 j1 rfl
  have hpst : ∀ n, p j2 n = p j0 n := by
    intro n
    have a := (h00 _ ⟨n, rfl⟩).le
    rw [hjn n j2 hj2 (a.trans (l01.trans l12).le), hjn n j0 hj0 a]
  have hx1 := hK j1 hj1
  have hbad : ¬ ∀ᶠ n in atTop, proj S (f (g (eta j1))) n ≤ proj S (f (eta j1)) n := by
    simp only [g, if_pos hx1]; exact (hg0 _ hx1).2
  apply hbad
  have hgx : g (eta j1) < eta j2 := (hinc j1 hj1 j2 hj2 l12).1
  filter_upwards [f_mono _ _ hgx (hK j2 hj2), hsf j0 hj0 j1 hj1 l01] with n a b
  have e1 : proj S (f (g (eta j1))) n ≤ proj S (f (eta j2)) n :=
    proj_mono S hθ _ _ n a.le (f_lt _ (hK j2 hj2) n).le
  have e2 : proj S (f (eta j2)) n ≤ p j2 n :=
    proj_mono S hθ _ _ n (hfs j2 hj2 n) (hsθ j2 hj2 n)
  have e3 : p j0 n ≤ proj S (f (eta j1)) n :=
    proj_mono S hθ _ _ n b.le (f_lt _ (hK j1 hj1) n).le
  exact e1.trans (e2.trans ((hpst n).le.trans e3))

lemma eub : ∃ G : ℕ → Ordinal.{0}, (∀ n, G n ≤ θ n) ∧ (∀ x < K, ∀ᶠ n in atTop, f x n < G n) ∧
    (∀ h : ℕ → Ordinal.{0}, (∀ᶠ n in atTop, h n < G n) →
      ∃ x < K, ∀ᶠ n in atTop, h n < f x n) := by
  have hKlim : Order.IsSuccLimit K := isSuccLimit_ord (aleph0_le_aleph _)
  by_contra hcon
  let H : (ℕ → Ordinal.{0}) → ℕ → Ordinal.{0} := fun G =>
    if h : ∃ h : ℕ → Ordinal.{0}, (∀ᶠ n in atTop, h n < G n) ∧
      ∀ x < K, ¬ ∀ᶠ n in atTop, h n < f x n then h.choose else fun _ => 0
  let X : (ℕ → Set Ordinal.{0}) → Ordinal.{0} := fun S =>
    if h : ∃ x0 < K, ∀ x < K, ∀ᶠ n in atTop, proj S (f x) n ≤ proj S (f x0) n
    then h.choose else 0
  let Sof : (i : Ordinal.{0}) → ((j : Ordinal.{0}) → j < i → ℕ → Ordinal.{0}) → ℕ → Set Ordinal.{0} :=
    fun i prev n => insert (θ n) (range fun j : Iio i => prev j.1 j.2 n)
  let hh : Ordinal.{0} → ℕ → Ordinal.{0} :=
    wellFounded_lt.fix (fun i prev => H (proj (Sof i prev) (f (X (Sof i prev)))))
  let S : Ordinal.{0} → ℕ → Set Ordinal.{0} := fun i n => insert (θ n) ((fun j => hh j n) '' Iio i)
  have hheq : ∀ i, hh i = H (proj (S i) (f (X (S i)))) := by
    intro i
    have h1 : Sof i (fun j _ => hh j) = S i := by
      funext n
      exact congrArg (insert (θ n)) (image_eq_range (fun j => hh j n) (Iio i)).symm
    rw [← h1]
    exact wellFounded_lt.fix_eq (C := fun _ => ℕ → Ordinal.{0}) _ i
  have hθS : ∀ i n, θ n ∈ S i n := fun i n => mem_insert _ _
  set W : Ordinal.{0} := (ℵ_ ((1 : ℕ) : Ordinal)).ord with hW
  have hWlim : Order.IsSuccLimit W := isSuccLimit_ord (aleph0_le_aleph _)
  have h1two : (ℵ_ ((1 : ℕ) : Ordinal) : Cardinal.{0}) < ℵ_ ((2 : ℕ) : Ordinal) :=
    aleph_lt_aleph.2 (Nat.cast_lt.2 (by omega))
  have h01 : (ℵ₀ : Cardinal.{0}) < ℵ_ ((1 : ℕ) : Ordinal) := by simp
  have hSc : ∀ i < W, ∀ n, #(S i n) < lc (ℵ_ ((2 : ℕ) : Ordinal)) := by
    intro i hi n
    have hinf : ℵ₀ ≤ lc (ℵ_ ((1 : ℕ) : Ordinal)) := by
      rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_le.2 h01.le
    refine lt_of_le_of_lt (mk_insert_le.trans (add_le_of_le hinf ?_ (one_le_aleph0.trans hinf)))
      (Cardinal.lift_lt.2 h1two)
    refine mk_image_le.trans ?_
    rw [mkIio]; exact Cardinal.lift_le.2 (lt_ord.1 hi).le
  have hX : ∀ i < W, X (S i) < K ∧
      ∀ x < K, ∀ᶠ n in atTop, proj (S i) (f x) n ≤ proj (S i) (f (X (S i))) n := by
    intro i hi
    have h := stab (ℵ_ ((2 : ℕ) : Ordinal)) (reg 2) (h01.trans h1two) (aln 2) (S i) (hSc i hi) (hθS i)
    have : X (S i) = h.choose := dif_pos h
    rw [this]; exact h.choose_spec
  set xs := sSup ((fun i => X (S i) + 1) '' Iio W) with hxs
  have hxsK : xs < K := by
    apply supK
    · refine mk_image_le.trans ?_
      rw [mkIio_ord]; exact Cardinal.lift_le.2 (aln 1).le
    · rintro y ⟨i, hi, rfl⟩; exact hKlim.add_one_lt (hX i hi).1
  have hXxs : ∀ i < W, X (S i) < xs := by
    intro i hi
    refine (lt_add_one _).trans_le (le_csSup Ordinal.bddAbove_of_small ⟨i, hi, rfl⟩)
  have hfxs : ∀ n, f xs n ≤ θ n := fun n => (f_lt xs hxsK n).le
  have hv : ∀ n, ∃ i < W, ∀ j, i ≤ j → j < W → proj (S j) (f xs) n = proj (S i) (f xs) n := by
    intro n
    let V : Set Ordinal.{0} := (fun i => proj (S i) (f xs) n) '' Iio W
    have hVne : V.Nonempty := ⟨_, 0, hWlim.bot_lt, rfl⟩
    obtain ⟨i, hi, hiv⟩ := csInf_mem hVne
    have hanti : ∀ a b, a ≤ b → proj (S b) (f xs) n ≤ proj (S a) (f xs) n := by
      intro a b hab
      have h1 := proj_spec (S a) (hθS a) (f xs) n (hfxs n)
      refine csInf_le' ⟨?_, h1.2.1⟩
      exact insert_subset_insert (image_mono (Iio_subset_Iio hab)) h1.1
    exact ⟨i, hi, fun j hij hj => le_antisymm (hanti i j hij) (hiv.le.trans (csInf_le' ⟨j, hj, rfl⟩))⟩
  choose iv hivW hiv using hv
  set i := sSup (range iv) with hi
  have hiW : i < W := by
    apply supReg _ (reg 1)
    · have := mk_range_le_lift (f := iv)
      simp only [mk_nat, lift_aleph0, Cardinal.lift_uzero] at this
      refine this.trans_lt ?_
      rw [← lift_aleph0.{1, 0}]
      exact Cardinal.lift_lt.2 h01
    · rintro y ⟨n, rfl⟩; exact hivW n
  have hivi : ∀ n, iv n ≤ i := fun n => le_csSup Ordinal.bddAbove_of_small ⟨n, rfl⟩
  have hi1 : i + 1 < W := hWlim.add_one_lt hiW
  set G := proj (S i) (f (X (S i))) with hG
  have hGθ : ∀ n, G n ≤ θ n := fun n =>
    (proj_spec (S i) (hθS i) _ n (f_lt _ (hX i hiW).1 n).le).2.2
  have hGub : ∀ x < K, ∀ᶠ n in atTop, f x n < G n := by
    intro x hx
    have hx1 := hKlim.add_one_lt hx
    filter_upwards [f_mono x (x + 1) (lt_add_one _) hx1, (hX i hiW).2 (x + 1) hx1] with n a b
    exact a.trans_le ((proj_spec (S i) (hθS i) _ n (f_lt _ hx1 n).le).2.1.trans b)
  have hex : ∃ h : ℕ → Ordinal.{0}, (∀ᶠ n in atTop, h n < G n) ∧
      ∀ x < K, ¬ ∀ᶠ n in atTop, h n < f x n := by
    by_contra h
    apply hcon
    refine ⟨G, hGθ, hGub, fun k hk => ?_⟩
    by_contra h'
    exact h ⟨k, hk, fun x hx h'' => h' ⟨x, hx, h''⟩⟩
  have hhi : hh i = hex.choose := by
    rw [hheq i]; exact dif_pos hex
  have hmemS : ∀ n, hex.choose n ∈ S (i + 1) n := fun n =>
    mem_insert_of_mem _ ⟨i, lt_add_one i, congrFun hhi n⟩
  have hfreq : ∃ᶠ n in atTop, f xs n ≤ hex.choose n := by
    have := hex.choose_spec.2 xs hxsK
    rw [not_eventually] at this
    exact this.mono fun n hn => not_lt.1 hn
  have hev : ∀ᶠ n in atTop, proj (S i) (f xs) n = G n := by
    filter_upwards [(hX i hiW).2 xs hxsK, f_mono _ _ (hXxs i hiW) hxsK] with n a b
    exact le_antisymm a (proj_mono (S i) (hθS i) _ _ n b.le (hfxs n))
  obtain ⟨n, h1, h2, h3⟩ := (hfreq.and_eventually (hex.choose_spec.1.and hev)).exists
  have e1 : proj (S (i + 1)) (f xs) n ≤ hex.choose n := csInf_le' ⟨hmemS n, h1⟩
  have e2 : proj (S (i + 1)) (f xs) n = proj (S i) (f xs) n := by
    rw [hiv n (i + 1) ((hivi n).trans (lt_add_one i).le) hi1, hiv n i (hivi n) hiW]
  rw [e2, h3] at e1
  exact absurd h2 (not_lt.2 e1)

lemma cof_large (G : ℕ → Ordinal.{0}) (hGθ : ∀ n, G n ≤ θ n)
    (hub : ∀ x < K, ∀ᶠ n in atTop, f x n < G n)
    (hex : ∀ h : ℕ → Ordinal.{0}, (∀ᶠ n in atTop, h n < G n) → ∃ x < K, ∀ᶠ n in atTop, h n < f x n)
    (k : ℕ) : ∀ᶠ n in atTop, ℵ_ (k : Ordinal) < (G n).cof := by
  have hKlim : Order.IsSuccLimit K := isSuccLimit_ord (aleph0_le_aleph _)
  by_contra hcon
  rw [not_eventually] at hcon
  have hc : ∀ n, ∃ C : Set Ordinal.{0}, #C ≤ lc (ℵ_ (k : Ordinal)) ∧ C ⊆ Iio (G n) ∧
      ((G n).cof ≤ ℵ_ (k : Ordinal) → ∀ a < G n, ∃ c ∈ C, a ≤ c) := by
    intro n
    by_cases h : (G n).cof ≤ ℵ_ (k : Ordinal)
    · obtain ⟨t, ht, ht'⟩ := Order.exists_cof_eq (Iio (G n))
      refine ⟨Subtype.val '' t, ?_, ?_, fun _ a ha => ?_⟩
      · refine mk_image_le.trans ?_
        rw [ht', Ordinal.cof_Iio, ← Ordinal.lift_cof]
        exact Cardinal.lift_le.2 h
      · rintro x ⟨y, _, rfl⟩; exact y.2
      · obtain ⟨y, hy, hay⟩ := ht ⟨a, ha⟩
        exact ⟨y.1, ⟨y, hy, rfl⟩, hay⟩
    · exact ⟨∅, by simp, empty_subset _, fun h' => (h h').elim⟩
  choose C hCc hCs hCcof using hc
  set S : ℕ → Set Ordinal.{0} := fun n => insert (θ n) (C n) with hS
  have hθS : ∀ n, θ n ∈ S n := fun n => mem_insert _ _
  have hk1 : (ℵ_ (k : Ordinal) : Cardinal.{0}) < ℵ_ ((k + 1 : ℕ) : Ordinal) :=
    aleph_lt_aleph.2 (Nat.cast_lt.2 (by omega))
  have h0k : ℵ₀ < (ℵ_ ((k + 1 : ℕ) : Ordinal) : Cardinal.{0}) :=
    (aleph0_le_aleph _).trans_lt hk1
  have hSc : ∀ n, #(S n) < lc (ℵ_ ((k + 1 : ℕ) : Ordinal)) := by
    intro n
    have hinf : ℵ₀ ≤ lc (ℵ_ (k : Ordinal)) := by
      rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_le.2 (aleph0_le_aleph _)
    exact lt_of_le_of_lt (mk_insert_le.trans (add_le_of_le hinf (hCc n) (one_le_aleph0.trans hinf)))
      (Cardinal.lift_lt.2 hk1)
  obtain ⟨x0, hx0, hst⟩ := stab _ (reg (k + 1)) h0k (aln _) S hSc hθS
  set p := proj S (f x0) with hp
  have hGpos : ∀ᶠ n in atTop, 0 < G n := by
    filter_upwards [hub 0 hKlim.bot_lt] with n hn
    exact lt_of_le_of_lt _root_.zero_le hn
  set h : ℕ → Ordinal.{0} := fun n => if p n < G n then p n else 0 with hh
  have hhG : ∀ᶠ n in atTop, h n < G n := by
    filter_upwards [hGpos] with n hn
    simp only [hh]
    split
    next h' => exact h'
    next => exact hn
  obtain ⟨x, hx, hxf⟩ := hex h hhG
  obtain ⟨n, hn, h1, h2, h3⟩ :=
    (hcon.and_eventually (hxf.and ((hst x hx).and (hub x0 hx0)))).exists
  obtain ⟨c, hc, hle⟩ := hCcof n (not_lt.1 hn) _ h3
  have hpG : p n < G n :=
    lt_of_le_of_lt (csInf_le' ⟨mem_insert_of_mem _ hc, hle⟩) (hCs n hc)
  have hhp : h n = p n := by simp only [hh, if_pos hpG]
  rw [hhp] at h1
  exact absurd h1 (not_lt.2 ((proj_spec S hθS _ n (f_lt x hx n).le).2.1.trans h2))

inductive Lose (P : List Ordinal.{0} → Prop) : List Ordinal.{0} → Type 1
  | stop (u : List Ordinal.{0}) (h : ¬ P u) : Lose P u
  | step (u : List Ordinal.{0}) (a : Ordinal.{0}) (ha : a < K)
      (next : ∀ b, a < b → b < K → Lose P (b :: u)) : Lose P u

inductive Child (P : List Ordinal.{0} → Prop) : (Σ u, Lose P u) → (Σ u, Lose P u) → Prop
  | mk (u : List Ordinal.{0}) (a : Ordinal.{0}) (ha : a < K)
      (next : ∀ b, a < b → b < K → Lose P (b :: u)) (b : Ordinal.{0}) (h1 : a < b) (h2 : b < K) :
      Child P ⟨b :: u, next b h1 h2⟩ ⟨u, Lose.step u a ha next⟩

lemma child_acc (P : List Ordinal.{0} → Prop) (u : List Ordinal.{0}) (D : Lose P u) :
    Acc (Child P) ⟨u, D⟩ := by
  induction D with
  | stop u h =>
    constructor
    intro y hy
    cases hy
  | step u a ha next ih =>
    constructor
    intro y hy
    cases hy with
    | mk _ _ _ _ b h1 h2 => exact ih b h1 h2

def Win (P : List Ordinal.{0} → Prop) (t : List Ordinal.{0}) : Prop :=
  ∃ W : Set (List Ordinal.{0}), t ∈ W ∧ ∀ u ∈ W, P u ∧ ∀ a < K, ∃ b, a < b ∧ b < K ∧ b :: u ∈ W

lemma extend (P : List Ordinal.{0} → Prop) (Q : Ordinal.{0} → List Ordinal.{0} → Prop)
    (t : List Ordinal.{0}) (top : Ordinal.{0}) (htop : top < K)
    (hmono : ∀ r u b, Q r (b :: u) → Q r u)
    (hbound : ∀ u : ℕ → List Ordinal.{0}, (∀ k, ∃ b, u (k + 1) = b :: u k) →
      ∃ r < top, ∀ k, Q r (u k))
    (hwin : Win P t) : ∃ r < top, Win (fun u => P u ∧ Q r u) t := by
  obtain ⟨W, htW, hW⟩ := hwin
  by_contra hcon
  have hD : ∀ r : Iio top, Nonempty (Lose (fun u => P u ∧ Q r.1 u) t) := by
    intro r
    by_contra hn
    apply hcon
    refine ⟨r.1, r.2, {u | ¬ Nonempty (Lose (fun u => P u ∧ Q r.1 u) u)}, hn, fun u hu => ?_⟩
    have hPQ : P u ∧ Q r.1 u := by
      by_contra h
      exact hu ⟨Lose.stop u h⟩
    refine ⟨hPQ, fun a ha => ?_⟩
    by_contra h
    apply hu
    have h' : ∀ b, a < b → b < K → Nonempty (Lose (fun u => P u ∧ Q r.1 u) (b :: u)) := by
      intro b h1 h2
      by_contra h3
      exact h ⟨b, h1, h2, h3⟩
    exact ⟨Lose.step u a ha fun b h1 h2 => Classical.choice (h' b h1 h2)⟩
  let St := Σ' (u : List Ordinal.{0}) (_ : u ∈ W), ∀ r : Iio top, Lose (fun u => P u ∧ Q r.1 u) u
  have hstep : ∀ s : St, ∃ s' : St, ∃ b, s'.1 = b :: s.1 ∧
      ∀ r : Iio top, P s.1 ∧ Q r.1 s.1 →
        Child (fun u => P u ∧ Q r.1 u) ⟨s'.1, s'.2.2 r⟩ ⟨s.1, s.2.2 r⟩ := by
    rintro ⟨u, hu, D⟩
    have hA : ∀ r : Iio top, ∃ a < K, ∀ b, a < b → b < K → P u ∧ Q r.1 u →
        ∃ D' : Lose (fun u => P u ∧ Q r.1 u) (b :: u),
          Child (fun u => P u ∧ Q r.1 u) ⟨b :: u, D'⟩ ⟨u, D r⟩ := by
      intro r
      generalize D r = E
      cases E with
      | stop _ h =>
        exact ⟨0, (isSuccLimit_ord (aleph0_le_aleph _)).bot_lt, fun b _ _ h' => (h h').elim⟩
      | step _ a ha next =>
        exact ⟨a, ha, fun b h1 h2 _ => ⟨next b h1 h2, Child.mk u a ha next b h1 h2⟩⟩
    choose A hAK hA using hA
    have hsup : sSup (range A) < K := by
      apply supK
      · have h1 : #(range A) ≤ #(Iio top) := mk_range_le
        exact h1.trans (mk_le_of_lt_K htop)
      · rintro y ⟨r, rfl⟩; exact hAK r
    obtain ⟨b, hab, hbK, hbW⟩ := (hW u hu).2 _ hsup
    have hlt : ∀ r, A r < b := fun r => lt_of_le_of_lt (le_csSup (Ordinal.bddAbove_of_small (s := range A)) (mem_range_self r)) hab
    have hD' : ∀ r : Iio top, ∃ D' : Lose (fun u => P u ∧ Q r.1 u) (b :: u),
        P u ∧ Q r.1 u → Child (fun u => P u ∧ Q r.1 u) ⟨b :: u, D'⟩ ⟨u, D r⟩ := by
      intro r
      by_cases h : P u ∧ Q r.1 u
      · obtain ⟨D', hD'⟩ := hA r b (hlt r) hbK h
        exact ⟨D', fun _ => hD'⟩
      · have : ¬ (P (b :: u) ∧ Q r.1 (b :: u)) := fun h' => h ⟨(hW u hu).1, hmono _ _ _ h'.2⟩
        exact ⟨Lose.stop _ this, fun h' => (h h').elim⟩
    choose D' hD' using hD'
    exact ⟨⟨b :: u, hbW, D'⟩, b, rfl, hD'⟩
  choose nx bb hnx hch using hstep
  have hD0 : ∀ r : Iio top, Lose (fun u => P u ∧ Q r.1 u) t := fun r => Classical.choice (hD r)
  let sq : ℕ → St := fun k => Nat.rec (motive := fun _ => St) ⟨t, htW, hD0⟩ (fun _ s => nx s) k
  have sqs : ∀ k, sq (k + 1) = nx (sq k) := fun k => rfl
  obtain ⟨r, hr, hQ⟩ := hbound (fun k => (sq k).1) (fun k => ⟨bb (sq k), hnx (sq k)⟩)
  set r' : Iio top := ⟨r, hr⟩ with hr'
  have hchain : ∀ x, Acc (Child (fun u => P u ∧ Q r'.1 u)) x →
      ∀ k, x = ⟨(sq k).1, (sq k).2.2 r'⟩ → False := by
    intro x hx
    induction hx with
    | intro x _ ih =>
      intro k hk
      refine ih ⟨(sq (k + 1)).1, (sq (k + 1)).2.2 r'⟩ ?_ (k + 1) rfl
      rw [hk, sqs]
      exact hch (sq k) r' ⟨(hW _ (sq k).2.1).1, hQ k⟩
  exact hchain _ (child_acc _ _ _) 0 rfl

lemma not_reflect : ¬ Refl := by
  intro hrefl
  obtain ⟨G, hGθ, hub, hex⟩ := eub
  have hcof := cof_large G hGθ hub hex
  have hKlim : Order.IsSuccLimit K := isSuccLimit_ord (aleph0_le_aleph _)
  have hcof0 : ∀ᶠ n in atTop, ℵ₀ < (G n).cof := by
    filter_upwards [hcof 0] with n hn
    simpa using hn
  have h0om : ℵ₀ < (ℵ_ ω : Cardinal.{0}) := by
    simpa using aleph_lt_aleph.2 omega0_pos
  have h0K : Order.succ ℵ₀ < (ℵ_ (ω + 1) : Cardinal.{0}) :=
    (Order.succ_le_of_lt h0om).trans_lt alK
  obtain ⟨Cg, hCgc, hguess⟩ := guessing (ℵ_ (ω + 1)) ℵ₀ regK isRegular_aleph0 h0K
  have hcountlt : ∀ (s : Set Ordinal.{0}) (n : ℕ), ℵ₀ < (G n).cof → s.Countable →
      (∀ a ∈ s, a < G n) → sSup s < G n := by
    intro s n hn hs h
    refine supLt _ s ((le_aleph0_iff_set_countable.2 hs).trans_lt ?_) h
    rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_lt.2 hn
  have hCgcount : ∀ d, (Cg d).Countable := by
    intro d
    rw [← le_aleph0_iff_set_countable]
    simpa using hCgc d
  let F : Ordinal.{0} → ℕ → Ordinal.{0} := fun d n =>
    sSup ((fun a => if f a n < G n then f a n else 0) '' Cg d)
  have hFlt : ∀ d n, ℵ₀ < (G n).cof → F d n < G n := by
    intro d n hn
    refine hcountlt _ n hn ((hCgcount d).image _) ?_
    rintro y ⟨a, _, rfl⟩
    show (if f a n < G n then f a n else 0) < G n
    split
    next h => exact h
    next =>
      refine lt_of_le_of_ne _root_.zero_le fun h => ?_
      rw [← h] at hn
      simp at hn
  let S : Set (Set Ordinal.{0}) := {x | x.Countable ∧ x ⊆ Iio K ∧
    ∃ᶠ n in atTop, ∀ a ∈ x, a < G n → a ≤ F (sSup x) n}
  have hstat : IsStationaryIn (Iio K) S := by
    intro Cl hCl
    obtain ⟨hC1, hC2, hC3⟩ := hCl
    let pk : Set Ordinal.{0} → Set Ordinal.{0} := fun y =>
      if h : ∃ c ∈ Cl, y ⊆ c then h.choose else ∅
    have hpk : ∀ y : Set Ordinal.{0}, y.Countable → y ⊆ Iio K → pk y ∈ Cl ∧ y ⊆ pk y := by
      intro y h1 h2
      have h := hC2 y h1 h2
      simp only [pk, dif_pos h]
      exact h.choose_spec
    let c : List Ordinal.{0} → Set Ordinal.{0} := fun t =>
      List.rec (motive := fun _ => Set Ordinal.{0}) (pk ∅)
        (fun b _ p => pk (p ∪ ({b} ∩ Iio K))) t
    have ccons : ∀ b t, c (b :: t) = pk (c t ∪ ({b} ∩ Iio K)) := fun _ _ => rfl
    have hcC : ∀ t, c t ∈ Cl := by
      intro t
      induction t with
      | nil => exact (hpk ∅ countable_empty (empty_subset _)).1
      | cons b t ih =>
        rw [ccons]
        exact (hpk _ ((hC1 _ ih).1.union ((countable_singleton b).mono inter_subset_left))
          (union_subset (hC1 _ ih).2 inter_subset_right)).1
    have hcsub : ∀ b t, c t ∪ ({b} ∩ Iio K) ⊆ c (b :: t) := by
      intro b t
      rw [ccons]
      exact (hpk _ ((hC1 _ (hcC t)).1.union ((countable_singleton b).mono inter_subset_left))
        (union_subset (hC1 _ (hcC t)).2 inter_subset_right)).2
    have hcstep : ∀ b t, c t ⊆ c (b :: t) := fun b t => subset_union_left.trans (hcsub b t)
    let PR : List (ℕ × Ordinal.{0}) → List Ordinal.{0} → Prop := fun R u =>
      ∀ q ∈ R, ∀ a ∈ c u, a < G q.1 → a ≤ q.2
    have hPRcons : ∀ (m : ℕ) (r : Ordinal.{0}) R, PR ((m, r) :: R) =
        fun u => PR R u ∧ ∀ a ∈ c u, a < G m → a ≤ r := by
      intro m r R
      funext u
      simp only [PR, List.forall_mem_cons]
      exact propext and_comm
    have hext : ∀ R t m, ℵ₀ < (G m).cof → Win (PR R) t →
        ∃ r < G m, Win (PR ((m, r) :: R)) t := by
      intro R t m hm hw
      have htop : G m < K := (hGθ m).trans_lt ((θL m).trans LK)
      obtain ⟨r, hr, hw'⟩ := extend (PR R) (fun r u => ∀ a ∈ c u, a < G m → a ≤ r) t (G m) htop
        (fun r u b h a ha hag => h a (hcstep b u ha) hag) (by
          intro u _
          have hcount : (⋃ k, {a | a ∈ c (u k) ∧ a < G m}).Countable :=
            countable_iUnion fun k => (hC1 _ (hcC (u k))).1.mono fun a ha => ha.1
          refine ⟨sSup (⋃ k, {a | a ∈ c (u k) ∧ a < G m}), ?_, ?_⟩
          · refine hcountlt _ m hm hcount fun a ha => ?_
            obtain ⟨k, hk⟩ := mem_iUnion.1 ha
            exact hk.2
          · intro k a ha hag
            refine le_csSup (bdd (b := G m) ?_) (mem_iUnion.2 ⟨k, ha, hag⟩)
            intro y hy
            obtain ⟨k', hk'⟩ := mem_iUnion.1 hy
            exact hk'.2.le) hw
      exact ⟨r, hr, by rw [hPRcons]; exact hw'⟩
    let hf : List Ordinal.{0} → List (ℕ × Ordinal.{0}) → ℕ → Ordinal.{0} := fun t R m =>
      sInf {r | r < G m ∧ Win (PR ((m, r) :: R)) t}
    have hfG : ∀ t R, ∀ᶠ m in atTop, hf t R m < G m := by
      intro t R
      filter_upwards [hub 0 hKlim.bot_lt] with m hm
      by_cases h : {r | r < G m ∧ Win (PR ((m, r) :: R)) t}.Nonempty
      · exact (csInf_mem h).1
      · rw [not_nonempty_iff_eq_empty] at h
        simp only [hf, h, Ordinal.sInf_empty]
        exact lt_of_le_of_lt bot_le hm
    let dx : List Ordinal.{0} → List (ℕ × Ordinal.{0}) → Ordinal.{0} := fun t R =>
      if h : ∃ x < K, ∀ᶠ m in atTop, hf t R m < f x m then h.choose else 0
    have hdx : ∀ t R, dx t R < K ∧ ∀ᶠ m in atTop, hf t R m < f (dx t R) m := by
      intro t R
      have h := hex _ (hfG t R)
      simp only [dx, dif_pos h]
      exact h.choose_spec
    let nb : List Ordinal.{0} → List (ℕ × Ordinal.{0}) → Ordinal.{0} → Ordinal.{0} := fun t R a =>
      if h : ∃ b, a < b ∧ b < K ∧ Win (PR R) (b :: t) then h.choose else 0
    have hnbK : ∀ t R a, nb t R a < K := by
      intro t R a
      simp only [nb]
      split
      next h => exact h.choose_spec.2.1
      next => exact hKlim.bot_lt
    have hcK : ∀ t, sSup (c t) < K := by
      intro t
      refine supK _ ?_ (hC1 _ (hcC t)).2
      refine (le_aleph0_iff_set_countable.2 (hC1 _ (hcC t)).1).trans ?_
      rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_le.2 h0om.le
    let val : List Ordinal.{0} → List (ℕ × Ordinal.{0}) → Ordinal.{0} → Ordinal.{0} := fun t R a =>
      max (dx t R) (max (nb t R a) (sSup (c t)))
    let Hf : Ordinal.{0} → Ordinal.{0} := fun a =>
      sSup (range fun p : List (Iio (a + 1)) × List (ℕ × Iio L) × Iio (a + 1) =>
        val (p.1.map Subtype.val) (p.2.1.map fun q => (q.1, q.2.1)) p.2.2.1 + 1)
    have hinf : ℵ₀ ≤ lc (ℵ_ ω) := by
      rw [← lift_aleph0.{1, 0}]; exact Cardinal.lift_le.2 h0om.le
    have hHf : ∀ a < K, Hf a < K := by
      intro a ha
      have ha1 := hKlim.add_one_lt ha
      apply supK
      · refine mk_range_le.trans ?_
        have h1 : #(List (Iio (a + 1))) ≤ lc (ℵ_ ω) :=
          (mk_list_le_max _).trans (max_le hinf (mk_le_of_lt_K ha1))
        have h2 : #(List (ℕ × Iio L)) ≤ lc (ℵ_ ω) := by
          refine (mk_list_le_max _).trans (max_le hinf ?_)
          rw [mk_prod, mk_nat, Cardinal.lift_aleph0, Cardinal.lift_uzero, mkIio_ord]
          exact mul_le_of_le hinf hinf le_rfl
        rw [mk_prod, mk_prod]
        simp only [Cardinal.lift_id]
        exact mul_le_of_le hinf h1 (mul_le_of_le hinf h2 (mk_le_of_lt_K ha1))
      · rintro y ⟨p, rfl⟩
        exact hKlim.add_one_lt (max_lt (hdx _ _).1 (max_lt (hnbK _ _ _) (hcK _)))
    have hCclub := closure_club (ℵ_ (ω + 1)) regK (h0om.trans alK) Hf hHf
    obtain ⟨d, hdK, hdcof, hCE, hCd, hCcof⟩ := hguess _ hCclub
    have hbnd : ∀ e ∈ Cg d, ∀ (t : List Ordinal.{0}) (R : List (ℕ × Ordinal.{0})) (a : Ordinal.{0}),
        (∀ b ∈ t, b < e) → (∀ q ∈ R, q.2 < L) → a < e → val t R a < e := by
      intro e he t R a ht hR ha
      obtain ⟨heK, hecl⟩ := hCE he
      have hm : ∀ l : List Ordinal.{0}, (∀ b ∈ l, b < e) → l.foldr max a < e := by
        intro l
        induction l with
        | nil => intro _; exact ha
        | cons x l ih =>
          intro h
          rw [List.forall_mem_cons] at h
          exact max_lt h.1 (ih h.2)
      set z := t.foldr max a with hz
      have hzmem : ∀ l : List Ordinal.{0}, a ≤ l.foldr max a ∧ ∀ b ∈ l, b ≤ l.foldr max a := by
        intro l
        induction l with
        | nil => simp
        | cons x l ih =>
          refine ⟨ih.1.trans (le_max_right _ _), ?_⟩
          rw [List.forall_mem_cons]
          exact ⟨le_max_left _ _, fun b hb => (ih.2 b hb).trans (le_max_right _ _)⟩
      have hzt : ∀ b ∈ t, b < z + 1 := fun b hb => Order.lt_add_one_iff.2 ((hzmem t).2 b hb)
      have haz : a < z + 1 := Order.lt_add_one_iff.2 (hzmem t).1
      have hlt : Hf z < e := hecl z (hm t ht)
      let t' : List (Iio (z + 1)) := t.pmap (fun b h => ⟨b, h⟩) hzt
      let R' : List (ℕ × Iio L) := R.pmap (fun q h => (q.1, ⟨q.2, h⟩)) hR
      have e1' : ∀ (l : List Ordinal.{0}) (H : ∀ b ∈ l, b < z + 1),
          (l.pmap (fun b h => (⟨b, h⟩ : Iio (z + 1))) H).map Subtype.val = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons y l ih => intro H; exact congrArg (y :: ·) (ih fun b hb => H b (List.mem_cons_of_mem _ hb))
      have e2' : ∀ (l : List (ℕ × Ordinal.{0})) (H : ∀ q ∈ l, q.2 < L),
          (l.pmap (fun q h => ((q.1, ⟨q.2, h⟩) : ℕ × Iio L)) H).map (fun q => (q.1, q.2.1)) = l := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons y l ih => intro H; exact congrArg (y :: ·) (ih fun b hb => H b (List.mem_cons_of_mem _ hb))
      have e1 : t'.map Subtype.val = t := e1' t hzt
      have e2 : R'.map (fun q => (q.1, q.2.1)) = R := e2' R hR
      refine lt_trans ?_ hlt
      refine (lt_add_one _).trans_le (le_csSup Ordinal.bddAbove_of_small ⟨(t', R', ⟨a, haz⟩), ?_⟩)
      show val (t'.map Subtype.val) (R'.map fun q => (q.1, q.2.1)) a + 1 = _
      rw [e1, e2]
    have hdlim : Order.IsSuccLimit d :=
      one_lt_cof_iff.1 (by rw [hdcof]; exact one_lt_aleph0)
    have hCne : (Cg d).Nonempty := by
      obtain ⟨x, hx, _⟩ := hCcof 0 hdlim.bot_lt
      exact ⟨x, hx⟩
    obtain ⟨z, hz⟩ := (hCgcount d).exists_eq_range hCne
    have hzC : ∀ k, z k ∈ Cg d := fun k => by rw [hz]; exact ⟨k, rfl⟩
    have hup : ∀ a ∈ Cg d, ∀ b ∈ Cg d, ∃ e ∈ Cg d, a < e ∧ b < e := by
      intro a ha b hb
      obtain ⟨e, he, h⟩ := hCcof (max a b) (max_lt (hCd ha) (hCd hb))
      exact ⟨e, he, (le_max_left _ _).trans_lt h, (le_max_right _ _).trans_lt h⟩
    have hnx : ∀ (k : ℕ) (a : Cg d), ∃ e : Cg d, a.1 < e.1 ∧ z k < e.1 := by
      intro k a
      obtain ⟨e, he, h1, h2⟩ := hup a.1 a.2 (z k) (hzC k)
      exact ⟨⟨e, he⟩, h1, h2⟩
    choose nx hnx1 hnx2 using hnx
    let al : ℕ → Cg d := fun k => Nat.rec (motive := fun _ => Cg d) ⟨z 0, hzC 0⟩ (fun k p => nx k p) k
    have als : ∀ k, al (k + 1) = nx k (al k) := fun _ => rfl
    have alm : ∀ k, (al k).1 < (al (k + 1)).1 := fun k => by rw [als]; exact hnx1 _ _
    have alK' : ∀ k, (al k).1 < K := fun k => (hCd (al k).2).trans hdK
    let Inv : ℕ → List Ordinal.{0} × List (ℕ × Ordinal.{0}) → Prop := fun k p =>
      Win (PR p.2) p.1 ∧ (∀ b ∈ p.1, b < (al (k + 1)).1) ∧ (∀ q ∈ p.2, q.2 < L)
    have hstep : ∀ (k : ℕ) (p : {p // Inv k p}), ∃ p' : {p // Inv (k + 1) p},
        ∃ (m : ℕ) (r b : Ordinal.{0}), p'.1.2 = (m, r) :: p.1.2 ∧ p'.1.1 = b :: p.1.1 ∧ k ≤ m ∧
          r < F d m ∧ (al (k + 1)).1 < b ∧ b < K := by
      rintro k ⟨⟨t, R⟩, hw, ht, hR⟩
      set a := (al (k + 1)).1 with ha
      have haC : a ∈ Cg d := (al (k + 1)).2
      have haK : a < K := (hCd haC).trans hdK
      have h2 : a < (al (k + 2)).1 := alm (k + 1)
      have haL : (0 : Ordinal) < a := lt_of_le_of_lt _root_.zero_le (alm k)
      have hdxa : dx t R < a :=
        lt_of_le_of_lt (le_max_left _ _) (hbnd a haC t R 0 ht hR haL)
      have hev : ∀ᶠ m in atTop, k ≤ m ∧ ℵ₀ < (G m).cof ∧ hf t R m < f (dx t R) m ∧
          f (dx t R) m < f a m ∧ f a m < G m := by
        filter_upwards [eventually_ge_atTop k, hcof0, (hdx t R).2, f_mono _ _ hdxa haK,
          hub a haK] with m c1 c2 c3 c4 c5
        exact ⟨c1, c2, c3, c4, c5⟩
      obtain ⟨m, hkm, hmc, c3, c4, c5⟩ := hev.exists
      have hne : {r | r < G m ∧ Win (PR ((m, r) :: R)) t}.Nonempty := hext R t m hmc hw
      obtain ⟨hrG, hrw⟩ := csInf_mem hne
      set r := hf t R m with hr
      have hrG' : r < G m := hrG
      have hrw' : Win (PR ((m, r) :: R)) t := hrw
      have hrL : r < L := hrG'.trans_le ((hGθ m).trans (θL m).le)
      have hR' : ∀ q ∈ (m, r) :: R, q.2 < L := by
        rw [List.forall_mem_cons]; exact ⟨hrL, hR⟩
      have hbex : ∃ b, a < b ∧ b < K ∧ Win (PR ((m, r) :: R)) (b :: t) := by
        obtain ⟨W, htW, hW⟩ := hrw'
        obtain ⟨b, h1, h3, h4⟩ := (hW t htW).2 a haK
        exact ⟨b, h1, h3, W, h4, hW⟩
      have hnbs : nb t ((m, r) :: R) a = hbex.choose := dif_pos hbex
      obtain ⟨b1, b2, b3⟩ := hbex.choose_spec
      set b := hbex.choose with hb
      have ht2 : ∀ x ∈ t, x < (al (k + 2)).1 := fun x hx => (ht x hx).trans h2
      have hbb : b < (al (k + 2)).1 := by
        rw [← hnbs]
        exact lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _))
          (hbnd _ (al (k + 2)).2 t ((m, r) :: R) a ht2 hR' h2)
      refine ⟨⟨(b :: t, (m, r) :: R), b3, ?_, hR'⟩, m, r, b, rfl, rfl, hkm, ?_, b1, b2⟩
      · rw [List.forall_mem_cons]; exact ⟨hbb, ht2⟩
      · refine (c3.trans c4).trans_le (le_csSup (bdd (b := G m) ?_) ⟨a, haC, if_pos c5⟩)
        rintro y ⟨x, _, rfl⟩
        show (if f x m < G m then f x m else 0) ≤ G m
        split
        next h => exact h.le
        next => exact _root_.zero_le
    choose sn mm rr bb hs2 hs1 hkm hrF hab hbK using hstep
    have h0inv : Inv 0 ([], []) := by
      refine ⟨⟨univ, mem_univ _, fun u _ => ⟨fun q hq => by simp at hq, fun a ha =>
        ⟨a + 1, lt_add_one a, hKlim.add_one_lt ha, mem_univ _⟩⟩⟩, by simp, by simp⟩
    let sq : (k : ℕ) → {p // Inv k p} := fun k =>
      Nat.rec (motive := fun k => {p // Inv k p}) ⟨([], []), h0inv⟩ (fun k p => sn k p) k
    have sqs : ∀ k, sq (k + 1) = sn k (sq k) := fun _ => rfl
    let T : ℕ → List Ordinal.{0} := fun k => (sq k).1.1
    have Ts : ∀ k, T (k + 1) = bb k (sq k) :: T k := fun k => hs1 k (sq k)
    have cm : Monotone (fun k => c (T k)) := monotone_nat_of_le_succ fun k => by
      show c (T k) ⊆ c (T (k + 1))
      rw [Ts]; exact hcstep _ _
    have Rm : ∀ k j, k ≤ j → ∀ q ∈ (sq k).1.2, q ∈ (sq j).1.2 := by
      intro k j h
      induction j, h using Nat.le_induction with
      | base => exact fun q hq => hq
      | succ j _ ih =>
        intro q hq
        rw [sqs, hs2]
        exact List.mem_cons_of_mem _ (ih q hq)
    set x := ⋃ k, c (T k) with hx
    have hxCl : x ∈ Cl := hC3 _ cm fun k => hcC _
    have hxc := hC1 _ hxCl
    have hxd : ∀ a ∈ x, a < d := by
      intro a ha
      obtain ⟨k, hk⟩ := mem_iUnion.1 ha
      have hinv := (sq k).2
      have h1 : sSup (c (T k)) < (al (k + 1)).1 := by
        refine lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _))
          (hbnd _ (al (k + 1)).2 (T k) (sq k).1.2 0 hinv.2.1 hinv.2.2 ?_)
        exact lt_of_le_of_lt _root_.zero_le (alm k)
      exact (le_csSup (bdd (b := K) fun y hy => le_of_lt ((hC1 _ (hcC (T k))).2 hy)) hk).trans_lt
        (h1.trans (hCd (al (k + 1)).2))
    have hsupx : sSup x = d := by
      apply le_antisymm (csSup_le' fun a ha => (hxd a ha).le)
      by_contra hcon
      rw [not_le] at hcon
      have hal : ∀ k, z k < (al (k + 1)).1 := fun k => by rw [als]; exact hnx2 _ _
      obtain ⟨y, hy, hlt⟩ := hCcof _ hcon
      rw [hz] at hy
      obtain ⟨k, rfl⟩ := hy
      have hbm : bb (k) (sq k) ∈ x := by
        refine mem_iUnion.2 ⟨k + 1, ?_⟩
        rw [Ts]
        exact hcsub _ _ (Or.inr ⟨rfl, hbK _ _⟩)
      have : bb k (sq k) ≤ sSup x := le_csSup (bdd (b := d) fun a ha => (hxd a ha).le) hbm
      exact absurd (hlt.trans ((hal k).trans (hab k (sq k)))) (not_lt.2 this)
    refine ⟨x, ⟨hxc.1, hxc.2, ?_⟩, hxCl⟩
    rw [frequently_atTop]
    intro k
    refine ⟨mm k (sq k), hkm _ _, fun a ha hag => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 ha
    have hj' : a ∈ c (T (max j (k + 1))) := cm (le_max_left _ _) hj
    obtain ⟨W, hW1, hW2⟩ := (sq (max j (k + 1))).2.1
    have hq : (mm k (sq k), rr k (sq k)) ∈ (sq (k + 1)).1.2 := by
      rw [sqs, hs2]; exact List.mem_cons_self
    have := (hW2 _ hW1).1 _ (Rm _ _ (le_max_right j (k + 1)) _ hq) a hj' hag
    rw [hsupx]
    exact this.trans (hrF _ _).le
  obtain ⟨X, hXK, hLX, hXc, hXst⟩ := hrefl S (fun x hx => ⟨hx.1, hx.2.1⟩) hstat
  have haleph : (ℵ_ ω : Cardinal.{1}) = lc (ℵ_ ω) := by simp [lc]
  have hXK' : sSup X < K :=
    supK _ (hXc.trans haleph).le hXK
  have hd1 : sSup X + 1 < K := hKlim.add_one_lt hXK'
  obtain ⟨A, hA1, hA2, hA3⟩ := cover _ hd1
  let mf : ℕ → ℕ := fun n => Nat.findGreatest (fun m => ℵ_ (m : Ordinal) < (G n).cof) n
  let h : ℕ → Ordinal.{0} := fun n => sSup ((fun d => F d n) '' A (mf n))
  have hgood : ∀ n, ℵ₀ < (G n).cof → h n + 1 < G n := by
    intro n hn
    have hmf : ℵ_ (mf n : Ordinal) < (G n).cof :=
      Nat.findGreatest_spec (P := fun m => ℵ_ (m : Ordinal) < (G n).cof) (Nat.zero_le n)
        (by simpa using hn)
    have h1 : h n < G n := by
      refine supLt _ _ (mk_image_le.trans_lt ((hA1 _).trans_lt (Cardinal.lift_lt.2 hmf))) ?_
      rintro y ⟨d, _, rfl⟩; exact hFlt d n hn
    exact (one_lt_cof_iff.1 (one_lt_aleph0.trans hn)).add_one_lt h1
  let y0 : Set Ordinal.{0} := range fun n => if h n + 1 < G n then h n + 1 else 0
  have hy0L : y0 ⊆ Iio L := by
    rintro y ⟨n, rfl⟩
    show (if h n + 1 < G n then h n + 1 else 0) < L
    split
    next hh => exact hh.trans_le ((hGθ n).trans (θL n).le)
    next => exact (isSuccLimit_ord (aleph0_le_aleph _)).bot_lt
  have hclub : IsClubIn X {y | y.Countable ∧ y ⊆ X ∧ y0 ⊆ y} := by
    refine ⟨fun y hy => ⟨hy.1, hy.2.1⟩, fun y h1 h2 => ?_, fun u _ hu => ?_⟩
    · exact ⟨y ∪ y0, ⟨h1.union (countable_range _), union_subset h2 (hy0L.trans hLX),
        subset_union_right⟩, subset_union_left⟩
    · exact ⟨countable_iUnion fun n => (hu n).1, iUnion_subset fun n => (hu n).2.1,
        (hu 0).2.2.trans (subset_iUnion u 0)⟩
  obtain ⟨y, ⟨hyS, _⟩, _, hyX, hy0⟩ := hXst _ hclub
  have hsy : sSup y < sSup X + 1 := by
    refine Order.lt_add_one_iff.2 (csSup_le' fun a ha => ?_)
    exact le_csSup (bdd (b := K) fun z hz => le_of_lt (hXK hz)) (hyX ha)
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (hA3 _ hsy)
  have hmf : ∀ᶠ n in atTop, m0 ≤ mf n := by
    filter_upwards [hcof m0, eventually_ge_atTop m0] with n hn hmn
    exact Nat.le_findGreatest hmn hn
  obtain ⟨n, hn, h1, h2⟩ := (hyS.2.2.and_eventually (hmf.and hcof0)).exists
  have hg := hgood n h2
  have hmem : h n + 1 ∈ y := hy0 ⟨n, if_pos hg⟩
  have hle := hn _ hmem hg
  have hF : F (sSup y) n ≤ h n :=
    le_csSup (bdd (b := G n) (by rintro z ⟨d, _, rfl⟩; exact (hFlt d n h2).le))
      ⟨sSup y, hm0 _ h1, rfl⟩
  exact absurd (hle.trans hF) (not_le.2 (lt_add_one _))

end

end OMA.Aux315216

theorem OMA.solution : type_of% @OMA.S_mo_315216.main := OMA.Aux315216.not_reflect
