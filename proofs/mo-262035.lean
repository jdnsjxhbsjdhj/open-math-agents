import OMAStatements.S_mo_262035

namespace OMA.P_mo_262035

open Cardinal OMA.S_mo_262035

universe u

section
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {k : Cardinal.{u}}
  (hk : ℵ₀ < k) (hb : ∀ Y : Set A, #Y < k → ∃ b, ∀ y ∈ Y, y < b)

include hb in
/-- A least strict upper bound. -/
lemma exists_sup (Y : Set A) (hY : #Y < k) : ∃ d, (∀ y ∈ Y, y < d) ∧ ∀ c < d, ∃ y ∈ Y, c ≤ y := by
  obtain ⟨d, hd, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := A)) {b | ∀ y ∈ Y, y < b} (hb Y hY)
  refine ⟨d, hd, fun c hc => ?_⟩
  by_contra h
  push Not at h
  exact hmin c h hc

include hk hb

lemma no_top (a : A) : ∃ b, a < b := by
  obtain ⟨b, h⟩ := hb {a} (by simpa using one_lt_aleph0.trans hk)
  exact ⟨b, h a rfl⟩

lemma exists_pt : ∃ _ : A, True := by
  obtain ⟨b, _⟩ := hb ∅ (by simpa using aleph0_pos.trans hk)
  exact ⟨b, trivial⟩

/-- The points closed under a step relation form a closed unbounded set. -/
lemma closure_club {R : A → A → Prop} (hR : ∀ a, ∃ b, R a b) (hmono : ∀ a a' b, a' ≤ a → R a b → R a' b) :
    Club Set.univ {d : A | (∃ a, a < d) ∧ ∀ a < d, ∃ b < d, R a b} := by
  refine ⟨Set.subset_univ _, fun a _ => ?_, fun d _ hd => ⟨hd.1, fun b hb => ?_⟩⟩
  · have hst : ∀ x : A, ∃ y, x < y ∧ ∃ b < y, R x b := by
      intro x
      obtain ⟨b, h1⟩ := hR x
      obtain ⟨y, h2⟩ := no_top hk hb (max x b)
      exact ⟨y, (le_max_left _ _).trans_lt h2, b, (le_max_right _ _).trans_lt h2, h1⟩
    choose st h1 h2 using hst
    let x : ℕ → A := fun n => Nat.rec (st a) (fun _ y => st y) n
    obtain ⟨d, hd, hd2⟩ := exists_sup hb (Set.range x) ((Set.countable_range x).le_aleph0.trans_lt hk)
    have hx : ∀ n, x n < d := fun n => hd _ ⟨n, rfl⟩
    have had : a < d := (h1 a).trans (hx 0)
    refine ⟨d, ⟨⟨a, had⟩, fun b hbd => ?_⟩, had⟩
    obtain ⟨_, ⟨n, rfl⟩, hn⟩ := hd2 b hbd
    obtain ⟨c, h3, h4⟩ := h2 (x n)
    exact ⟨c, h3.trans (hx (n + 1)), hmono _ _ _ hn h4⟩
  · obtain ⟨e, ⟨_, he⟩, h1, h2⟩ := hd.2 b hb
    obtain ⟨c, h3, h4⟩ := he b h1
    exact ⟨c, h3.trans h2, h4⟩

variable {U : Ultrafilter (Set A)} (hU : NormalFine k U)
include hU

lemma ae_nat {p : ℕ → Set A → Prop} (h : ∀ n, ∀ᶠ t in (U : Filter (Set A)), p n t) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ n, p n t := by
  have := hU.complete (ULift.{u} ℕ) (fun n t => p n.down t) (by simpa using hk) (fun n => h n.down)
  exact this.mono fun t ht n => ht ⟨n⟩

/-- Diagonal intersections of sets of measure one have measure one. -/
lemma diag {p : A → Set A → Prop} (h : ∀ a, ∀ᶠ t in (U : Filter (Set A)), p a t) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ a ∈ t, p a t := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  obtain ⟨z, _⟩ := exists_pt hk hb
  have : ∀ t : Set A, ∃ a, (¬ ∀ a ∈ t, p a t) → a ∈ t ∧ ¬ p a t := by
    intro t
    by_cases h : ∀ a ∈ t, p a t
    · exact ⟨z, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨a, h1, h2⟩ := h
      exact ⟨a, fun _ => ⟨h1, h2⟩⟩
  choose f hf using this
  obtain ⟨a, ha⟩ := hU.normal f (hcon.mono fun t ht => (hf t ht).1)
  obtain ⟨t, h1, h2, h3⟩ := (hcon.and (ha.and (h a))).exists
  have := (hf t h1).2
  rw [h2] at this
  exact this h3

lemma ae_nomax : ∀ᶠ t in (U : Filter (Set A)), ∀ a ∈ t, ∃ b ∈ t, a < b :=
  diag hk hb hU fun a => by
    obtain ⟨b, h⟩ := no_top hk hb a
    exact (hU.fine b).mono fun t ht => ⟨b, ht, h⟩

/-- Almost every t has a supremum d; its members are cofinal in d. -/
lemma exists_delta : ∃ δ : Set A → A, ∀ᶠ t in (U : Filter (Set A)),
    (∀ a ∈ t, a < δ t) ∧ ∀ c < δ t, ∃ a ∈ t, c < a := by
  obtain ⟨z, _⟩ := exists_pt hk hb
  have : ∀ t : Set A, ∃ d, #t < k → (∀ a ∈ t, a < d) ∧ ∀ c < d, ∃ a ∈ t, c ≤ a := by
    intro t
    by_cases h : #t < k
    · obtain ⟨d, hd⟩ := exists_sup hb t h
      exact ⟨d, fun _ => hd⟩
    · exact ⟨z, fun h' => absurd h' h⟩
  choose δ hδ using this
  refine ⟨δ, ?_⟩
  filter_upwards [hU.small, ae_nomax hk hb hU] with t ht1 ht2
  refine ⟨(hδ t ht1).1, fun c hc => ?_⟩
  obtain ⟨a, ha, h1⟩ := (hδ t ht1).2 c hc
  obtain ⟨b, hb, h2⟩ := ht2 a ha
  exact ⟨b, hb, lt_of_le_of_lt h1 h2⟩

/-- Almost every t contains its limit points of cofinality omega. -/
lemma ae_closed : ∀ᶠ t in (U : Filter (Set A)), ∀ x, CofOmega x → Lim t x → x ∈ t := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  obtain ⟨z, _⟩ := exists_pt hk hb
  have : ∀ t : Set A, ∃ (x : A) (b : ℕ → A), (¬ ∀ x, CofOmega x → Lim t x → x ∈ t) →
      x ∉ t ∧ (∀ n, b n ∈ t ∧ b n < x) ∧ ∀ a < x, ∃ n, a < b n := by
    intro t
    by_cases h : ∀ x, CofOmega x → Lim t x → x ∈ t
    · exact ⟨z, fun _ => z, fun h' => absurd h h'⟩
    · push Not at h
      obtain ⟨x, ⟨e, he1, he2⟩, h2, h3⟩ := h
      choose b hb1 hb2 using fun n => h2.2 (e n) (he1 n)
      refine ⟨x, b, fun _ => ⟨h3, fun n => ⟨hb1 n, (hb2 n).2⟩, fun a ha => ?_⟩⟩
      obtain ⟨n, hn⟩ := he2 a ha
      exact ⟨n, lt_of_le_of_lt hn (hb2 n).1⟩
  choose x b hxb using this
  have hc : ∀ n, ∃ c, ∀ᶠ t in (U : Filter (Set A)), b t n = c := fun n =>
    hU.normal (fun t => b t n) (hcon.mono fun t ht => ((hxb t ht).2.1 n).1)
  choose c hc using hc
  have hG := hcon.and (ae_nat hk hb hU hc)
  obtain ⟨t0, h0, h0c⟩ := hG.exists
  obtain ⟨t, ⟨h1, h1c⟩, h2⟩ := (hG.and (hU.fine (x t0))).exists
  have key : ∀ s s', (¬ ∀ x, CofOmega x → Lim s x → x ∈ s) → (¬ ∀ x, CofOmega x → Lim s' x → x ∈ s') →
      (∀ n, b s n = c n) → (∀ n, b s' n = c n) → x s ≤ x s' := by
    intro s s' hs hs' h h'
    by_contra hlt
    obtain ⟨n, hn⟩ := (hxb s hs).2.2 (x s') (not_le.1 hlt)
    have := ((hxb s' hs').2.1 n).2
    rw [h' n, ← h n] at this
    exact lt_asymm hn this
  have heq : x t = x t0 := le_antisymm (key t t0 h1 h0 h1c h0c) (key t0 t h0 h1 h0c h1c)
  rw [← heq] at h2
  exact (hxb t h1).1 h2

omit hk hb hU in
lemma lub_eq {t : Set A} {δ d : A} (h : (∀ a ∈ t, a < δ) ∧ ∀ c < δ, ∃ a ∈ t, c < a) (hd : IsLUB t d) : d = δ := by
  refine le_antisymm (hd.2 fun a ha => (h.1 a ha).le) (not_lt.1 fun hlt => ?_)
  obtain ⟨a, ha, h1⟩ := h.2 d hlt
  exact absurd h1 (not_lt.2 (hd.1 ha))

omit hk hb hU in
lemma is_lub {t : Set A} {δ : A} (h : (∀ a ∈ t, a < δ) ∧ ∀ c < δ, ∃ a ∈ t, c < a) : IsLUB t δ := by
  refine ⟨fun a ha => (h.1 a ha).le, fun d hd => not_lt.1 fun hlt => ?_⟩
  obtain ⟨a, ha, h1⟩ := h.2 d hlt
  exact absurd h1 (not_lt.2 (hd ha))

/-- A set of points of cofinality omega which is stationary in the sense of N reflects to sup t for almost every
t, in the sense of N. -/
lemma ae_reflect {Nn : Set (Set A)} {Nc : Set (Set A → Set A)} {δ : Set A → A}
    (hδ : ∀ᶠ t in (U : Filter (Set A)), (∀ a ∈ t, a < δ t) ∧ ∀ c < δ t, ∃ a ∈ t, c < a) {S : Set A}
    (hS : ∀ x ∈ S, CofOmega x) (hst : Stat Nn Set.univ S)
    (hch : (∀ᶠ t in (U : Filter (Set A)), ∀ d, IsLUB t d → ¬ Stat Nn (Set.Iio d) S) →
      ∃ C ∈ Nc, ∀ᶠ t in (U : Filter (Set A)), ∀ d, IsLUB t d → Club (Set.Iio d) (C t) ∧ ∀ x ∈ S, x ∉ C t)
    (ham : ∀ C ∈ Nc, {d : A | (∃ a, a < d) ∧
      ∀ a < d, ∃ b < d, ∀ᶠ t in (U : Filter (Set A)), ∃ x ∈ C t, a < x ∧ x < b} ∈ Nn) :
    ∀ᶠ t in (U : Filter (Set A)), Stat Nn (Set.Iio (δ t)) S := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  obtain ⟨C, hCN, hC'⟩ := hch ((hcon.and hδ).mono fun t ht d hd => by rw [lub_eq ht.2 hd]; exact ht.1)
  have hC : ∀ᶠ t in (U : Filter (Set A)), Club (Set.Iio (δ t)) (C t) ∧ ∀ x ∈ S, x ∉ C t :=
    (hC'.and hδ).mono fun t ht => ht.1 _ (is_lub ht.2)
  obtain ⟨z, _⟩ := exists_pt hk hb
  have hg : ∀ a, ∃ b, ∀ᶠ t in (U : Filter (Set A)), ∃ x ∈ C t, a < x ∧ x < b := by
    intro a
    have hall : ∀ᶠ t in (U : Filter (Set A)), ∃ b ∈ t, ∃ x ∈ C t, a < x ∧ x < b := by
      filter_upwards [hC, hδ, hU.fine a] with t h1 h2 h3
      obtain ⟨x, hx, hax⟩ := h1.1.2.1 a (h2.1 a h3)
      obtain ⟨b, hb, hxb⟩ := h2.2 x (h1.1.1 hx)
      exact ⟨b, hb, x, hx, hax, hxb⟩
    have : ∀ t : Set A, ∃ b, (∃ b ∈ t, ∃ x ∈ C t, a < x ∧ x < b) → b ∈ t ∧ ∃ x ∈ C t, a < x ∧ x < b := by
      intro t
      by_cases h : ∃ b ∈ t, ∃ x ∈ C t, a < x ∧ x < b
      · obtain ⟨b, hb⟩ := h
        exact ⟨b, fun _ => hb⟩
      · exact ⟨z, fun h' => absurd h' h⟩
    choose f hf using this
    obtain ⟨b, hb⟩ := hU.normal f (hall.mono fun t ht => (hf t ht).1)
    refine ⟨b, (hall.and hb).mono fun t ht => ?_⟩
    have := (hf t ht.1).2
    rwa [ht.2] at this
  obtain ⟨d, hdS, hd0, hdg⟩ := hst _ (ham C hCN) (closure_club hk hb hg fun a a' b haa h =>
    h.mono fun t ⟨x, h1, h2, h3⟩ => ⟨x, h1, haa.trans_lt h2, h3⟩)
  obtain ⟨e, he1, he2⟩ := hS d hdS
  choose g hg1 hg2 using fun n => hdg (e n) (he1 n)
  have h1 := ae_nat hk hb hU hg2
  obtain ⟨t, h2, h3, h4, h5⟩ := (h1.and (hC.and (hδ.and (hU.fine d)))).exists
  refine h3.2 d hdS (h3.1.2.2 d (h4.1 d h5) ⟨hd0, fun a ha => ?_⟩)
  obtain ⟨n, hn⟩ := he2 a ha
  obtain ⟨x, hx, h6, h7⟩ := h2 n
  exact ⟨x, hx, lt_of_le_of_lt hn h6, h7.trans (hg1 n)⟩

/-- Solovay's description of almost every t by its supremum. -/
lemma solovay {Nn : Set (Set A)} {Nc : Set (Set A → Set A)} (hW : WeakExtender k U Nn Nc) {δ : Set A → A}
    (hδ : ∀ᶠ t in (U : Filter (Set A)), (∀ a ∈ t, a < δ t) ∧ ∀ c < δ t, ∃ a ∈ t, c < a) :
    ∃ S : A → Set A, ∀ᶠ t in (U : Filter (Set A)), ∀ a, a ∈ t ↔ Stat Nn (Set.Iio (δ t)) (S a) := by
  obtain ⟨S, hS, hdis, hst, hch⟩ := hW.partition
  refine ⟨S, ?_⟩
  have h1 : ∀ᶠ t in (U : Filter (Set A)), ∀ a ∈ t, Stat Nn (Set.Iio (δ t)) (S a) :=
    diag hk hb hU fun a => ae_reflect hk hb hU hδ (hS a) (hst a) (hch a) hW.amenable
  have h2 : ∀ᶠ t in (U : Filter (Set A)), ∀ a, Stat Nn (Set.Iio (δ t)) (S a) → a ∈ t := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    obtain ⟨z, _⟩ := exists_pt hk hb
    have hall : ∀ᶠ t in (U : Filter (Set A)), ∃ a x, a ∉ t ∧ x ∈ S a ∧ x ∈ t := by
      filter_upwards [hcon, hW.concentrates, hδ, ae_closed hk hb hU] with t h1 h2 h34 h6
      obtain ⟨h3, h4⟩ := h34
      push Not at h1
      obtain ⟨a, h7, h8⟩ := h1
      have hclub : Club (Set.Iio (δ t)) (closureIn t) := by
        refine ⟨?_, ?_, ?_⟩
        · rintro x ⟨⟨b, hb, hxb⟩, _⟩
          exact lt_of_le_of_lt hxb (h3 b hb)
        · intro c hc
          obtain ⟨b, hb, hcb⟩ := h4 c hc
          exact ⟨b, ⟨⟨b, hb, le_rfl⟩, Or.inl hb⟩, hcb⟩
        · intro d hd hlim
          obtain ⟨b, hb, hdb⟩ := h4 d hd
          refine ⟨⟨b, hb, hdb.le⟩, Or.inr ⟨hlim.1, fun c hc => ?_⟩⟩
          obtain ⟨y, hy, hcy, hyd⟩ := hlim.2 c hc
          rcases hy.2 with hy | hy
          · exact ⟨y, hy, hcy, hyd⟩
          · obtain ⟨w, hw, h9, h10⟩ := hy.2 c hcy
            exact ⟨w, hw, h9, h10.trans hyd⟩
      obtain ⟨x, hxS, hx⟩ := h7 _ (hW.closed t h2) hclub
      refine ⟨a, x, h8, hxS, ?_⟩
      rcases hx.2 with hx | hx
      · exact hx
      · exact h6 x (hS a x hxS) hx
    have : ∀ t : Set A, ∃ a x, (∃ a x, a ∉ t ∧ x ∈ S a ∧ x ∈ t) → a ∉ t ∧ x ∈ S a ∧ x ∈ t := by
      intro t
      by_cases h : ∃ a x, a ∉ t ∧ x ∈ S a ∧ x ∈ t
      · obtain ⟨a, x, h⟩ := h
        exact ⟨a, x, fun _ => h⟩
      · exact ⟨z, z, fun h' => absurd h' h⟩
    choose f x hf using this
    obtain ⟨y, hy⟩ := hU.normal x (hall.mono fun t ht => (hf t ht).2.2)
    obtain ⟨t0, h0, h0y⟩ := (hall.and hy).exists
    obtain ⟨t, ⟨h1, h1y⟩, h2⟩ := ((hall.and hy).and (hU.fine (f t0))).exists
    have e1 := (hf t0 h0).2.1
    have e2 := (hf t h1).2.1
    rw [h0y] at e1
    rw [h1y] at e2
    rw [hdis _ _ _ e1 e2] at h2
    exact (hf t h1).1 h2
  filter_upwards [h1, h2] with t h3 h4 a using ⟨h3 a, h4 a⟩

lemma card_eq {Nn : Set (Set A)} {Nc : Set (Set A → Set A)} (hW : WeakExtender k U Nn Nc) (Y : Set A)
    (hY : ∀ a, ∃ y ∈ Y, a < y) : k ≤ #Y ∧ #Y = #A := by
  have hkY : k ≤ #Y := by
    by_contra h
    obtain ⟨b, h1⟩ := hb Y (not_le.1 h)
    obtain ⟨y, h2, h3⟩ := hY b
    exact lt_asymm h3 (h1 y h2)
  refine ⟨hkY, le_antisymm (mk_set_le _) ?_⟩
  obtain ⟨δ, hδ⟩ := exists_delta hk hb hU
  obtain ⟨S, hS⟩ := solovay hk hb hU hW hδ
  have hlim : ∀ᶠ t in (U : Filter (Set A)), ∀ a ∈ t, ∃ y ∈ Y, a < y ∧ y ∈ t :=
    diag hk hb hU fun a => by
      obtain ⟨y, h1, h2⟩ := hY a
      exact (hU.fine y).mono fun t ht => ⟨y, h1, h2, ht⟩
  let X : Set (Set A) := {t | #t < k ∧ (∀ a, a ∈ t ↔ Stat Nn (Set.Iio (δ t)) (S a)) ∧
    ∀ c < δ t, ∃ y ∈ Y, c < y ∧ y < δ t}
  have hX : ∀ᶠ t in (U : Filter (Set A)), t ∈ X := by
    filter_upwards [hU.small, hδ, hS, hlim] with t h1 h2 h3 h4
    refine ⟨h1, h3, fun c hc => ?_⟩
    obtain ⟨a, h5, h6⟩ := h2.2 c hc
    obtain ⟨y, h7, h8, h9⟩ := h4 a h5
    exact ⟨y, h7, h6.trans h8, h2.1 y h9⟩
  -- the first member of Y above the supremum determines t
  have hnext : ∀ d : A, ∃ y : Y, d ≤ y ∧ ∀ y' ∈ Y, d ≤ y' → y.1 ≤ y' := by
    intro d
    obtain ⟨y0, h1, h2⟩ := hY d
    obtain ⟨y, ⟨h3, h4⟩, h5⟩ := WellFounded.has_min (wellFounded_lt (α := A)) {y | y ∈ Y ∧ d ≤ y} ⟨y0, h1, h2.le⟩
    exact ⟨⟨y, h3⟩, h4, fun y' h6 h7 => not_lt.1 (h5 y' ⟨h6, h7⟩)⟩
  choose ν hν1 hν2 using hnext
  have key : ∀ t ∈ X, ∀ s ∈ X, ν (δ t) = ν (δ s) → ¬ δ t < δ s := by
    intro t _ s hs h hlt
    obtain ⟨y, h1, h2, h3⟩ := hs.2.2 _ hlt
    have h4 := hν2 (δ t) y h1 h2.le
    rw [h] at h4
    exact absurd ((hν1 (δ s)).trans h4) (not_le.2 h3)
  have hinj : Function.Injective fun t : X => ν (δ t.1) := by
    rintro ⟨t, ht⟩ ⟨s, hs⟩ h
    have h1 : δ t = δ s := le_antisymm (not_lt.1 (key s hs t ht h.symm)) (not_lt.1 (key t ht s hs h))
    refine Subtype.ext (Set.ext fun a => ?_)
    rw [ht.2.1, hs.2.1, h1]
  have hXY : #X ≤ #Y := mk_le_of_injective hinj
  have hcov : (Set.univ : Set A) ⊆ ⋃₀ X := by
    intro a _
    obtain ⟨t, h1, h2⟩ := (hX.and (hU.fine a)).exists
    exact ⟨t, h1, h2⟩
  calc #A = #(Set.univ : Set A) := mk_univ.symm
    _ ≤ #(⋃₀ X) := mk_le_mk_of_subset hcov
    _ ≤ #X * ⨆ t : X, #t.1 := mk_sUnion_le X
    _ ≤ #Y * k := mul_le_mul' hXY (ciSup_le' fun t => t.2.1.le)
    _ ≤ #Y * #Y := mul_le_mul' le_rfl hkY
    _ = #Y := mul_eq_self (hk.le.trans hkY)

end

lemma bounded_of {A : Type u} [LinearOrder A] {k : Cardinal.{u}} {U : Ultrafilter (Set A)} {Nn : Set (Set A)}
    {Nc : Set (Set A → Set A)} (hW : WeakExtender k U Nn Nc) (Y : Set A) (hY : #Y < k) : ∃ b, ∀ y ∈ Y, y < b := by
  have h1 := hW.normalFine.complete Y (fun a x => a.1 ∈ x) hY fun a => hW.normalFine.fine a.1
  obtain ⟨t, h2, h3, h4⟩ := (h1.and (hW.concentrates.and hW.normalFine.small)).exists
  obtain ⟨b, hb⟩ := hW.bounded t h3 h4
  exact ⟨b, fun y hy => hb y (h2 ⟨y, hy⟩)⟩

lemma regular_of {A : Type u} [LinearOrder A] [WellFoundedLT A] {k : Cardinal.{u}} (hk : ℵ₀ < k)
    {U : Ultrafilter (Set A)} {Nn : Set (Set A)} {Nc : Set (Set A → Set A)} (hW : WeakExtender k U Nn Nc) :
    (#A).IsRegular := by
  have hb := bounded_of hW
  have hcof : Order.cof A = #A := by
    obtain ⟨Y, h1, h2⟩ := Order.exists_cof_eq A
    rw [← h2]
    refine (card_eq hk hb hW.normalFine hW Y fun a => ?_).2
    obtain ⟨b, h3⟩ := no_top hk hb a
    obtain ⟨y, h4, h5⟩ := h1 b
    exact ⟨y, h4, h3.trans_le h5⟩
  have h1 : (Ordinal.type (fun a b : A => a < b)).cof = #A := by rw [Ordinal.cof_type]; exact hcof
  rw [← h1]
  have h3 : ℵ₀ < #A := by
    obtain ⟨h4, h5⟩ := card_eq hk hb hW.normalFine hW Set.univ fun a => by
      obtain ⟨b, h⟩ := no_top hk hb a
      exact ⟨b, trivial, h⟩
    exact hk.trans_le (h4.trans h5.le)
  exact isRegular_cof (Ordinal.one_lt_cof_iff.1 (by rw [h1]; exact one_lt_aleph0.trans h3))

lemma bdd {l : Cardinal.{u}} (hl : l.IsRegular) (Y : Set (L l)) (hY : #Y < l) : ∃ b, ∀ y ∈ Y, y < b := by
  have h := Ordinal.iSup_add_one_lt_of_lt_cof (a := l.ord)
    (f := fun y : Y => ((Ordinal.ToType.toOrd y.1) : Ordinal.{u})) (by rw [hl.cof_ord]; exact hY)
    (fun y : Y => (Ordinal.ToType.toOrd y.1).2)
  refine ⟨Ordinal.ToType.mk ⟨_, h⟩, fun y hy => ?_⟩
  have h2 := Ordinal.lt_iSup_add_one
    (fun y : Y => ((Ordinal.ToType.toOrd y.1) : Ordinal.{u})) ⟨y, hy⟩
  have h3 : Ordinal.ToType.toOrd y < ⟨_, h⟩ := h2
  exact Ordinal.ToType.mk.symm_apply_lt.1 h3

lemma ulam {c : Cardinal.{u}} {B : Type u} (hc : ℵ₀ ≤ c) (hB : #B = c)
    (e : L (Order.succ c) → L (Order.succ c) → B) {S : Set (L (Order.succ c))} (hS : Stat Set.univ Set.univ S) :
    ∃ i : B, #{a | Stat Set.univ Set.univ {d | d ∈ S ∧ a < d ∧ e d a = i}} = Order.succ c := by
  have hl : (Order.succ c).IsRegular := isRegular_succ hc
  have hcl : c < Order.succ c := Order.lt_succ c
  have hk : ℵ₀ < Order.succ c := hc.trans_lt hcl
  have hb := bdd hl
  have h1 : ∀ a, ∃ i : B, Stat Set.univ Set.univ {d | d ∈ S ∧ a < d ∧ e d a = i} := by
    intro a
    by_contra hcon
    simp only [Stat, not_exists, not_forall] at hcon
    choose C _ hC hdis using hcon
    have hR : ∀ x : L (Order.succ c), ∃ b, a < b ∧ ∀ i, ∃ y ∈ C i, x < y ∧ y < b := by
      intro x
      choose n hn1 hn2 using fun i => (hC i).2.1 x (Set.mem_univ _)
      obtain ⟨b, h2⟩ := hb (insert a (Set.range n)) (by
        refine lt_of_le_of_lt mk_insert_le (add_lt_of_lt hl.aleph0_le ?_ (one_lt_aleph0.trans hk))
        exact lt_of_le_of_lt mk_range_le (hB ▸ hcl))
      exact ⟨b, h2 a (Set.mem_insert _ _), fun i => ⟨n i, hn1 i, hn2 i, h2 _ (Or.inr ⟨i, rfl⟩)⟩⟩
    obtain ⟨d, hdS, ⟨x, hx⟩, hd⟩ := hS _ (Set.mem_univ _) (closure_club hk hb hR
      fun x x' b hx h => ⟨h.1, fun i => by
        obtain ⟨y, h1, h2, h3⟩ := h.2 i
        exact ⟨y, h1, hx.trans_lt h2, h3⟩⟩)
    obtain ⟨b, h2, h3, _⟩ := hd x hx
    refine hdis (e d a) d ⟨⟨hdS, h3.trans h2, rfl⟩, (hC (e d a)).2.2 d (Set.mem_univ _) ⟨⟨x, hx⟩, fun z hz => ?_⟩⟩
    obtain ⟨b', h4, _, h5⟩ := hd z hz
    obtain ⟨y, h6, h7, h8⟩ := h5 (e d a)
    exact ⟨y, h6, h7, h8.trans h4⟩
  choose f hf using h1
  obtain ⟨i, hi⟩ := infinite_pigeonhole_card f (Order.succ c) (by simp) hk.le (by rw [hl.cof_ord, hB]; exact hcl)
  refine ⟨i, le_antisymm ((mk_set_le _).trans (by simp)) (hi.trans (mk_le_mk_of_subset ?_))⟩
  rintro a rfl
  exact hf a

theorem mainT : type_of% @OMA.S_mo_262035.main.{u} := by
  intro k _ hk
  refine ⟨fun A _ _ U Nn Nc hW Y hY => (card_eq hk (bounded_of hW) hW.normalFine hW Y hY).2,
    fun A _ _ U Nn Nc hW => regular_of hk hW, fun c B hc hB e he S hS => ?_⟩
  obtain ⟨i, hi⟩ := ulam hc hB e hS
  refine ⟨i, hi, fun a b hab => Set.disjoint_left.2 ?_⟩
  rintro d ⟨_, h1, h2⟩ ⟨_, h3, h4⟩
  exact hab (he d h1 h3 (h2.trans h4.symm))

end OMA.P_mo_262035

theorem OMA.solution : type_of% @OMA.S_mo_262035.main :=
  OMA.P_mo_262035.mainT
