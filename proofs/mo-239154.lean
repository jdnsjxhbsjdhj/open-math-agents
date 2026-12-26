import OMAStatements.S_mo_239154

/-!
Source: https://mathoverflow.net/questions/239154
Credit: @Kay0k1

Supercompact cardinals and measurable limits of strongly compact cardinals are strongly compact, with
unboundedly many measurable cardinals below.
-/

namespace OMA.P_mo_239154

open Cardinal OMA.S_mo_239154

universe u

section
variable {A : Type u} {k : Cardinal.{u}} {U : Ultrafilter (Set A)}

/-- Diagonal intersections. -/
lemma diag (hU : NormalFine k U) {p : A → Set A → Prop}
    (h : ∀ a, ∀ᶠ t in (U : Filter (Set A)), p a t) :
    ∀ᶠ t in (U : Filter (Set A)), ∀ a ∈ t, p a t := by
  by_contra hcon
  rw [← Ultrafilter.eventually_not] at hcon
  have hne : Nonempty A := by
    obtain ⟨t, ht⟩ := hcon.exists
    push Not at ht
    exact ⟨ht.choose⟩
  have : ∀ t : Set A, ∃ a, (¬ ∀ a ∈ t, p a t) → a ∈ t ∧ ¬ p a t := by
    intro t
    by_cases ht : ∀ a ∈ t, p a t
    · exact ⟨Classical.arbitrary A, fun h' => absurd ht h'⟩
    · push Not at ht
      obtain ⟨a, h1, h2⟩ := ht
      exact ⟨a, fun _ => ⟨h1, h2⟩⟩
  choose f hf using this
  obtain ⟨a, ha⟩ := hU.normal f (hcon.mono fun t ht => (hf t ht).1)
  obtain ⟨t, h1, h2, h3⟩ := (hcon.and (ha.and (h a))).exists
  have := (hf t h1).2
  rw [h2] at this
  exact this h3

lemma covers (hU : NormalFine k U) (B : Set A) (hB : #B < k) :
    ∀ᶠ t in (U : Filter (Set A)), B ⊆ t :=
  (hU.complete B (fun b t => b.1 ∈ t) hB fun b => hU.fine b).mono fun _ ht b hb => ht ⟨b, hb⟩

/-- Images of a complete ultrafilter are complete. -/
lemma map_complete (hU : NormalFine k U) {X : Type u} (f : Set A → X) :
    CardinalInterFilter ((U.map f : Ultrafilter X) : Filter X) k := by
  refine ⟨fun S hS h => ?_⟩
  have := hU.complete S (fun s t => f t ∈ s.1) hS (fun s => h s.1 s.2)
  exact this.mono fun t ht => Set.mem_sInter.2 fun s hs => ht ⟨s, hs⟩

end

lemma inter_mem {X : Type u} {k : Cardinal.{u}} {W : Ultrafilter X} (hW : CardinalInterFilter (W : Filter X) k)
    {I : Type u} (hI : #I < k) (s : I → Set X) (h : ∀ i, s i ∈ W) : (⋂ i, s i) ∈ W := by
  have := hW.cardinal_sInter_mem (Set.range s) (mk_range_le.trans_lt hI) (by
    rintro _ ⟨i, rfl⟩; exact h i)
  rwa [Set.sInter_range] at this

/-- A cardinal with a nonprincipal complete ultrafilter is a strong limit. -/
lemma strong_limit {k : Cardinal.{u}} (h : Measurable k) (a : Cardinal.{u}) (ha : a < k) : 2 ^ a < k := by
  obtain ⟨h0, X, W, hX, hW, hp⟩ := h
  by_contra hcon
  rw [not_lt, ← hX, ← mk_out a, ← mk_set] at hcon
  obtain ⟨F⟩ := hcon
  have h1 : ∀ i : a.out, ∃ v : Prop, {x | (i ∈ F x) ↔ v} ∈ W := by
    intro i
    by_cases hi : {x | i ∈ F x} ∈ W
    · exact ⟨True, by simpa using hi⟩
    · refine ⟨False, ?_⟩
      have := (Ultrafilter.compl_mem_iff_notMem).2 hi
      simpa [Set.compl_def] using this
  choose v hv using h1
  have h2 := inter_mem hW (by simpa using ha) _ hv
  obtain ⟨x, hx⟩ := W.nonempty_of_mem h2
  refine hp x (Filter.mem_of_superset h2 fun y hy => ?_)
  rw [Set.mem_iInter] at hx hy
  refine F.injective (Set.ext fun i => ?_)
  exact (hy i).trans (hx i).symm

lemma sc_measurable {k : Cardinal.{u}} (h : Supercompact k) : Measurable k := by
  obtain ⟨h0, h⟩ := h
  obtain ⟨U, hU⟩ := h k.out (by simp)
  have : ∀ t : Set k.out, ∃ a, #t < k → a ∉ t := by
    intro t
    by_cases ht : #t < k
    · by_contra hcon
      push Not at hcon
      have : t = Set.univ := Set.eq_univ_of_forall fun a => (hcon a).2
      rw [this, mk_univ, mk_out] at ht
      exact lt_irrefl _ ht
    · have : Nonempty k.out := by
        rw [← mk_ne_zero_iff, mk_out]; exact (aleph0_pos.trans h0).ne'
      exact ⟨Classical.arbitrary _, fun h' => absurd h' ht⟩
  choose f hf using this
  refine ⟨h0, k.out, U.map f, by simp, map_complete hU f, fun x hx => ?_⟩
  have hx' : ∀ᶠ t in (U : Filter (Set k.out)), f t = x := hx
  obtain ⟨t, h1, h2, h3⟩ := (hx'.and (hU.small.and (hU.fine x))).exists
  exact hf t h2 (h1 ▸ h3)

lemma measurable_regular {k : Cardinal.{u}} (h : Measurable k) : k.IsRegular := by
  obtain ⟨h0, X, W, hX, hW, hp⟩ := h
  refine ⟨h0.le, ?_⟩
  by_contra hcon
  rw [not_le] at hcon
  let K : Type u := k.ord.ToType
  have hK : #K = k := by simp [K]
  obtain ⟨e⟩ := Cardinal.eq.1 (hX.trans hK.symm)
  have hcof : Order.cof K < k := by rw [show Order.cof K = k.ord.cof from Ordinal.cof_toType _]; exact hcon
  obtain ⟨S, hS, hS2⟩ := Order.exists_cof_eq K
  have hsm : ∀ s : S, {x | s.1 < e x} ∈ W := by
    intro s
    have hIio : #(Set.Iic s.1) < k := by
      have h1 : #(Set.Iio s.1) < k := by simpa [K] using mk_Iio_lt s.1 (by simp [K])
      have h2 : Set.Iic s.1 = insert s.1 (Set.Iio s.1) := by ext x; simp [le_iff_eq_or_lt]
      rw [h2]
      exact mk_insert_le.trans_lt (add_lt_of_lt h0.le h1 (one_lt_aleph0.trans h0))
    have := inter_mem hW hIio (fun b => {e.symm b.1}ᶜ)
        (fun b => Ultrafilter.compl_mem_iff_notMem.2 (hp _))
    refine Filter.mem_of_superset this fun x hx => ?_
    by_contra hx2
    have := (Set.mem_iInter.1 hx) ⟨e x, Set.mem_Iic.2 (not_lt.1 hx2)⟩
    exact this (by simp)
  have := inter_mem hW (I := S) (hS2 ▸ hcof) _ hsm
  obtain ⟨x, hx⟩ := W.nonempty_of_mem this
  obtain ⟨s, hs, hs2⟩ := hS (e x)
  exact absurd ((Set.mem_iInter.1 hx) ⟨s, hs⟩) (not_lt.2 hs2)

lemma sc_strongly {k : Cardinal.{u}} (h : Supercompact k) : StronglyCompact k := by
  refine ⟨h.1, measurable_regular (sc_measurable h), fun S F hF hc => ?_⟩
  -- the index set: the members of F, padded to have size at least k
  let A : Type u := F.sets ⊕ k.out
  obtain ⟨U, hU⟩ := h.2 A (by simp [A])
  have : ∀ t : Set A, ∃ s : S, #t < k → ∀ X : F.sets, Sum.inl X ∈ t → s ∈ X.1 := by
    intro t
    by_cases ht : #t < k
    · have h1 : #{X : F.sets | (Sum.inl X : A) ∈ t} < k := by
        refine lt_of_le_of_lt ?_ ht
        exact mk_preimage_of_injective (Sum.inl : F.sets → A) t Sum.inl_injective
      have h2 : ⋂₀ (Subtype.val '' {X : F.sets | (Sum.inl X : A) ∈ t}) ∈ F :=
        hc.cardinal_sInter_mem _ (mk_image_le.trans_lt h1) (by
          rintro _ ⟨X, _, rfl⟩; exact X.2)
      obtain ⟨s, hs⟩ := Filter.nonempty_of_mem h2
      exact ⟨s, fun _ X hX => hs _ ⟨X, hX, rfl⟩⟩
    · obtain ⟨s, _⟩ := Filter.nonempty_of_mem (f := F) Filter.univ_mem
      exact ⟨s, fun h' => absurd h' ht⟩
  choose f hf using this
  refine ⟨U.map f, fun X hX => ?_, map_complete hU f⟩
  have : ∀ᶠ t in (U : Filter (Set A)), f t ∈ X := by
    filter_upwards [hU.small, hU.fine (Sum.inl ⟨X, hX⟩)] with t h1 h2
    exact hf t h1 ⟨X, hX⟩ h2
  exact this

/-- A family of sets that behaves like a complete nonprincipal ultrafilter gives a measurable cardinal. -/
lemma measurable_of_family {X : Type u} (h0 : ℵ₀ < #X) (G : Set (Set X))
    (h1 : ∀ B, B ∈ G ∨ Bᶜ ∈ G) (h2 : ∀ x : X, {x}ᶜ ∈ G)
    (h3 : ∀ 𝓕 ⊆ G, #𝓕 < #X → (⋂₀ 𝓕).Nonempty) : Measurable #X := by
  have small : ∀ 𝓕 : Set (Set X), #𝓕 < #X → ∀ B, #(insert B 𝓕 : Set (Set X)) < #X := fun 𝓕 h B =>
    mk_insert_le.trans_lt (add_lt_of_lt h0.le h (one_lt_aleph0.trans h0))
  have inter : ∀ 𝓕 ⊆ G, #𝓕 < #X → ⋂₀ 𝓕 ∈ G := by
    intro 𝓕 h h'
    refine (h1 (⋂₀ 𝓕)).resolve_right fun hc => ?_
    obtain ⟨x, hx⟩ := h3 (insert (⋂₀ 𝓕)ᶜ 𝓕) (Set.insert_subset hc h) (small _ h' _)
    rw [Set.sInter_insert] at hx
    exact hx.1 hx.2
  have disj : ∀ B, Bᶜ ∈ G → B ∉ G := by
    intro B hB hB'
    obtain ⟨x, hx⟩ := h3 {B, Bᶜ} (by rintro _ (rfl | rfl) <;> assumption)
      ((Set.toFinite _).lt_aleph0.trans h0)
    simp at hx
  have up : ∀ B ∈ G, ∀ C, B ⊆ C → C ∈ G := by
    intro B hB C hBC
    refine (h1 C).resolve_right fun hc => ?_
    obtain ⟨x, hx⟩ := h3 {B, Cᶜ} (by rintro _ (rfl | rfl) <;> assumption)
      ((Set.toFinite _).lt_aleph0.trans h0)
    simp only [Set.sInter_insert, Set.sInter_singleton] at hx
    exact hx.2 (hBC hx.1)
  let F : Filter X :=
    { sets := G
      univ_sets := by
        have := inter ∅ (Set.empty_subset _) (by simpa using aleph0_pos.trans h0)
        simpa using this
      sets_of_superset := fun {B C} hB hBC => up B hB C hBC
      inter_sets := fun {B C} hB hC => by
        have := inter {B, C} (by rintro _ (rfl | rfl) <;> assumption)
          ((Set.toFinite _).lt_aleph0.trans h0)
        simpa using this }
  have hF : ∀ B, Bᶜ ∉ F ↔ B ∈ F := fun B =>
    ⟨fun h => (h1 B).resolve_right h, fun h h' => disj B h' h⟩
  refine ⟨h0, X, Ultrafilter.ofComplNotMemIff F hF, rfl, ⟨fun 𝓕 h h' => ?_⟩, fun x hx => ?_⟩
  · exact inter 𝓕 h' h
  · exact disj {x} (h2 x) hx

section
variable {k : Cardinal.{u}}

/-- The key step: some measurable cardinal lies between a and k. -/
lemma reflect (h : Supercompact k) (a : Cardinal.{u}) (ha : a < k) (ha0 : ℵ₀ < a) :
    ∃ m, a ≤ m ∧ m < k ∧ Measurable m := by
  let K : Type u := k.ord.ToType
  have hK : #K = k := by simp [K]
  obtain ⟨_, K0, W0, hK0, hW0, hp0⟩ := sc_measurable h
  obtain ⟨eK⟩ := Cardinal.eq.1 (hK0.trans hK.symm)
  let W : Ultrafilter K := W0.map eK
  have hW : CardinalInterFilter (W : Filter K) k := by
    refine ⟨fun S hS h' => ?_⟩
    have := inter_mem hW0 (I := S) hS (fun s => eK ⁻¹' s.1) (fun s => h' s.1 s.2)
    have h2 : ∀ᶠ x in (W0 : Filter K0), eK x ∈ ⋂₀ S :=
      Filter.mem_of_superset this fun x hx => Set.mem_sInter.2 fun s hs =>
        (Set.mem_iInter.1 hx) ⟨s, hs⟩
    exact h2
  have hp : ∀ x : K, {x}ᶜ ∈ W := by
    intro x
    rw [Ultrafilter.compl_mem_iff_notMem]
    intro hx
    refine hp0 (eK.symm x) (Filter.mem_of_superset (show eK ⁻¹' {x} ∈ W0 from hx) ?_)
    intro y hy
    have : eK y = x := hy
    simp [← this]
  let A : Type u := K ⊕ Set K
  obtain ⟨U, hU⟩ := h.2 A (by simp [A, hK])
  let r : Set A → Set K := fun t => {x | Sum.inl x ∈ t}
  have hIio : ∀ x : K, #(Set.Iio x) < k := fun x => by
    simpa [K] using mk_Iio_lt x (by simp [K])
  have hr : ∀ B : Set K, #B < k → ∀ᶠ t in (U : Filter (Set A)), B ⊆ r t := by
    intro B hB
    refine (covers hU (Sum.inl '' B) (mk_image_le.trans_lt hB)).mono fun t ht x hx => ?_
    exact ht ⟨x, hx, rfl⟩
  -- the traces on K are initial segments
  have hinit : ∀ᶠ t in (U : Filter (Set A)), ∀ x ∈ r t, Set.Iio x ⊆ r t := by
    have := diag hU (p := fun a t => ∀ x, a = Sum.inl x → Set.Iio x ⊆ r t) (by
      rintro (x | X)
      · refine (hr _ (hIio x)).mono fun t ht y hy => ?_
        cases hy; exact ht
      · exact Filter.Eventually.of_forall fun t x hx => by cases hx)
    exact this.mono fun t ht x hx => ht _ hx x rfl
  have hrsmall : ∀ᶠ t in (U : Filter (Set A)), #(r t) < k := by
    refine hU.small.mono fun t ht => lt_of_le_of_lt ?_ ht
    exact mk_preimage_of_injective (Sum.inl : K → A) t Sum.inl_injective
  -- every subset of the trace is the trace of a set with a name in t
  have hguess : ∀ᶠ t in (U : Filter (Set A)), ∀ B : Set K, ∃ X : Set K, Sum.inr X ∈ t ∧
      ∀ x ∈ r t, (x ∈ B ↔ x ∈ X) := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have : ∀ t : Set A, ∃ B : Set K, (¬ ∀ B : Set K, ∃ X : Set K, Sum.inr X ∈ t ∧
        ∀ x ∈ r t, (x ∈ B ↔ x ∈ X)) → ¬ ∃ X : Set K, Sum.inr X ∈ t ∧ ∀ x ∈ r t, (x ∈ B ↔ x ∈ X) := by
      intro t
      by_cases ht : ∀ B : Set K, ∃ X : Set K, Sum.inr X ∈ t ∧ ∀ x ∈ r t, (x ∈ B ↔ x ∈ X)
      · exact ⟨∅, fun h' => absurd ht h'⟩
      · obtain ⟨B, hB⟩ := not_forall.1 ht
        exact ⟨B, fun _ => hB⟩
    choose B hB using this
    let X : Set K := {x | ∀ᶠ t in (U : Filter (Set A)), x ∈ B t}
    have hd := diag hU (p := fun a t => ∀ x, a = Sum.inl x → (x ∈ B t ↔ x ∈ X)) (by
      rintro (x | Y)
      · by_cases hx : x ∈ X
        · have hx' : ∀ᶠ t in (U : Filter (Set A)), x ∈ B t := hx
          refine hx'.mono fun t ht y hy => ?_
          cases hy; exact ⟨fun _ => hx, fun _ => ht⟩
        · have hx' : ∀ᶠ t in (U : Filter (Set A)), ¬ x ∈ B t := Ultrafilter.eventually_not.2 hx
          refine hx'.mono fun t ht y hy => ?_
          cases hy; exact ⟨fun h' => absurd h' ht, fun h' => absurd h' hx⟩
      · exact Filter.Eventually.of_forall fun t x hx => by cases hx)
    obtain ⟨t, h1, h2, h3⟩ := (hcon.and (hd.and (hU.fine (Sum.inr X)))).exists
    exact hB t h1 ⟨X, h3, fun x hx => h2 _ hx x rfl⟩
  -- small families of measure one sets with names in t have a common point in the trace
  have hcompl : ∀ᶠ t in (U : Filter (Set A)), ∀ 𝓕 : Set (Set K), (∀ X ∈ 𝓕, X ∈ W ∧ Sum.inr X ∈ t) →
      #𝓕 < #(r t) → ∃ x ∈ r t, ∀ X ∈ 𝓕, x ∈ X := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have hcon2 := hcon.and (hrsmall.and (hU.fine (Sum.inr Set.univ)))
    have : ∀ t : Set A, ∃ (𝓕 : Set (Set K)) (b : K) (g : K → Set K),
        ((¬ ∀ 𝓕 : Set (Set K), (∀ X ∈ 𝓕, X ∈ W ∧ Sum.inr X ∈ t) →
          #𝓕 < #(r t) → ∃ x ∈ r t, ∀ X ∈ 𝓕, x ∈ X) ∧ #(r t) < k ∧ Sum.inr Set.univ ∈ t) →
        (¬ ∃ x ∈ r t, ∀ X ∈ 𝓕, x ∈ X) ∧ b ∈ r t ∧ (∀ x, g x ∈ W ∧ Sum.inr (g x) ∈ t) ∧
          ∀ X ∈ 𝓕, ∃ x < b, g x = X := by
      intro t
      by_cases ht : ((¬ ∀ 𝓕 : Set (Set K), (∀ X ∈ 𝓕, X ∈ W ∧ Sum.inr X ∈ t) →
          #𝓕 < #(r t) → ∃ x ∈ r t, ∀ X ∈ 𝓕, x ∈ X) ∧ #(r t) < k ∧ Sum.inr Set.univ ∈ t)
      swap
      · have hne : Nonempty K := by
          rw [← mk_ne_zero_iff, hK]; exact (aleph0_pos.trans h.1).ne'
        exact ⟨∅, Classical.arbitrary K, fun _ => ∅, fun h' => absurd h' ht⟩
      obtain ⟨h1, h2, h3⟩ := ht
      push Not at h1
      obtain ⟨𝓕, hF1, hF2, hF3⟩ := h1
      -- a point b of the trace with at least as many predecessors as the family has members
      have hb : ∃ b ∈ r t, #𝓕 ≤ #(Set.Iio b) := by
        have hlt : (#𝓕).ord < Ordinal.type (α := K) (· < ·) := by
          have : Ordinal.type (α := K) (· < ·) = k.ord := Ordinal.type_toType _
          rw [this]
          exact ord_lt_ord.2 (hF2.trans h2)
        let b0 : K := Ordinal.enum (α := K) (· < ·) ⟨(#𝓕).ord, hlt⟩
        have hb0 : #(Set.Iio b0) = #𝓕 := by
          have e1 : Ordinal.typein (α := K) (· < ·) b0 = (#𝓕).ord := Ordinal.typein_enum _ hlt
          have e2 := Ordinal.card_typein (r := ((· < ·) : K → K → Prop)) b0
          rw [e1, card_ord] at e2
          exact e2.symm
        by_contra hcon3
        push Not at hcon3
        have : r t ⊆ Set.Iio b0 := by
          intro x hx
          by_contra hx2
          have : Set.Iio b0 ⊆ Set.Iio x := Set.Iio_subset_Iio (not_lt.1 hx2)
          exact absurd (hcon3 x hx) (not_lt.2 (hb0 ▸ mk_le_mk_of_subset this))
        exact absurd hF2 (not_lt.2 (hb0 ▸ mk_le_mk_of_subset this))
      obtain ⟨b, hb1, hb2⟩ := hb
      obtain ⟨e⟩ := hb2
      classical
      refine ⟨𝓕, b, fun x => if hx : ∃ X : 𝓕, (e X).1 = x then hx.choose.1 else Set.univ, fun _ => ⟨?_, hb1, ?_, ?_⟩⟩
      · rintro ⟨x, hx1, hx2⟩
        obtain ⟨X, hX, hX2⟩ := hF3 x hx1
        exact hX2 (hx2 X hX)
      · intro x
        dsimp only
        split_ifs with hx
        · exact hF1 _ hx.choose.2
        · exact ⟨Filter.univ_mem, h3⟩
      · intro X hX
        refine ⟨(e ⟨X, hX⟩).1, (e ⟨X, hX⟩).2, ?_⟩
        have hx : ∃ Y : 𝓕, (e Y).1 = (e ⟨X, hX⟩).1 := ⟨_, rfl⟩
        dsimp only
        rw [dif_pos hx]
        have := e.injective (Subtype.ext hx.choose_spec)
        rw [this]
    choose 𝓕 b g hg using this
    obtain ⟨b1, hb1⟩ := hU.normal (fun t => Sum.inl (b t)) (hcon2.mono fun t ht => (hg t ht).2.1)
    have hc : ∀ x : K, ∃ X, ∀ᶠ t in (U : Filter (Set A)), Sum.inr (g t x) = X := fun x =>
      hU.normal (fun t => Sum.inr (g t x)) (hcon2.mono fun t ht => ((hg t ht).2.2.1 x).2)
    choose X hX using hc
    obtain ⟨t0, ht0, ht0b⟩ := (hcon2.and hb1).exists
    have hall := hU.complete (Set.Iio (b t0)) (fun x t => (Sum.inr (g t x.1) : A) = X x.1) (hIio _)
      (fun x => hX x.1)
    have hall2 := (hcon2.and hb1).and hall
    obtain ⟨t1, ⟨ht1, ht1b⟩, ht1X⟩ := hall2.exists
    have hm := inter_mem hW (hIio (b t0)) (fun x => g t1 x.1) (fun x => ((hg t1 ht1).2.2.1 x.1).1)
    obtain ⟨x, hx⟩ := W.nonempty_of_mem hm
    obtain ⟨t2, ⟨⟨ht2, ht2b⟩, ht2X⟩, hx2⟩ := (hall2.and (hU.fine (Sum.inl x))).exists
    refine (hg t2 ht2).1 ⟨x, hx2, fun Y hY => ?_⟩
    obtain ⟨y, hy, rfl⟩ := (hg t2 ht2).2.2.2 Y hY
    have e0 : b t2 = b t0 := Sum.inl_injective (ht2b.trans ht0b.symm)
    rw [e0] at hy
    have e1 : g t2 y = g t1 y := Sum.inr_injective ((ht2X ⟨y, hy⟩).trans (ht1X ⟨y, hy⟩).symm)
    rw [e1]
    exact (Set.mem_iInter.1 hx) ⟨y, hy⟩
  have hcompln : ∀ᶠ t in (U : Filter (Set A)), ∀ x ∈ r t, (Sum.inr ({x}ᶜ : Set K) : A) ∈ t := by
    have := diag hU (p := fun a t => ∀ x, a = Sum.inl x → (Sum.inr ({x}ᶜ : Set K) : A) ∈ t) (by
      rintro (x | Y)
      · refine (hU.fine (Sum.inr ({x}ᶜ : Set K))).mono fun t ht y hy => ?_
        cases hy; exact ht
      · exact Filter.Eventually.of_forall fun t x hx => by cases hx)
    exact this.mono fun t ht x hx => ht _ hx x rfl
  have hcompl2 : ∀ᶠ t in (U : Filter (Set A)), ∀ X : Set K, Sum.inr X ∈ t → (Sum.inr Xᶜ : A) ∈ t := by
    have := diag hU (p := fun a t => ∀ X, a = Sum.inr X → (Sum.inr (Xᶜ : Set K) : A) ∈ t) (by
      rintro (x | Y)
      · exact Filter.Eventually.of_forall fun t x hx => by cases hx
      · refine (hU.fine (Sum.inr (Yᶜ : Set K))).mono fun t ht y hy => ?_
        cases hy; exact ht)
    exact this.mono fun t ht x hx => ht _ hx x rfl
  obtain ⟨B, hB⟩ := (le_mk_iff_exists_set (α := K) (c := a)).1 (hK ▸ ha.le)
  obtain ⟨t, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ :=
    (((((hrsmall.and hguess).and hcompl).and hcompln).and hcompl2).and (hr B (hB ▸ ha))).exists
  have hle : a ≤ #(r t) := hB ▸ mk_le_mk_of_subset h6
  refine ⟨#(r t), hle, h1, measurable_of_family (ha0.trans_le hle)
    {B | ∃ X : Set K, X ∈ W ∧ Sum.inr X ∈ t ∧ B = {x | x.1 ∈ X}} ?_ ?_ ?_⟩
  · intro C
    obtain ⟨X, hX, hX2⟩ := h2 (Subtype.val '' C)
    have hC : C = {x : r t | x.1 ∈ X} := by
      ext x
      have := hX2 x.1 x.2
      simpa using this
    rcases W.mem_or_compl_mem X with hw | hw
    · exact Or.inl ⟨X, hw, hX, hC⟩
    · refine Or.inr ⟨Xᶜ, hw, h5 X hX, ?_⟩
      rw [hC]; rfl
  · intro x
    refine ⟨{x.1}ᶜ, hp _, h4 _ x.2, ?_⟩
    ext y
    simp [Subtype.ext_iff]
  · intro 𝓕 hF hF2
    have : ∀ C : 𝓕, ∃ X : Set K, X ∈ W ∧ Sum.inr X ∈ t ∧ C.1 = {x | x.1 ∈ X} := fun C => hF C.2
    choose X hX using this
    obtain ⟨x, hx, hx2⟩ := h3 (Set.range X) (by
      rintro _ ⟨C, rfl⟩; exact ⟨(hX C).1, (hX C).2.1⟩) (mk_range_le.trans_lt hF2)
    refine ⟨⟨x, hx⟩, fun C hC => ?_⟩
    have := (hX ⟨C, hC⟩).2.2
    simp only at this
    rw [this]
    exact hx2 _ ⟨_, rfl⟩

end

lemma unbounded_of_sc {k : Cardinal.{u}} (h : Supercompact k) : UnboundedBelow Measurable k := by
  intro a ha
  have h1 : 2 ^ max a ℵ₀ < k := strong_limit (sc_measurable h) _ (max_lt ha h.1)
  have h2 : max a ℵ₀ < 2 ^ max a ℵ₀ := cantor _
  obtain ⟨m, h3, h4, h5⟩ := reflect h _ h1 ((le_max_right _ _).trans_lt h2)
  exact ⟨m, ((le_max_left _ _).trans_lt h2).trans_le h3, h4, h5⟩

/-- A strongly compact cardinal is measurable. -/
lemma strongly_measurable {k : Cardinal.{u}} (h : StronglyCompact k) : Measurable k := by
  have hr := h.2.1
  let K : Type u := k.out
  have hK : #K = k := by simp [K]
  let F : Filter K := Filter.cocardinal K hr
  have hF : F.NeBot := ⟨fun h0 => by
    have h1 : (∅ : Set K) ∈ F := h0 ▸ Filter.mem_bot
    rw [Filter.mem_cocardinal, Set.compl_empty, mk_univ, hK] at h1
    exact lt_irrefl _ h1⟩
  obtain ⟨U, hU, hU2⟩ := h.2.2 K F hF inferInstance
  refine ⟨h.1, K, U, hK, hU2, fun x hx => ?_⟩
  have : {x}ᶜ ∈ U := hU (by
    rw [Filter.mem_cocardinal, compl_compl, mk_singleton]
    exact one_lt_aleph0.trans h.1)
  exact (Ultrafilter.compl_mem_iff_notMem.1 this) hx

lemma menas {k : Cardinal.{u}} (h : Measurable k) (hu : UnboundedBelow StronglyCompact k) :
    StronglyCompact k := by
  obtain ⟨h0, X, W, hX, hW, hp⟩ := h
  refine ⟨h0, measurable_regular ⟨h0, X, W, hX, hW, hp⟩, fun S F hF hc => ?_⟩
  -- index the cardinals below k by the points of X
  let K : Type u := k.ord.ToType
  have hK : #K = k := by simp [K]
  obtain ⟨e⟩ := Cardinal.eq.1 (hX.trans hK.symm)
  have hIio : ∀ x : K, #(Set.Iio x) < k := fun x => by
    simpa [K] using mk_Iio_lt x (by simp [K])
  have : ∀ x : X, ∃ V : Ultrafilter S, (V : Filter S) ≤ F ∧
      ∃ m, #(Set.Iio (e x)) < m ∧ CardinalInterFilter (V : Filter S) m := by
    intro x
    obtain ⟨m, h1, h2, h3⟩ := hu _ (hIio (e x))
    obtain ⟨V, hV, hV2⟩ := h3.2.2 S F hF (CardinalInterFilter.of_cardinalInterFilter_of_le F h2.le)
    exact ⟨V, hV, m, h1, hV2⟩
  choose V hV m hm hV2 using this
  -- almost all x have many predecessors
  have hlarge : ∀ c < k, ∀ᶠ x in (W : Filter X), c ≤ #(Set.Iio (e x)) := by
    intro c hck
    -- the bad points form a set of size at most c
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have hlt : c.ord < Ordinal.type (α := K) (· < ·) := by
      have : Ordinal.type (α := K) (· < ·) = k.ord := Ordinal.type_toType _
      rw [this]
      exact ord_lt_ord.2 hck
    let b0 : K := Ordinal.enum (α := K) (· < ·) ⟨c.ord, hlt⟩
    have hb0 : #(Set.Iio b0) = c := by
      have e1 : Ordinal.typein (α := K) (· < ·) b0 = c.ord := Ordinal.typein_enum _ hlt
      have e2 := Ordinal.card_typein (r := ((· < ·) : K → K → Prop)) b0
      rw [e1, card_ord] at e2
      exact e2.symm
    have hsub : ∀ x, ¬ c ≤ #(Set.Iio (e x)) → e x ∈ Set.Iio b0 := by
      intro x hx
      by_contra hx2
      exact hx (hb0 ▸ mk_le_mk_of_subset (Set.Iio_subset_Iio (not_lt.1 hx2)))
    have h1 := inter_mem hW (I := Set.Iio b0) (hb0 ▸ hck) (fun b => {e.symm b.1}ᶜ)
        (fun b => Ultrafilter.compl_mem_iff_notMem.2 (hp _))
    obtain ⟨x, hx1, hx2⟩ := (hcon.and h1).exists
    have := (Set.mem_iInter.1 hx2) ⟨e x, hsub x hx1⟩
    exact this (by simp)
  let G : Filter S :=
    { sets := {B | ∀ᶠ x in (W : Filter X), B ∈ V x}
      univ_sets := Filter.Eventually.of_forall fun x => Filter.univ_mem
      sets_of_superset := fun {B C} hB hBC => Filter.Eventually.mono hB fun x hx =>
        Filter.mem_of_superset hx hBC
      inter_sets := fun {B C} hB hC => (Filter.Eventually.and hB hC).mono fun x hx =>
        Filter.inter_mem hx.1 hx.2 }
  have hG : ∀ B, Bᶜ ∉ G ↔ B ∈ G := by
    intro B
    have : Bᶜ ∈ G ↔ ¬ B ∈ G := by
      change (∀ᶠ x in (W : Filter X), Bᶜ ∈ V x) ↔ ¬ ∀ᶠ x in (W : Filter X), B ∈ V x
      rw [← Ultrafilter.eventually_not]
      simp only [Ultrafilter.compl_mem_iff_notMem]
    rw [this, not_not]
  refine ⟨Ultrafilter.ofComplNotMemIff G hG, fun B hB => ?_, ⟨fun 𝓕 h1 h2 => ?_⟩⟩
  · exact Filter.Eventually.of_forall (f := (W : Filter X)) (p := fun x => B ∈ V x) fun x => hV x hB
  · have h3 : ∀ᶠ x in (W : Filter X), ∀ B ∈ 𝓕, B ∈ V x := by
      have := inter_mem hW (I := 𝓕) h1 (fun B => {x | B.1 ∈ V x}) (fun B => h2 _ B.2)
      refine Filter.mem_of_superset this fun x hx B hB => ?_
      exact (Set.mem_iInter.1 hx) ⟨B, hB⟩
    have h4 : ∀ᶠ x in (W : Filter X), ⋂₀ 𝓕 ∈ V x := by
      filter_upwards [h3, hlarge _ h1] with x hx1 hx2
      exact (hV2 x).cardinal_sInter_mem 𝓕 (hx2.trans_lt (hm x)) hx1
    exact h4

theorem mainT : type_of% @OMA.S_mo_239154.main := by
  intro k
  refine ⟨fun h => ⟨sc_strongly h, sc_measurable h, unbounded_of_sc h⟩, fun h hu => ⟨menas h hu, ?_⟩⟩
  intro a ha
  obtain ⟨m, h1, h2, h3⟩ := hu a ha
  exact ⟨m, h1, h2, strongly_measurable h3⟩

end OMA.P_mo_239154

theorem OMA.solution : type_of% @OMA.S_mo_239154.main :=
  OMA.P_mo_239154.mainT
