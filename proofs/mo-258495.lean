import OMAStatements.S_mo_258495

/-!
Source: https://mathoverflow.net/questions/258495
Credit: @Kay0k1

A complete ultrafilter on θ and a minimal unbounded function g for it: the limit points of C (g i) for
almost all i form an unbounded set, and the union of the C β over this set is a thread.
-/

open Cardinal Order

namespace OMA.S_mo_258495

universe u

lemma LimPt.isSuccLimit {S : Set Ordinal.{u}} {β : Ordinal.{u}} (h : LimPt S β) : IsSuccLimit β := by
  refine ⟨fun hm => h.1 (isMin_iff_eq_bot.1 hm), isSuccPrelimit_of_succ_lt fun ξ hξ => ?_⟩
  obtain ⟨η, _, h1, h2⟩ := h.2 ξ hξ
  exact (succ_le_of_lt h1).trans_lt h2

lemma LimPt.mono {S S' : Set Ordinal.{u}} {β : Ordinal.{u}} (h : LimPt S β)
    (hS : ∀ ξ ∈ S, ξ < β → ξ ∈ S') : LimPt S' β :=
  ⟨h.1, fun ξ hξ => by
    obtain ⟨η, h1, h2, h3⟩ := h.2 ξ hξ
    exact ⟨η, hS η h1 h3, h2, h3⟩⟩

/-- `g` is unbounded below `δ` modulo `U`. -/
def Unb {I : Type u} (U : Ultrafilter I) (δ : Ordinal.{u}) (g : I → Ordinal.{u}) : Prop :=
  ∀ α < δ, {i | α ≤ g i} ∈ U

lemma exists_min {I : Type u} (U : Ultrafilter I) [CountableInterFilter (U : Filter I)]
    (δ : Ordinal.{u}) {v : I → Ordinal.{u}} (hv : Unb U δ v) :
    ∃ g, Unb U δ g ∧ ∀ f, Unb U δ f → {i | f i < g i} ∉ U := by
  by_contra hcon
  have h1 : ∀ g : {g // Unb U δ g}, ∃ f : {g // Unb U δ g}, {i | f.1 i < g.1 i} ∈ U := by
    rintro ⟨g, hg⟩
    by_contra h2
    exact hcon ⟨g, hg, fun f hf hfg => h2 ⟨⟨f, hf⟩, hfg⟩⟩
  choose n hn using h1
  let s : ℕ → {g // Unb U δ g} := fun m => Nat.rec ⟨v, hv⟩ (fun _ g => n g) m
  have hs : ∀ m, {i | (s (m + 1)).1 i < (s m).1 i} ∈ (U : Filter I) := fun m => hn (s m)
  have h3 : (⋂ m, {i | (s (m + 1)).1 i < (s m).1 i}) ∈ (U : Filter I) := countable_iInter_mem.2 hs
  obtain ⟨i, hi⟩ := U.neBot.nonempty_of_mem h3
  exact not_strictAnti_of_wellFoundedLT (fun m => (s m).1 i)
    (strictAnti_nat_of_succ_lt fun m => Set.mem_iInter.1 hi m)

/-- The thread. -/
lemma thread {κ θ : Cardinal.{u}} (hκ : StronglyCompact κ) (hθ : θ.IsRegular) (hκθ : κ ≤ θ)
    {C : Ordinal.{u} → Set Ordinal.{u}} (hC : Coherent θ.ord C) : ∃ E, Thread θ.ord C E := by
  have hlim : IsSuccLimit θ.ord := isSuccLimit_ord hθ.aleph0_le
  have hω : ℵ₀ < θ := hκ.2.1.trans_le hκθ
  -- the ultrafilter
  let I := θ.ord.ToType
  let v : I → Ordinal.{u} := fun i => (Ordinal.ToType.mk.symm i).1
  have hvsurj : ∀ α < θ.ord, ∃ i, v i = α := fun α hα =>
    ⟨Ordinal.ToType.mk ⟨α, hα⟩, by simp [v]⟩
  have hvlt : ∀ i, v i < θ.ord := fun i => (Ordinal.ToType.mk.symm i).2
  let F : Filter I :=
    { sets := {S | ∃ α < θ.ord, ∀ i, α ≤ v i → i ∈ S}
      univ_sets := ⟨0, hlim.bot_lt, fun _ _ => trivial⟩
      sets_of_superset := by
        rintro S S' ⟨α, hα, h⟩ hS
        exact ⟨α, hα, fun i hi => hS (h i hi)⟩
      inter_sets := by
        rintro S S' ⟨α, hα, h⟩ ⟨β, hβ, h'⟩
        exact ⟨max α β, max_lt hα hβ, fun i hi =>
          ⟨h i ((le_max_left _ _).trans hi), h' i ((le_max_right _ _).trans hi)⟩⟩ }
  have hF : ∀ S : Set I, S ∈ F ↔ ∃ α < θ.ord, ∀ i, α ≤ v i → i ∈ S := fun S => Iff.rfl
  have hF1 : F.NeBot := by
    refine ⟨fun hb => ?_⟩
    have h2 : (∅ : Set I) ∈ F := by
      rw [hb]
      exact Filter.mem_bot
    obtain ⟨α, hα, h3⟩ := (hF _).1 h2
    obtain ⟨i, hi⟩ := hvsurj α hα
    exact h3 i hi.ge
  have hF2 : CardinalInterFilter F κ := by
    refine ⟨fun S hS h3 => ?_⟩
    have h4 : ∀ s : S, ∃ α < θ.ord, ∀ i, α ≤ v i → i ∈ s.1 := fun s => (hF _).1 (h3 s.1 s.2)
    choose a ha ha' using h4
    refine (hF _).2 ⟨iSup a, Ordinal.iSup_lt_of_lt_cof (by
      rw [hθ.cof_ord]; exact hS.trans_le hκθ) ha, fun i hi => Set.mem_sInter.2 fun s hs => ?_⟩
    exact ha' ⟨s, hs⟩ i ((Ordinal.le_iSup a ⟨s, hs⟩).trans hi)
  obtain ⟨U, hU, hU'⟩ := hκ.2.2 I F hF1 hF2
  haveI : CountableInterFilter (U : Filter I) :=
    CardinalInterFilter.toCountableInterFilter (U : Filter I) hκ.2.1
  have hv : Unb U θ.ord v := fun α hα => hU ((hF _).2 ⟨α, hα, fun i hi => hi⟩)
  obtain ⟨g, hg, hmin⟩ := exists_min U θ.ord hv
  -- functions below g are bounded
  have bdd : ∀ f : I → Ordinal.{u}, {i | f i < g i} ∈ U → ∃ α < θ.ord, {i | f i < α} ∈ U := by
    intro f hf
    by_contra h2
    refine hmin f (fun α hα => ?_) hf
    by_contra h3
    refine h2 ⟨α, hα, ?_⟩
    have h4 := Ultrafilter.compl_mem_iff_notMem.2 h3
    refine Filter.mem_of_superset h4 fun i hi => ?_
    have h5 : ¬ α ≤ f i := hi
    exact not_le.1 h5
  have hgθ : {i | g i < θ.ord} ∈ U := by
    have h3 := Ultrafilter.compl_mem_iff_notMem.2 (hmin v hv)
    refine Filter.mem_of_superset h3 fun i hi => ?_
    have h4 : ¬ v i < g i := hi
    exact (not_lt.1 h4).trans_lt (hvlt i)
  have hglim : {i | IsSuccLimit (g i)} ∈ U := by
    by_contra h2
    have h3 := Ultrafilter.compl_mem_iff_notMem.2 h2
    classical
    let f : I → Ordinal.{u} := fun i => if h : ∃ a, succ a = g i then h.choose else 0
    have h4 : ∀ i, 1 ≤ g i → ¬ IsSuccLimit (g i) → succ (f i) = g i := by
      intro i h1 hi
      rcases Ordinal.zero_or_succ_or_isSuccLimit (g i) with h5 | h5 | h5
      · rw [h5] at h1
        exact absurd h1 (by simp)
      · have h6 : ∃ a, succ a = g i := h5
        simp only [f, dif_pos h6]
        exact h6.choose_spec
      · exact absurd h5 hi
    have h1 : (1 : Ordinal.{u}) < θ.ord := by
      have := hlim.succ_lt hlim.bot_lt
      simpa using this
    have h5 : {i | succ (f i) = g i} ∈ U :=
      Filter.mem_of_superset (Filter.inter_mem (hg 1 h1) h3) fun i hi => h4 i hi.1 hi.2
    obtain ⟨α, hα, h6⟩ := bdd f (Filter.mem_of_superset h5 fun i hi => by
      change f i < g i
      rw [← show succ (f i) = g i from hi]
      exact lt_succ _)
    obtain ⟨i, ⟨h7, h8⟩, h9⟩ := U.neBot.nonempty_of_mem
      (Filter.inter_mem (Filter.inter_mem h5 h6) (hg _ (hlim.succ_lt hα)))
    have h10 : succ α ≤ g i := h9
    rw [← show succ (f i) = g i from h7, succ_le_succ_iff] at h10
    exact absurd h8 (not_lt.2 h10)
  have hgood : {i | g i < θ.ord ∧ IsSuccLimit (g i)} ∈ U := Filter.inter_mem hgθ hglim
  -- one step up
  have step : ∀ β < θ.ord, ∃ β' < θ.ord, β < β' ∧ {i | ∃ η ∈ C (g i), β < η ∧ η < β'} ∈ U := by
    intro β hβ
    classical
    let f : I → Ordinal.{u} := fun i => if h : ∃ η ∈ C (g i), β < η then h.choose else 0
    have h1 : {i | f i ∈ C (g i) ∧ β < f i ∧ f i < g i} ∈ U := by
      refine Filter.mem_of_superset (Filter.inter_mem hgood (hg _ (hlim.succ_lt hβ))) ?_
      rintro i ⟨⟨h2, h3⟩, h4⟩
      have h5 := (hC (g i) h2 h3).1
      have h6 : ∃ η ∈ C (g i), β < η := h5.2.1 β ((lt_succ β).trans_le h4)
      have h7 : f i ∈ C (g i) ∧ β < f i := by
        simp only [f, dif_pos h6]
        exact h6.choose_spec
      exact ⟨h7.1, h7.2, h5.1 _ h7.1⟩
    obtain ⟨α, hα, h2⟩ := bdd f (Filter.mem_of_superset h1 fun i hi => hi.2.2)
    refine ⟨max α (succ β), max_lt hα (hlim.succ_lt hβ), (lt_succ β).trans_le (le_max_right _ _),
      Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_⟩
    rintro i ⟨h3, h4⟩
    exact ⟨f i, h3.1, h3.2.1, lt_of_lt_of_le h4 (le_max_left _ _)⟩
  let D : Set Ordinal.{u} := {β | β < θ.ord ∧ {i | LimPt (C (g i)) β} ∈ U}
  have hD : ∀ β < θ.ord, ∃ β' ∈ D, β < β' := by
    intro β hβ
    choose! n hn1 hn2 hn3 using step
    let b : ℕ → Ordinal.{u} := fun m => Nat.rec β (fun _ x => n x) m
    have hb : ∀ m, b m < θ.ord := by
      intro m
      induction m with
      | zero => exact hβ
      | succ m ih => exact hn1 _ ih
    have hb1 : ∀ m, b m < b (m + 1) := fun m => hn2 _ (hb m)
    let c : ULift.{u} ℕ → Ordinal.{u} := fun m => b m.down
    have hc : ∀ m, b m ≤ iSup c := fun m => Ordinal.le_iSup c ⟨m⟩
    have hsup : iSup c < θ.ord := by
      refine Ordinal.iSup_lt_of_lt_cof ?_ fun m => hb m.down
      rw [hθ.cof_ord, mk_uLift, mk_nat, lift_aleph0]
      exact hω
    refine ⟨iSup c, ⟨hsup, ?_⟩, (hb1 0).trans_le (hc 1)⟩
    have h1 : (⋂ m, {i | ∃ η ∈ C (g i), b m < η ∧ η < b (m + 1)}) ∈ (U : Filter I) :=
      countable_iInter_mem.2 fun m => hn3 _ (hb m)
    refine Filter.mem_of_superset h1 fun i hi => ⟨?_, fun ξ hξ => ?_⟩
    · exact (((zero_le (a := b 0)).trans_lt (hb1 0)).trans_le (hc 1)).ne'
    · obtain ⟨m, hm⟩ := (Ordinal.lt_iSup_iff).1 hξ
      obtain ⟨η, h2, h3, h4⟩ := Set.mem_iInter.1 hi m.down
      exact ⟨η, h2, lt_trans hm h3, h4.trans_le (hc (m.down + 1))⟩
  -- coherence of the C β, β ∈ D
  have hcoh : ∀ β ∈ D, ∀ β' ∈ D, β ≤ β' → C β = C β' ∩ Set.Iio β := by
    intro β hβ β' hβ' hle
    obtain ⟨i, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, h5⟩ := U.neBot.nonempty_of_mem
      (Filter.inter_mem (Filter.inter_mem hβ.2 hβ'.2)
        (Filter.inter_mem hgood (hg _ (hlim.succ_lt hβ'.1))))
      |>.imp fun i hi => (⟨⟨⟨hi.1.1, hi.1.2⟩, hi.2.1⟩, hi.2.2⟩ :
        ((LimPt (C (g i)) β ∧ LimPt (C (g i)) β') ∧ (g i < θ.ord ∧ IsSuccLimit (g i))) ∧
          succ β' ≤ g i)
    have h6 : β' < g i := (lt_succ β').trans_le h5
    have h7 := (hC (g i) h3 h4).2
    rw [h7 β (hle.trans_lt h6) h1, h7 β' h6 h2, Set.inter_assoc,
      Set.Iio_inter_Iio, min_eq_right hle]
  have hDlim : ∀ β ∈ D, IsSuccLimit β := by
    intro β hβ
    obtain ⟨i, hi⟩ := U.neBot.nonempty_of_mem hβ.2
    exact hi.isSuccLimit
  let E : Set Ordinal.{u} := {ξ | ∃ β ∈ D, ξ ∈ C β}
  have hE : ∀ β ∈ D, E ∩ Set.Iio β = C β := by
    intro β hβ
    ext ξ
    constructor
    · rintro ⟨⟨β', hβ', h1⟩, h2⟩
      rcases le_total β β' with h3 | h3
      · rw [hcoh β hβ β' hβ' h3]
        exact ⟨h1, h2⟩
      · rw [hcoh β' hβ' β hβ h3] at h1
        exact h1.1
    · intro h1
      exact ⟨⟨β, hβ, h1⟩, (hC β hβ.1 (hDlim β hβ)).1.1 ξ h1⟩
  have hEl : ∀ β < θ.ord, LimPt E β → β ∈ E ∧ C β = E ∩ Set.Iio β := by
    intro β hβ h1
    obtain ⟨β', hβ', h2⟩ := hD β hβ
    have h3 := hE β' hβ'
    have h4 : LimPt (C β') β := h1.mono fun ξ h5 h6 => by
      rw [← h3]
      exact ⟨h5, h6.trans h2⟩
    have h5 := hC β' hβ'.1 (hDlim β' hβ')
    refine ⟨⟨β', hβ', h5.1.2.2 β h2 h4⟩, ?_⟩
    rw [h5.2 β h2 h4, ← h3, Set.inter_assoc, Set.Iio_inter_Iio, min_eq_right h2.le]
  refine ⟨E, ⟨?_, ?_, fun β hβ h1 => (hEl β hβ h1).1⟩, fun β hβ h1 => (hEl β hβ h1).2⟩
  · rintro ξ ⟨β, hβ, h1⟩
    exact ((hC β hβ.1 (hDlim β hβ)).1.1 ξ h1).trans hβ.1
  · intro ξ hξ
    obtain ⟨β, hβ, h1⟩ := hD ξ hξ
    obtain ⟨η, h2, h3⟩ := (hC β hβ.1 (hDlim β hβ)).1.2.1 ξ h1
    exact ⟨η, ⟨β, hβ, h2⟩, h3⟩

/-- A thread through a sequence of length `μ⁺` has initial segments of order type above `μ`. -/
lemma no_short {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) {C : Ordinal.{u} → Set Ordinal.{u}}
    {E : Set Ordinal.{u}} (hE : Thread (succ μ).ord C E)
    (hC : ∀ α < (succ μ).ord, IsSuccLimit α → OrderTypeLE (C α) μ.ord) : False := by
  have hreg : (succ μ).IsRegular := isRegular_succ hμ
  have hlim : IsSuccLimit (succ μ).ord := isSuccLimit_ord hreg.aleph0_le
  have hsup : ∀ (Z : Type u) (f : Z → Ordinal.{u}), #Z < succ μ → (∀ z, f z < (succ μ).ord) →
      iSup f < (succ μ).ord := fun Z f hZ hf =>
    Ordinal.iSup_lt_of_lt_cof (by rwa [hreg.cof_ord]) hf
  -- limit points of E are unbounded
  have hl : ∀ ξ < (succ μ).ord, ∃ β < (succ μ).ord, ξ < β ∧ LimPt E β := by
    intro ξ hξ
    choose! n hn1 hn2 using hE.1.2.1
    let b : ℕ → Ordinal.{u} := fun m => Nat.rec ξ (fun _ x => n x) m
    have hb : ∀ m, b m < (succ μ).ord := by
      intro m
      induction m with
      | zero => exact hξ
      | succ m ih => exact hE.1.1 _ (hn1 _ ih)
    have hb1 : ∀ m, b m < b (m + 1) := fun m => hn2 _ (hb m)
    let c : ULift.{u} ℕ → Ordinal.{u} := fun m => b m.down
    have hc : ∀ m, b m ≤ iSup c := fun m => Ordinal.le_iSup c ⟨m⟩
    refine ⟨iSup c, hsup _ c ?_ fun m => hb _, (hb1 0).trans_le (hc 1), ?_, fun ζ hζ => ?_⟩
    · rw [mk_uLift, mk_nat, lift_aleph0]
      exact hμ.trans_lt (lt_succ μ)
    · exact (((zero_le (a := b 0)).trans_lt (hb1 0)).trans_le (hc 1)).ne'
    · obtain ⟨m, hm⟩ := (Ordinal.lt_iSup_iff).1 hζ
      exact ⟨b (m.down + 1), hn1 _ (hb _), lt_trans hm (hb1 _), (hb1 (m.down + 1)).trans_le (hc (m.down + 1 + 1))⟩
  -- all proper initial segments of E have order type at most μ
  let P : Ordinal.{u} → Ordinal.{u} → Prop := fun ξ ζ =>
    ∃ f : Ordinal.{u} → Ordinal.{u}, StrictMonoOn f (E ∩ Set.Iic ξ) ∧ f ξ = ζ
  have hP : ∀ ξ ∈ E, ∃ ζ < μ.ord, P ξ ζ := by
    intro ξ hξ
    obtain ⟨β, h1, h2, h3⟩ := hl ξ (hE.1.1 ξ hξ)
    obtain ⟨f, hf, hf'⟩ := hC β h1 h3.isSuccLimit
    rw [hE.2 β h1 h3] at hf hf'
    exact ⟨f ξ, hf' ξ ⟨hξ, h2⟩, f, hf.mono fun x hx => ⟨hx.1, lt_of_le_of_lt hx.2 h2⟩, rfl⟩
  let r : Ordinal.{u} → Ordinal.{u} := fun ξ => sInf {ζ | P ξ ζ}
  have hr : ∀ ξ ∈ E, P ξ (r ξ) := fun ξ hξ => by
    obtain ⟨ζ, _, h⟩ := hP ξ hξ
    exact csInf_mem (s := {ζ | P ξ ζ}) ⟨ζ, h⟩
  have hrlt : ∀ ξ ∈ E, r ξ < μ.ord := fun ξ hξ => by
    obtain ⟨ζ, h1, h⟩ := hP ξ hξ
    exact (csInf_le' (s := {ζ | P ξ ζ}) h).trans_lt h1
  have hrmono : ∀ ξ ∈ E, ∀ ξ' ∈ E, ξ < ξ' → r ξ < r ξ' := by
    intro ξ hξ ξ' hξ' hlt
    obtain ⟨f, hf, hf'⟩ := hr ξ' hξ'
    have h1 : P ξ (f ξ) := ⟨f, hf.mono fun x hx => ⟨hx.1, le_trans hx.2 hlt.le⟩, rfl⟩
    refine (csInf_le' (s := {ζ | P ξ ζ}) h1).trans_lt ?_
    rw [← hf']
    exact hf ⟨hξ, hlt.le⟩ ⟨hξ', le_refl ξ'⟩ hlt
  -- so E has size at most μ
  classical
  let q : μ.ord.ToType → Ordinal.{u} := fun i =>
    if h : ∃ ξ ∈ E, r ξ = (Ordinal.ToType.mk.symm i).1 then h.choose else 0
  have hq : ∀ ξ ∈ E, ∃ i, q i = ξ := by
    intro ξ hξ
    refine ⟨Ordinal.ToType.mk ⟨r ξ, hrlt ξ hξ⟩, ?_⟩
    have h : ∃ ξ' ∈ E, r ξ' =
        (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨r ξ, hrlt ξ hξ⟩)).1 := ⟨ξ, hξ, by simp⟩
    have h1 : q (Ordinal.ToType.mk ⟨r ξ, hrlt ξ hξ⟩) = h.choose := dif_pos h
    have h2 := h.choose_spec
    rw [← h1] at h2
    have h3 : r (q (Ordinal.ToType.mk ⟨r ξ, hrlt ξ hξ⟩)) = r ξ := by
      rw [h2.2]
      simp
    rcases lt_trichotomy (q (Ordinal.ToType.mk ⟨r ξ, hrlt ξ hξ⟩)) ξ with h4 | h4 | h4
    · exact absurd h3 (hrmono _ h2.1 _ hξ h4).ne
    · exact h4
    · exact absurd h3 (hrmono _ hξ _ h2.1 h4).ne'
  have hq1 : ∀ i, q i < (succ μ).ord := by
    intro i
    by_cases h : ∃ ξ ∈ E, r ξ = (Ordinal.ToType.mk.symm i).1
    · have h1 : q i = h.choose := dif_pos h
      rw [h1]
      exact hE.1.1 _ h.choose_spec.1
    · have h1 : q i = 0 := dif_neg h
      rw [h1]
      exact hlim.bot_lt
  have h1 : iSup q < (succ μ).ord := hsup _ q (by rw [mk_ord_toType]; exact lt_succ μ) hq1
  obtain ⟨η, h2, h3⟩ := hE.1.2.1 _ h1
  obtain ⟨i, hi⟩ := hq η h2
  exact absurd (Ordinal.le_iSup q i) (not_le.2 (hi ▸ h3))

end OMA.S_mo_258495

open OMA.S_mo_258495

theorem OMA.solution : type_of% @OMA.S_mo_258495.main := by
  intro κ hκ
  refine ⟨fun θ hθ hκθ h => ?_, fun μ hμ h => ?_⟩
  · obtain ⟨C, hC, hno⟩ := h
    exact hno (thread hκ hθ hκθ hC)
  · obtain ⟨C, hC, hC'⟩ := h
    have h0 : ℵ₀ ≤ μ := hκ.2.1.le.trans hμ
    obtain ⟨E, hE⟩ := thread hκ (isRegular_succ h0) (hμ.trans (le_succ μ)) hC
    exact no_short h0 hE hC'
