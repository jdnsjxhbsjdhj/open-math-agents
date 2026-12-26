import OMAStatements.S_mo_407424

namespace Cofinal

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Filter Set Cardinal OMA.S_mo_407424

/-- Representatives of the ultrapower of `(ℕ, <)` inside the `V`-side
structures. Relations are transported as vectors, so only one vector
identity is checked by cases. -/
private lemma representatives {U V : Ultrafilter ℕ} (h : Below U V) :
    ∃ (M : ℕ → Type) (r : ∀ i, M i → M i → Prop) (F : (ℕ → ℕ) → ∀ i, M i),
      (∀ f g, (∀ᶠ n in (U : Filter ℕ), f n < g n) ↔
        ∀ᶠ n in (V : Filter ℕ), r n (F f n) (F g n)) ∧
      (∀ z : ∀ i, M i, ∃ f, ∀ᶠ n in (V : Filter ℕ), F f n = z n) := by
  let _ := @orderStructure ℕ ⟨(·<·)⟩
  obtain ⟨M,_,_,⟨e⟩⟩ := h .order fun _ => ℕ
  let F (f : ℕ → ℕ) := Quotient.out (e ⟦f⟧)
  have he (f : ℕ → ℕ) : e ⟦f⟧ = ⟦F f⟧ := (Quotient.out_eq _).symm
  refine ⟨M,fun _ a b => RelMap (L := .order) leSymb ![a,b],F,fun f g => ?_,fun z => ?_⟩
  · refine .trans ?_ ((e.map_rel leSymb fun j => ⟦![f,g] j⟧).symm.trans ?_)
    · exact Iff.symm (relMap_quotient_mk' _ _ _)
    rw [show ⇑e ∘ (fun j => ⟦![f,g] j⟧) = fun j => ⟦F (![f,g] j)⟧ from funext fun j => he _]
    refine Iff.trans (relMap_quotient_mk' _ _ _) (eventually_congr (.of_forall fun n => iff_of_eq ?_))
    congr 1
    ext j
    fin_cases j <;> rfl
  obtain ⟨⟨f⟩,hx⟩ := e.surjective ⟦z⟧
  exact ⟨f,Quotient.exact ((he f).symm.trans hx)⟩

private lemma initial {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ cofinite)
    (p : ℕ → ℕ → Prop) (h : ∀ i, ∀ᶠ n in (V : Filter ℕ), p n i) :
    ∃ d : ℕ → ℕ, Tendsto d (V : Filter ℕ) atTop ∧ ∀ n k, k < d n → p n k := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun k => ∀ j < k, p n j) n, tendsto_atTop.2 fun b => ?_,
    fun n => Nat.findGreatest_spec (P := fun k => ∀ j < k, p n j) n.zero_le
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  rw [Nat.cofinite_eq_atTop] at hV
  filter_upwards [(eventually_all_finite (finite_Iio b)).2 fun i _ => h i,
    (eventually_ge_atTop b).filter_mono hV] with n hn hn'
  exact Nat.le_findGreatest hn' hn

private lemma above {U : Ultrafilter ℕ} {f : ℕ → ℕ} :
    Tendsto f (U : Filter ℕ) atTop ↔ ∀ k : ℕ, ∀ᶠ n in (U : Filter ℕ), k < f n :=
  ⟨fun h k => h.eventually (eventually_gt_atTop k),
    fun h => tendsto_atTop.2 fun k => (h k).mono fun _ e => e.le⟩

/-- We only need one instance of the preorder, for the natural number
order. Take representatives of the standard elements on the V side.
At each coordinate inspect a finite initial segment on which these
representatives are correctly ordered. The lengths can tend to infinity
modulo V, even if the individual factors are not linear orders. -/
private lemma transfer (U V : Ultrafilter ℕ) (_hU : (U : Filter ℕ) ≤ cofinite)
    (hV : (V : Filter ℕ) ≤ cofinite) (h : Below U V) (I : Type) :
    HasBound U I ↔ HasBound V I := by
  obtain ⟨M,r,F,hr,hs⟩ := representatives h
  let c (k : ℕ) := F fun _ => k
  have he (f : ℕ → ℕ) (hf : Tendsto f (U : Filter ℕ) atTop) :
      ∃ d : ℕ → ℕ, Tendsto d (V : Filter ℕ) atTop ∧ ∀ n k, k < d n → r n (c k n) (F f n) :=
    initial hV _ fun k => (hr _ _).1 (above.1 hf k)
  have horder (k : ℕ) : ∀ᶠ n in (V : Filter ℕ), ∀ j ∈ Iio k, r n (c j n) (c k n) :=
    (eventually_all_finite (finite_Iio k)).2 fun j hj => (hr _ _).1 (.of_forall fun _ => hj)
  obtain ⟨L,hL,hgood⟩ := initial hV _ horder
  have liftSmall (g : ℕ → ℕ) (hg : Tendsto g (V : Filter ℕ) atTop) :
      ∃ f, Tendsto f (U : Filter ℕ) atTop ∧ ∀ᶠ n in (V : Filter ℕ), ∃ k < g n, F f n = c k n := by
    obtain ⟨f,hf⟩ := hs fun n => c (min (g n) (L n) - 1) n
    refine ⟨f,above.2 fun i => (hr _ _).2 ?_,?_⟩
    · filter_upwards [hf,above.1 hg (i+1),above.1 hL (i+1)] with n hn h₁ h₂
      rw [hn]
      exact hgood n _ (by omega) i (mem_Iio.2 (by omega))
    filter_upwards [hf,above.1 hg 0] with n hn h₁
    exact ⟨_,by omega,hn⟩
  constructor
  · intro hu g hg
    choose f hf hk using fun i => liftSmall (g i) (hg i)
    obtain ⟨b,hb,hb'⟩ := hu f hf
    obtain ⟨d,hd,hd'⟩ := he b hb
    refine ⟨d,hd,fun i => ?_⟩
    have H : ∀ᶠ n in (V : Filter ℕ), ¬ r n (F (f i) n) (F b n) := by
      rw [Ultrafilter.eventually_not, ← hr]
      exact fun h' => (h'.and (hb' i)).exists.elim fun _ h => lt_asymm h.1 h.2
    filter_upwards [H,hk i] with n hn ⟨k,hk',he'⟩
    exact (le_of_not_gt fun hlt => hn (he' ▸ hd' n _ hlt)).trans_lt hk'
  intro hv f hf
  choose d hd hd' using fun i => he (f i) (hf i)
  obtain ⟨g,hg,hg'⟩ := hv d hd
  obtain ⟨b,hb,hk⟩ := liftSmall g hg
  refine ⟨b,hb,fun i => (hr _ _).2 ?_⟩
  filter_upwards [hk,hg' i] with n ⟨k,hk',hn⟩ hl
  rw [hn]
  exact hd' i n _ (hk'.trans hl)

/-! Realizing lower cofinalities by independent functions. -/

variable {J : Type}

private def Free (g : J → ℕ → ℕ) : Prop :=
  ∀ s : Set J, s.Finite → ∀ v : J → ℕ, ∃ n, ∀ j ∈ s, g j n = v j

private lemma independent (h : #J ≤ 𝔠) : ∃ g : J → ℕ → ℕ, Free g := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 (h.trans_eq mk_set_nat.symm)
  have : Nonempty (Σ t : Finset ℕ, (t → Prop) → ℕ) := ⟨⟨∅,fun _ => 0⟩⟩
  obtain ⟨d,hd⟩ := exists_surjective_nat (Σ t : Finset ℕ, (t → Prop) → ℕ)
  refine ⟨fun j n => (d n).2 fun i => e j i,fun s hs v => ?_⟩
  have := hs.to_subtype
  have sep (a b : s) : ∃ n, e a n = e b n → a = b := by
    by_contra! h
    exact (h 0).2 (Subtype.ext (e.injective (funext fun n => (h n).1)))
  choose w hw using sep
  let t := (finite_range fun p : s × s => w p.1 p.2).toFinset
  let u (a : s) (k : t) := e a k
  have hu : u.Injective := fun a b hab =>
    hw a b (congrFun hab ⟨w a b,(Set.Finite.mem_toFinset _).2 ⟨(a,b),rfl⟩⟩)
  obtain ⟨n,hn⟩ := hd ⟨t,Function.extend u (fun a => v a) fun _ => 0⟩
  refine ⟨n,fun j hj => ?_⟩
  dsimp only
  rw [hn]
  exact hu.extend_apply (fun a => v a) (fun _ => 0) ⟨j,hj⟩

private def Box (g : J → ℕ → ℕ) (s : Set J) (x n : ℕ) : Prop :=
  ∀ j ∈ s, g j n = g j x

private def Good (g : J → ℕ → ℕ) (D : Filter ℕ) : Prop :=
  ∀ s : Set J, s.Finite → ∀ x, ∃ᶠ n in D, Box g s x n

private lemma maximal_filter (g : J → ℕ → ℕ) :
    ∃ D : Filter ℕ, Minimal (Good g) D := by
  obtain ⟨m,-,hm⟩ := zorn_le_nonempty₀ {D : (Filter ℕ)ᵒᵈ | Good g D} (fun c hc chain y hy => by
    let f : c → Filter ℕ := fun a => a.1
    have : Nonempty c := ⟨⟨y,hy⟩⟩
    have hd : Directed (· ≥ ·) f := fun a b =>
      (chain.total a.2 b.2).elim (fun h => ⟨b,h,le_rfl⟩) fun h => ⟨a,le_rfl,h⟩
    refine ⟨.toDual (iInf f),fun s hs x hx => ?_,fun z hz => iInf_le f ⟨z,hz⟩⟩
    obtain ⟨a,ha⟩ := (mem_iInf_of_directed hd _).1 hx
    exact hc a.2 s hs x ha) ⊥ fun s _ x hx => eventually_top.1 hx x fun _ _ => rfl
  exact ⟨m,hm⟩

/-- At the point x a finite set of coordinates from B forces A modulo D. -/
private def LocalAt (g : J → ℕ → ℕ) (D : Filter ℕ) (B : Set J) (x : ℕ) (A : Set ℕ) : Prop :=
  ∃ s : Set J, s.Finite ∧ s ⊆ B ∧ ∀ᶠ n in D, Box g s x n → n ∈ A

private def Early (g : J → ℕ → ℕ) (D : Filter ℕ) (B : Set J) (A : Set ℕ) : Prop :=
  ∀ x, LocalAt g D univ x A → LocalAt g D B x A

private lemma has_box {g : J → ℕ → ℕ} {D : Filter ℕ} (hm : Minimal (Good g) D)
    {A : Set ℕ} (h : ∃ᶠ n in D, n ∈ A) : ∃ x, LocalAt g D univ x A := by
  by_contra! hn
  have hh : Good g (D ⊓ 𝓟 Aᶜ) := fun s hs x hx => hn x ⟨s,hs,subset_univ _,
    (eventually_inf_principal.1 hx).mono fun n he hb => by_contra fun ha => he ha hb⟩
  exact h ((hm.2 hh inf_le_left).trans inf_le_right (mem_principal_self _))

variable {g : J → ℕ → ℕ} {D : Filter ℕ} {B C : Set J} {x : ℕ} {A A' : Set ℕ}

private lemma LocalAt.mono (h : LocalAt g D B x A) (hBC : B ⊆ C) (hAA' : A ⊆ A') :
    LocalAt g D C x A' := by
  obtain ⟨s,hf,hs,hh⟩ := h
  exact ⟨s,hf,hs.trans hBC,hh.mono fun _ he hb => hAA' (he hb)⟩

private lemma LocalAt.inter (h : LocalAt g D B x A) (h' : LocalAt g D B x A') :
    LocalAt g D B x (A ∩ A') := by
  obtain ⟨s,hf,hs,hh⟩ := h
  obtain ⟨t,ht,hts,h'⟩ := h'
  refine ⟨s ∪ t,hf.union ht,union_subset hs hts,?_⟩
  filter_upwards [hh,h'] with n hn hn' b
  exact ⟨hn fun j hj => b j (Or.inl hj),hn' fun j hj => b j (Or.inr hj)⟩

private lemma of_mem (h : A ∈ D) : Early g D B A :=
  fun _ _ => ⟨∅,finite_empty,empty_subset _,mem_of_superset h fun _ e _ => e⟩

private lemma Early.mono (h : Early g D B A) (hBC : B ⊆ C) : Early g D C A :=
  fun x e => (h x e).mono hBC Subset.rfl

private lemma Early.inter (h : Early g D B A) (h' : Early g D B A') :
    Early g D B (A ∩ A') :=
  fun x e => (h x (e.mono Subset.rfl inter_subset_left)).inter
    (h' x (e.mono Subset.rfl inter_subset_right))

private lemma eq_local (g : J → ℕ → ℕ) (D : Filter ℕ) (x : ℕ) {j : J} (hj : j ∈ B) :
    LocalAt g D B x {n | g j n = g j x} :=
  ⟨{j},finite_singleton _,singleton_subset_iff.mpr hj,
    .of_forall fun _ h => h j (mem_singleton _)⟩

private lemma value_early (hm : Good g D) {j : J} (hj : j ∈ B) (p : ℕ → Prop) :
    Early g D B {n | p (g j n)} := fun x hx => by
  obtain ⟨s,hf,_,hh⟩ := hx.inter (eq_local g D x (mem_univ j))
  obtain ⟨n,hb,hn⟩ := ((hm s hf x).and_eventually hh).exists
  exact (eq_local g D x hj).mono Subset.rfl fun m hm =>
    (congrArg p (Eq.trans hm (Eq.symm (hn hb).2))).mpr (hn hb).1

private lemma compare_early {j : J} (hj : j ∈ B) {f : ℕ → ℕ}
    (hf : ∀ k, Early g D B {n | k < f n}) :
    Early g D B {n | g j n < f n} := fun x hx =>
  ((hf _ x ((hx.inter (eq_local g D x (mem_univ j))).mono Subset.rfl fun _ hn =>
    lt_of_eq_of_lt (Eq.symm hn.2) hn.1)).inter (eq_local g D x hj)).mono Subset.rfl
    fun _ hn => lt_of_eq_of_lt hn.2 hn.1

/-- All the sets forced using only coordinates in B and accepted by V
generate a filter. -/
private def part (g : J → ℕ → ℕ) (D : Filter ℕ) (B : Set J) (V : Ultrafilter ℕ) : Filter ℕ :=
  FilterBasis.filter ⟨{A | A ∈ V ∧ Early g D B A},⟨univ,univ_mem,of_mem univ_mem⟩,
    fun ⟨hA,hE⟩ ⟨hB,hF⟩ => ⟨_,⟨inter_mem hA hB,hE.inter hF⟩,Subset.rfl⟩⟩

private lemma patch (hg : Free g) (hm : Minimal (Good g) D)
    {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ D) {j : J} (hj : j ∉ B) (k : ℕ) :
    ∃ W : Ultrafilter ℕ, (W : Filter ℕ) ≤ part g D B V ∧ {n | g j n = k} ∈ W := by
  classical
  have hp : ∃ᶠ n in part g D B V, g j n = k := frequently_iff.2 fun ⟨A,⟨hA,hE⟩,hs⟩ => by
    obtain ⟨x,hx⟩ := has_box hm
      ((show ∀ᶠ n in (V : Filter ℕ), n ∈ A from hA).frequently.filter_mono hV)
    obtain ⟨s,hf,hsB,hh⟩ := hE x hx
    obtain ⟨y,hy⟩ := hg (insert j s) (hf.insert j) fun i => if i = j then k else g i x
    obtain ⟨n,hb,hn⟩ := ((hm.1 _ (hf.insert j) y).and_eventually hh).exists
    exact ⟨n,hs (hn fun i hi => (hb i (Or.inr hi)).trans ((hy i (Or.inr hi)).trans
      (if_neg fun h : i = j => hj (h ▸ hsB hi)))),
      (hb j (Or.inl rfl)).trans ((hy j (Or.inl rfl)).trans (if_pos rfl))⟩
  obtain ⟨W,hW⟩ := exists_ultrafilter_iff.mpr (frequently_iff_neBot.mp hp)
  exact ⟨W,hW.trans inf_le_left,(hW.trans inf_le_right) (mem_principal_self _)⟩

private lemma extend_stage (hg : Free g) (hm : Minimal (Good g) D)
    {V : Ultrafilter ℕ} (hV : (V : Filter ℕ) ≤ D) {j : J} (hj : j ∉ B) :
    ∃ W : Ultrafilter ℕ, (W : Filter ℕ) ≤ D ∧
      (∀ A, Early g D B A → A ∈ V → A ∈ W) ∧ Tendsto (g j) (W : Filter ℕ) atTop ∧
      (∀ f : ℕ → ℕ, (∀ k, Early g D B {n | k < f n}) →
        Tendsto f (V : Filter ℕ) atTop → ∀ᶠ n in (W : Filter ℕ), g j n < f n) := by
  choose T hT ht using patch hg hm hV hj
  have h (A : Set ℕ) (he : Early g D B A) (ha : A ∈ V) : A ∈ (hyperfilter ℕ).bind T :=
    show ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), A ∈ T k from
      .of_forall fun k => hT k ⟨A,⟨ha,he⟩,Subset.rfl⟩
  refine ⟨_,fun A ha => h A (of_mem ha) (hV ha),h,above.2 fun l => ?_,fun f he hf => ?_⟩
  · show ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ∀ᶠ n in (T k : Filter ℕ), l < g j n
    filter_upwards [(eventually_gt_atTop l).filter_mono Nat.hyperfilter_le_atTop] with k hk
    filter_upwards [ht k] with _ hn
    omega
  show ∀ᶠ k in (hyperfilter ℕ : Filter ℕ), ∀ᶠ n in (T k : Filter ℕ), g j n < f n
  refine .of_forall fun k => ?_
  filter_upwards [ht k,hT k ⟨_,⟨above.1 hf k,he k⟩,Subset.rfl⟩] with _ hn h'
  omega

private abbrev Ext (D : Filter ℕ) := {U : Ultrafilter ℕ // (U : Filter ℕ) ≤ D}

/-- Take an ultrafilter limit along the order. The empty case is used
only at the first stage of the recursion. -/
private lemma limit_exists [NeBot D] {T : Type} [LinearOrder T] (w : T → Ext D) :
    ∃ V : Ext D, ∀ A : Set ℕ, ∀ t : T, (∀ s ≥ t, A ∈ (w s).val) → A ∈ V.val := by
  cases isEmpty_or_nonempty T
  · exact ⟨⟨_,Ultrafilter.of_le D⟩,fun _ t => isEmptyElim t⟩
  let L := Ultrafilter.of (atTop : Filter T)
  exact ⟨⟨L.bind fun t => (w t).val,fun A hA => show ∀ᶠ t in (L : Filter T), A ∈ (w t).val from
    .of_forall fun t => (w t).2 hA⟩,fun A t ht => show ∀ᶠ s in (L : Filter T), A ∈ (w s).val from
    ((eventually_ge_atTop t).mono ht).filter_mono (Ultrafilter.of_le _)⟩

/-- Only countably many coordinates need to be retained. At each natural
number where a finite box forces A, select one such witness. -/
private lemma countable_support (g : J → ℕ → ℕ) (D : Filter ℕ) (A : Set ℕ) :
    ∃ B : Set J, B.Countable ∧ Early g D B A := by
  choose! s hf _ he using fun x (h : LocalAt g D univ x A) => h
  exact ⟨⋃ x ∈ {x | LocalAt g D univ x A}, s x,(to_countable _).biUnion fun x h => (hf x h).countable,
    fun x h => ⟨s x,hf x h,subset_biUnion_of_mem (u := s) h,he x h⟩⟩

variable [LinearOrder J]

private def Supported (g : J → ℕ → ℕ) (D : Filter ℕ) (j : J) (f : ℕ → ℕ) : Prop :=
  ∀ k, Early g D (Iio j) {n | k < f n} ∧ Early g D (Iio j) {n | ¬ k < f n}

private lemma stages [WellFoundedLT J] (hg : Free g) (hm : Minimal (Good g) D) :
    ∃ U : Ultrafilter ℕ,
      (∀ j, Tendsto (g j) (U : Filter ℕ) atTop) ∧
      ∀ j f, Supported g D j f → Tendsto f (U : Filter ℕ) atTop →
        ∀ᶠ n in (U : Filter ℕ), g j n < f n := by
  have : NeBot D := ⟨fun h => hm.1 ∅ finite_empty 0 (by simp [h])⟩
  choose T h1 h2 h3 h4 using fun j (V : Ext D) => extend_stage hg hm V.2 (B := Iio j) (lt_irrefl j)
  let V (j : J) (p : ∀ i < j, Ext D) := (limit_exists fun i : Iio j => p i i.2).choose
  let W : J → Ext D := wellFounded_lt.fix fun j p => ⟨T j (V j p),h1 _ _⟩
  have he j : W j = ⟨T j (V j fun i _ => W i),h1 _ _⟩ := wellFounded_lt.fix_eq _ _
  have keep i A (ha : Early g D (Iic i) A) (hw : A ∈ (W i).val) j : i ≤ j → A ∈ (W j).val := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hij
      obtain hij|rfl := hij.lt_or_eq
      · rw [he]
        exact h2 _ _ A (ha.mono (Iic_subset_Iio.2 hij))
          ((limit_exists _).choose_spec A ⟨i,hij⟩ fun k hk => ih k k.2 hk)
      exact hw
  obtain ⟨U,hu⟩ := limit_exists W
  refine ⟨U.val,fun j => above.2 fun k => hu _ j (keep j _ (value_early hm.1 self_mem_Iic (k < ·)) ?_),
    fun j f hs hf => hu _ j (keep j _
      (compare_early self_mem_Iic fun k => (hs k).1.mono Iio_subset_Iic_self) ?_)⟩
  · rw [he]
    exact above.1 (h3 _ _) k
  rw [he]
  refine h4 _ _ f (fun k => (hs k).1) (above.2 fun k => of_not_not fun hn => ?_)
  refine Ultrafilter.eventually_not.1
    (hu _ j (keep j _ ((hs k).2.mono Iio_subset_Iic_self) ?_)) (above.1 hf k)
  rw [he]
  exact h2 _ _ _ (hs k).2 (Ultrafilter.eventually_not.2 hn)

private lemma one_support (g : J → ℕ → ℕ) (D : Filter ℕ) (f : ℕ → ℕ)
    (hc : ℵ₀ < Order.cof J) : ∃ j, Supported g D j f := by
  choose s hs h using fun k => countable_support g D {n | k < f n}
  choose t ht h' using fun k => countable_support g D {n | ¬ k < f n}
  obtain ⟨j,hj⟩ := not_isCofinal_iff.1 fun h => hc.not_ge ((Order.cof_le h).trans
    (mk_le_aleph0_iff.2 (countable_iUnion fun k => (hs k).union (ht k)).to_subtype))
  exact ⟨j,fun k => ⟨(h k).mono fun _ hx => hj _ (mem_iUnion.2 ⟨k,Or.inl hx⟩),
    (h' k).mono fun _ hx => hj _ (mem_iUnion.2 ⟨k,Or.inr hx⟩)⟩⟩

private lemma realizeCard (κ : Cardinal.{0}) (hr : κ.IsRegular)
    (hu : ℵ₀ < κ) (hle : κ ≤ 𝔠) :
    ∃ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ cofinite ∧
      ∀ I : Type, HasBound U I ↔ #I < κ := by
  have hc : Order.cof κ.ord.ToType = κ := (Ordinal.cof_toType _).trans hr.cof_ord
  obtain ⟨g,hg⟩ := independent (J := κ.ord.ToType) (by rwa [mk_ord_toType])
  obtain ⟨D,hm⟩ := maximal_filter g
  obtain ⟨U,hU,h⟩ := stages hg hm
  replace hu := hu.trans_eq hc.symm
  obtain ⟨j,-⟩ := one_support g D id hu
  have : Nonempty _ := ⟨j⟩
  refine ⟨U,le_cofinite_iff_eventually_ne.2 fun x =>
    (above.1 (hU j) (g j x)).mono fun n h => ne_of_apply_ne (g j) h.ne',
    fun I => ⟨fun hb => ?_,fun hi f hf => ?_⟩⟩
  · by_contra! hle'
    obtain ⟨e⟩ := (Cardinal.le_def _ _).1 ((mk_ord_toType κ).trans_le hle')
    obtain ⟨f,hf,hf'⟩ := hb (fun i => g (Function.invFun e i)) fun _ => hU _
    obtain ⟨j,hj⟩ := one_support g D f hu
    obtain ⟨n,h₁,h₂⟩ := ((h j f hj hf).and (hf' (e j))).exists
    rw [Function.leftInverse_invFun e.injective j] at h₂
    exact lt_asymm h₁ h₂
  choose j hj using fun i => one_support g D (f i) hu
  obtain ⟨k,hk⟩ := (not_isCofinal_iff (s := range j)).1 fun ht =>
    hi.not_ge (hc.ge.trans ((Order.cof_le ht).trans mk_range_le))
  have hs i : Iio (j i) ⊆ Iio k := Iio_subset_Iio (hk _ ⟨i,rfl⟩).le
  exact ⟨g k,hU k,fun i => h k _ (fun l => ⟨(hj i l).1.mono (hs i),(hj i l).2.mono (hs i)⟩) (hf i)⟩

end Cofinal

open OMA.S_mo_407424 Cofinal Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_407424.main := by
  refine ⟨transfer,realizeCard,fun h => ?_⟩
  obtain ⟨U,hu,hu'⟩ := realizeCard ℵ₁ isRegular_aleph_one aleph0_lt_aleph_one h.le
  obtain ⟨V,hv,hv'⟩ := realizeCard (Order.succ ℵ₁)
    (isRegular_succ aleph0_lt_aleph_one.le)
    (aleph0_lt_aleph_one.trans (Order.lt_succ _)) (Order.succ_le_of_lt h)
  have hn : ¬ HasBound U (ℵ₁ : Cardinal.{0}).ord.ToType := mt (hu' _).1 (mk_ord_toType _).not_lt
  have hy : HasBound V (ℵ₁ : Cardinal.{0}).ord.ToType := (hv' _).2 ((mk_ord_toType _).trans_lt (Order.lt_succ _))
  exact ⟨U,V,hu,hv,fun e => hn ((transfer U V hu hv e _).2 hy),
    fun e => hn ((transfer V U hv hu e _).1 hy)⟩
