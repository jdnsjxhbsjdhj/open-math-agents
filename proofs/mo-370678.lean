import OMAStatements.S_mo_370678

/-!
Source: https://mathoverflow.net/questions/370678
Credit: @Kay0k1

Forcings that collapse the successor of a singular cardinal above a supercompact cardinal add
new omega-sequences.
-/

namespace OMA.P_mo_370678

open Cardinal OMA.S_mo_370678

universe u

section
variable {A : Type u} {k : Cardinal.{u}} {U : Ultrafilter (Set A)}

lemma covers (hU : NormalFine k U) (B : Set A) (hB : #B < k) :
    ∀ᶠ t in (U : Filter (Set A)), B ⊆ t :=
  (hU.complete B (fun b t => b.1 ∈ t) hB fun b => hU.fine b).mono fun _ ht b hb => ht ⟨b, hb⟩

/-- A supercompact cardinal is a strong limit. -/
lemma strong_limit (h0 : ℵ₀ < k) (hA : k ≤ #A) (hU : NormalFine k U) (a : Cardinal.{u}) (ha : a < k) :
    2 ^ a < k := by
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨B, hB⟩ := le_mk_iff_exists_set.1 hA
  have h1 : #B ≤ #(Set a.out) := by rw [hB, mk_set, mk_out]; exact hcon
  obtain ⟨F⟩ := h1
  have : ∀ t : Set A, ∃ b : B, #t < k → b.1 ∉ t := by
    intro t
    by_cases ht : #t < k
    · by_contra hc
      push Not at hc
      have : B ⊆ t := fun b hb => (hc ⟨b, hb⟩).2
      exact absurd ht (not_lt.2 (hB ▸ mk_le_mk_of_subset this))
    · have : Nonempty B := by
        rw [← mk_ne_zero_iff, hB]; exact (aleph0_pos.trans h0).ne'
      exact ⟨Classical.arbitrary _, fun h' => absurd h' ht⟩
  choose f hf using this
  have h2 : ∀ i : a.out, ∃ v : Prop, ∀ᶠ t in (U : Filter (Set A)), (i ∈ F (f t) ↔ v) := by
    intro i
    by_cases hi : ∀ᶠ t in (U : Filter (Set A)), i ∈ F (f t)
    · exact ⟨True, by simpa using hi⟩
    · exact ⟨False, by simpa using Ultrafilter.eventually_not.2 hi⟩
  choose v hv using h2
  have h3 := hU.complete a.out _ (by simpa using ha) hv
  obtain ⟨t0, h4⟩ := h3.exists
  obtain ⟨t, h5, h6, h7⟩ := (h3.and (hU.small.and (hU.fine (f t0).1))).exists
  have : f t = f t0 := F.injective (Set.ext fun i => (h5 i).trans (h4 i).symm)
  exact hf t h6 (this ▸ h7)

end

lemma bdd {l : Cardinal.{u}} (hl : l.IsRegular) (Y : Set (L l)) (hY : #Y < l) : ∃ b, ∀ y ∈ Y, y < b := by
  have h := Ordinal.iSup_add_one_lt_of_lt_cof (a := l.ord)
    (f := fun y : Y => ((Ordinal.ToType.toOrd y.1) : Ordinal.{u})) (by rw [hl.cof_ord]; exact hY)
    (fun y : Y => (Ordinal.ToType.toOrd y.1).2)
  refine ⟨Ordinal.ToType.mk ⟨_, h⟩, fun y hy => ?_⟩
  have h2 := Ordinal.lt_iSup_add_one
    (fun y : Y => ((Ordinal.ToType.toOrd y.1) : Ordinal.{u})) ⟨y, hy⟩
  have h3 : Ordinal.ToType.toOrd y < ⟨_, h⟩ := h2
  exact Ordinal.ToType.mk.symm_apply_lt.1 h3

lemma mk_Iio {l : Cardinal.{u}} (x : L l) : #(Set.Iio x) < l := by
  simpa [L] using mk_Iio_lt x (by simp [L])

/-- Solovay: a family of `l` many small sets that covers all countable subsets of `l`. -/
lemma small_family {k l : Cardinal.{u}} (hl : l.IsRegular) (hk : ℵ₀ < k) (hkl : k ≤ l)
    {U : Ultrafilter (Set (L l))} (hU : NormalFine k U) :
    ∃ M : L l → Set (L l), (∀ d, #(M d) < k) ∧ ∀ f : ℕ → L l, ∃ d, ∀ n, f n ∈ M d := by
  -- suprema
  have hs : ∀ t : Set (L l), ∃ d, #t < k → (∀ a ∈ t, a < d) ∧ ∀ c < d, ∃ a ∈ t, c ≤ a := by
    intro t
    by_cases ht : #t < k
    · obtain ⟨d, hd, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := L l)) {b | ∀ y ∈ t, y < b}
        (bdd hl t (ht.trans_le hkl))
      refine ⟨d, fun _ => ⟨hd, fun c hc => ?_⟩⟩
      by_contra h
      push Not at h
      exact hmin c h hc
    · obtain ⟨a, _⟩ := bdd hl (∅ : Set (L l)) (by simpa using hl.pos)
      exact ⟨a, fun h' => absurd h' ht⟩
  choose s hs using hs
  -- small cofinal sets
  have hC : ∀ d : L l, ∃ C : Set (L l), #C < k ∧ (∀ a ∈ C, a < d) ∧
      ((∃ t : Set (L l), #t < k ∧ s t = d) → ∀ c < d, ∃ a ∈ C, c ≤ a) := by
    intro d
    by_cases h : ∃ t : Set (L l), #t < k ∧ s t = d
    · obtain ⟨t, h1, rfl⟩ := h
      exact ⟨t, h1, (hs t h1).1, fun _ => (hs t h1).2⟩
    · exact ⟨∅, by simpa using aleph0_pos.trans hk, by simp, fun h' => absurd h' h⟩
  choose C hC1 hC2 hC3 using hC
  -- the function h
  have hh : ∀ e : L l, ∃ e' : L l, ∀ᶠ t in (U : Filter (Set (L l))), ∃ a ∈ C (s t), e ≤ a ∧ a < e' := by
    intro e
    have : ∀ t : Set (L l), ∃ b, #t < k ∧ e ∈ t → b ∈ t ∧ ∃ a ∈ C (s t), e ≤ a ∧ a ≤ b := by
      intro t
      by_cases ht : #t < k ∧ e ∈ t
      · obtain ⟨a, ha, ha2⟩ := hC3 (s t) ⟨t, ht.1, rfl⟩ e ((hs t ht.1).1 e ht.2)
        obtain ⟨b, hb, hb2⟩ := (hs t ht.1).2 a (hC2 _ a ha)
        exact ⟨b, fun _ => ⟨hb, a, ha, ha2, hb2⟩⟩
      · exact ⟨e, fun h' => absurd h' ht⟩
    choose b hb using this
    have h1 := hU.small.and (hU.fine e)
    obtain ⟨b0, hb0⟩ := hU.normal b (h1.mono fun t ht => (hb t ht).1)
    obtain ⟨e', he'⟩ := bdd hl {b0} (by simpa using one_lt_aleph0.trans_le hl.aleph0_le)
    refine ⟨e', (h1.and hb0).mono fun t ht => ?_⟩
    obtain ⟨a, h2, h3, h4⟩ := (hb t ht.1).2
    exact ⟨a, h2, h3, h4.trans_lt (ht.2 ▸ he' b0 rfl)⟩
  choose h hh using hh
  -- a fast sequence
  have hE : ∃ E : L l → L l, ∀ i j, i < j → h (E i) < E j := by
    have step : ∀ (j : L l) (r : ∀ i, i < j → L l), ∃ b, ∀ i (hi : i < j), h (r i hi) < b := by
      intro j r
      obtain ⟨b, hb⟩ := bdd hl (Set.range fun i : Set.Iio j => h (r i.1 i.2))
        (mk_range_le.trans_lt (mk_Iio j))
      exact ⟨b, fun i hi => hb _ ⟨⟨i, hi⟩, rfl⟩⟩
    choose g hg using step
    refine ⟨(wellFounded_lt (α := L l)).fix g, fun i j hij => ?_⟩
    have := hg j (fun i _ => (wellFounded_lt (α := L l)).fix g i) i hij
    rw [(wellFounded_lt (α := L l)).fix_eq g j]
    exact this
  obtain ⟨E, hE⟩ := hE
  refine ⟨fun d => {i | ∃ a ∈ C d, E i ≤ a ∧ a < h (E i)}, fun d => ?_, fun f => ?_⟩
  · refine lt_of_le_of_lt ?_ (hC1 d)
    have : ∀ i : {i | ∃ a ∈ C d, E i ≤ a ∧ a < h (E i)}, ∃ a : C d, E i ≤ a ∧ a < h (E i) := by
      rintro ⟨i, a, h1, h2⟩
      exact ⟨⟨a, h1⟩, h2⟩
    choose φ hφ using this
    refine mk_le_of_injective (f := φ) fun i j hij => ?_
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hlt
    · exact absurd ((hφ i).2.trans (hE _ _ hlt)) (not_lt.2 (hij ▸ (hφ j).1))
    · exact Subtype.ext heq
    · exact absurd ((hφ j).2.trans (hE _ _ hlt)) (not_lt.2 (hij ▸ (hφ i).1))
  · have := hU.complete (ULift.{u} ℕ) (fun n t => ∃ a ∈ C (s t), E (f n.down) ≤ a ∧ a < h (E (f n.down)))
      (by simpa using hk) (fun n => hh _)
    obtain ⟨t, ht⟩ := this.exists
    exact ⟨s t, fun n => ht ⟨n⟩⟩

lemma pow_omega {k l : Cardinal.{u}} (hl : l.IsRegular) (hk : ℵ₀ < k) (hkl : k ≤ l)
    {U : Ultrafilter (Set (L l))} (hU : NormalFine k U) : l ^ ℵ₀ ≤ l := by
  obtain ⟨M, hM, hM2⟩ := small_family hl hk hkl hU
  have hL : #(L l) = l := by simp [L]
  have h1 : l ^ ℵ₀ = #(ULift.{u} ℕ → L l) := by simp [hL]
  have hsub : (Set.univ : Set (ULift.{u} ℕ → L l)) ⊆
      ⋃ d, Set.range (fun g : ULift.{u} ℕ → M d => fun n => (g n).1) := by
    intro f _
    obtain ⟨d, hd⟩ := hM2 fun n => f ⟨n⟩
    exact Set.mem_iUnion.2 ⟨d, fun n => ⟨f n, hd n.down⟩, rfl⟩
  rw [h1, ← mk_univ]
  refine (mk_le_mk_of_subset hsub).trans ((mk_iUnion_le _).trans ?_)
  rw [hL]
  refine (mul_le_mul' le_rfl (ciSup_le' (a := l) fun d => ?_)).trans (mul_eq_self hl.aleph0_le).le
  refine mk_range_le.trans ?_
  have h2 : #(ULift.{u} ℕ → M d) = #(M d) ^ ℵ₀ := by simp
  rw [h2]
  have h3 : max #(M d) ℵ₀ < k := max_lt (hM d) hk
  have h4 := strong_limit hk (by rw [hL]; exact hkl) hU _ h3
  refine le_trans ?_ (h4.le.trans hkl)
  calc #(M d) ^ ℵ₀ ≤ (max #(M d) ℵ₀) ^ (max #(M d) ℵ₀) :=
        (power_le_power_right (le_max_left _ _)).trans
          (power_le_power_left (aleph0_pos.trans_le (le_max_right _ _)).ne' (le_max_right _ _))
    _ = 2 ^ (max #(M d) ℵ₀) := power_self_eq (le_max_right _ _)

lemma plus_succ (k : Cardinal.{u}) (n : ℕ) : plus k (n + 1) = Order.succ (plus k n) :=
  Function.iterate_succ_apply' _ _ _

lemma plus_lt (k : Cardinal.{u}) (n : ℕ) : plus k n < plus k (n + 1) := by
  rw [plus_succ]; exact Order.lt_succ _

lemma plus_mono (k : Cardinal.{u}) : Monotone (plus k) := monotone_nat_of_le_succ fun n => (plus_lt k n).le

lemma plus_le (k : Cardinal.{u}) (n : ℕ) : plus k n ≤ plusOmega k :=
  le_ciSup bddAbove_of_small n

lemma plus_lt_omega (k : Cardinal.{u}) (n : ℕ) : plus k n < plusOmega k :=
  (plus_lt k n).trans_le (plus_le k _)

/-- Initial segments of `k^(+ω)` of size `k^(+n)`, with union everything. -/
lemma exists_layers (k : Cardinal.{u}) (h0 : ℵ₀ < k) : ∃ S : ℕ → Set (L (plusOmega k)),
    (∀ n, #(S n) = plus k n) ∧ ∀ x, ∃ N, ∀ n ≥ N, x ∈ S n := by
  let l := plusOmega k
  have hlt : ∀ n, (plus k n).ord < Ordinal.type (α := L l) (· < ·) := by
    intro n
    have : Ordinal.type (α := L l) (· < ·) = l.ord := Ordinal.type_toType _
    rw [this]
    exact ord_lt_ord.2 (plus_lt_omega k n)
  let b : ℕ → L l := fun n => Ordinal.enum (α := L l) (· < ·) ⟨(plus k n).ord, hlt n⟩
  have hb : ∀ n, #(Set.Iio (b n)) = plus k n := by
    intro n
    have e1 : Ordinal.typein (α := L l) (· < ·) (b n) = (plus k n).ord := Ordinal.typein_enum _ (hlt n)
    have e2 := Ordinal.card_typein (r := ((· < ·) : L l → L l → Prop)) (b n)
    rw [e1, card_ord] at e2
    exact e2.symm
  refine ⟨fun n => Set.Iio (b n), hb, fun x => ?_⟩
  have hx : #(Set.Iio x) < l := mk_Iio x
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup hx
  refine ⟨N, fun n hn => ?_⟩
  by_contra hc
  have hc2 : b n ≤ x := not_lt.1 fun h' => hc (Set.mem_Iio.2 h')
  have h1 := mk_le_mk_of_subset (Set.Iio_subset_Iio hc2)
  rw [hb n] at h1
  exact absurd (hN.trans_le (plus_mono k hn)) (not_lt.2 h1)

lemma power_eq {k : Cardinal.{u}} (h : Supercompact k) :
    plusOmega k ^ ℵ₀ = Order.succ (plusOmega k) := by
  obtain ⟨h0, h⟩ := h
  have hk : k ≤ plusOmega k := plus_le k 0
  have hreg : (Order.succ (plusOmega k)).IsRegular := isRegular_succ (h0.le.trans hk)
  obtain ⟨U, hU⟩ := h (L (Order.succ (plusOmega k))) (by
    simpa [L] using hk.trans (Order.le_succ _))
  refine le_antisymm ((power_le_power_right (Order.le_succ _)).trans
    (pow_omega hreg h0 (hk.trans (Order.le_succ _)) hU)) (Order.succ_le_of_lt ?_)
  -- König
  obtain ⟨S, hS, hS2⟩ := exists_layers k h0
  have hL : #(L (plusOmega k)) = plusOmega k := by simp [L]
  by_contra hcon
  have h1 : #(ULift.{u} ℕ → L (plusOmega k)) ≤ #(L (plusOmega k)) := by
    simpa [hL] using not_lt.1 hcon
  obtain ⟨F⟩ := h1
  have h2 : ∀ n, ∃ v, ∀ g : ULift.{u} ℕ → L (plusOmega k), F g ∈ S n → g ⟨n⟩ ≠ v := by
    intro n
    by_contra hc
    push Not at hc
    choose g hg hg2 using hc
    have : #(L (plusOmega k)) ≤ #(S n) :=
      mk_le_of_injective (f := fun v => (⟨F (g v), hg v⟩ : S n)) fun v w hvw => by
        have := F.injective (Subtype.ext_iff.1 hvw)
        rw [← hg2 v, ← hg2 w, this]
    rw [hL, hS] at this
    exact absurd (plus_lt_omega k n) (not_lt.2 this)
  choose v hv using h2
  obtain ⟨N, hN⟩ := hS2 (F fun n => v n.down)
  exact hv N _ (hN N le_rfl) rfl

section
variable {P : Type u} [Preorder P]

/-- A name for a function from a set of size `m` onto a set of size at least `l`. -/
lemma collapses_of {X Y : Type u} {l m : Cardinal.{u}} (hX : #X = m) (hY : l ≤ #Y) (hl : l ≠ 0)
    (p : P) (R : P → X → Y → Prop) (hR : IsName p R) (hs : ∀ q ≤ p, ∀ y, ∃ r ≤ q, ∃ x, R r x y) :
    Collapses P l m := by
  have hLm : #X = #(L m) := by simp [L, hX]
  obtain ⟨e⟩ := Cardinal.eq.1 hLm
  have hLl : #(L l) ≤ #Y := by simpa [L] using hY
  obtain ⟨i⟩ := hLl
  have : Nonempty (L l) := by rw [← mk_ne_zero_iff]; simpa [L] using hl
  obtain ⟨π, hπ⟩ : ∃ π : Y → L l, ∀ z, π (i z) = z :=
    ⟨Function.invFun i, Function.leftInverse_invFun i.injective⟩
  refine ⟨p, fun q x z => ∃ y, R q (e.symm x) y ∧ π y = z, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro q r x z hr ⟨y, h1, h2⟩
    exact ⟨y, hR.mono _ _ _ _ hr h1, h2⟩
  · rintro q x z z' ⟨y, h1, rfl⟩ ⟨y', h2, rfl⟩
    rw [hR.unique _ _ _ _ h1 h2]
  · intro q hq x
    obtain ⟨r, hr, y, hy⟩ := hR.total q hq (e.symm x)
    exact ⟨r, hr, _, y, hy, rfl⟩
  · intro q hq z
    obtain ⟨r, hr, x, hx⟩ := hs q hq (i z)
    exact ⟨r, hr, e x, i z, by simpa using hx, hπ z⟩

lemma adds {k : Cardinal.{u}} (h : Supercompact k)
    (hpres : ∀ n, ¬ Collapses P (plus k (n + 1)) (plus k n))
    (hcol : Collapses P (Order.succ (plusOmega k)) (plusOmega k)) : AddsOmegaSequence P (plusOmega k) := by
  let l := plusOmega k
  obtain ⟨p, R, hR, hsurj⟩ := hcol
  obtain ⟨S, hS, hS2⟩ := exists_layers k h.1
  have hL : #(L l) = l := by simp [L]
  -- an enumeration of all omega-sequences
  have hen : #(L (Order.succ l)) = #(ULift.{u} ℕ → L l) := by
    have := power_eq h
    simp only [mk_pi, prod_const, hL, lift_id, mk_uLift, mk_nat, lift_aleph0]
    simpa [L] using this.symm
  obtain ⟨g⟩ := Cardinal.eq.1 hen
  -- q forces that v is not a value at n of a sequence with index in the image of S n
  let Av : P → ℕ → L l → Prop := fun q n v => ∀ r ≤ q, ∀ x ∈ S n, ∀ y, R r x y → g y ⟨n⟩ ≠ v
  have hAvmono : ∀ q r n v, r ≤ q → Av q n v → Av r n v := fun q r n v hr hq s hs =>
    hq s (hs.trans hr)
  have hex : ∀ q ≤ p, ∀ n, ∃ r ≤ q, ∃ v, Av r n v := by
    intro q hq n
    by_contra hcon
    push Not at hcon
    refine hpres n (collapses_of (X := S n) (Y := L l) (hS n) (by rw [hL]; exact plus_le k _)
      (by rw [plus_succ]; exact (Order.bot_lt_succ _).ne') q (fun r x v => ∃ y, R r x.1 y ∧ g y ⟨n⟩ = v)
      ⟨?_, ?_, ?_⟩ ?_)
    · rintro q r x z hr ⟨y, h1, h2⟩
      exact ⟨y, hR.mono _ _ _ _ hr h1, h2⟩
    · rintro q x z z' ⟨y, h1, rfl⟩ ⟨y', h2, rfl⟩
      rw [hR.unique _ _ _ _ h1 h2]
    · intro r hr x
      obtain ⟨s, hs, y, hy⟩ := hR.total r (hr.trans hq) x.1
      exact ⟨s, hs, _, y, hy, rfl⟩
    · intro r hr v
      have := hcon r hr v
      simp only [Av] at this
      push Not at this
      obtain ⟨s, hs, x, hx, y, h1, h2⟩ := this
      exact ⟨s, hs, ⟨x, hx⟩, y, h1, h2⟩
  -- the name for the least avoided value
  refine ⟨p, fun q n v => Av q n.down v ∧ ∀ w < v, ∀ r ≤ q, ¬ Av r n.down w, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro q r n v hr ⟨h1, h2⟩
    exact ⟨hAvmono _ _ _ _ hr h1, fun w hw s hs => h2 w hw s (hs.trans hr)⟩
  · rintro q n v w ⟨h1, h2⟩ ⟨h3, h4⟩
    rcases lt_trichotomy v w with hlt | heq | hlt
    · exact absurd h1 (h4 v hlt q le_rfl)
    · exact heq
    · exact absurd h3 (h2 w hlt q le_rfl)
  · intro q hq n
    obtain ⟨r, hr, v, hv⟩ := hex q hq n.down
    obtain ⟨w, ⟨s, hs, hw⟩, hmin⟩ := WellFounded.has_min (wellFounded_lt (α := L l))
      {v | ∃ r ≤ q, Av r n.down v} ⟨v, r, hr, hv⟩
    exact ⟨s, hs, w, hw, fun w' hw' t ht hc => hmin w' ⟨t, ht.trans hs, hc⟩ hw'⟩
  · rintro ⟨q, hq, G, hG⟩
    obtain ⟨r, hr, x, hx⟩ := hsurj q hq (g.symm G)
    obtain ⟨N, hN⟩ := hS2 x
    obtain ⟨s, hs, h1, _⟩ := hG ⟨N⟩ r hr
    refine h1 s le_rfl x (hN N le_rfl) (g.symm G) (hR.mono _ _ _ _ hs hx) ?_
    simp

lemma closed_no_new {l : Cardinal.{u}} (hP : CountablyClosed P) : ¬ AddsOmegaSequence P l := by
  rintro ⟨p, R, hR, hno⟩
  have hstep : ∀ q : {q // q ≤ p}, ∀ n : ℕ, ∃ r : {q // q ≤ p}, r ≤ q ∧ ∃ y, R r.1 ⟨n⟩ y := by
    rintro ⟨q, hq⟩ n
    obtain ⟨r, hr, y, hy⟩ := hR.total q hq ⟨n⟩
    exact ⟨⟨r, hr.trans hq⟩, hr, y, hy⟩
  choose f hf y hy using hstep
  let F : ℕ → {q // q ≤ p} := fun n => Nat.rec ⟨p, le_rfl⟩ (fun n q => f q n) n
  obtain ⟨q, hq⟩ := hP (fun n => (F n).1) (fun n => hf (F n) n)
  exact hno ⟨q, hq 0, fun n => y (F n.down) n.down, fun n r hr => ⟨r, le_rfl,
    hR.mono _ _ _ _ (hr.trans (hq (n.down + 1))) (hy (F n.down) n.down)⟩⟩

end

theorem mainT : type_of% @OMA.S_mo_370678.main := by
  intro k hk
  refine ⟨power_eq hk, fun P _ hpres hcol => ?_⟩
  have := adds hk hpres hcol
  exact ⟨this, fun hc => closed_no_new hc this⟩

end OMA.P_mo_370678

theorem OMA.solution : type_of% @OMA.S_mo_370678.main :=
  OMA.P_mo_370678.mainT
