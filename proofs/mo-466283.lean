import OMAStatements.S_mo_466283

/-!
A subset h of a set of size K is coded into the n-th collapse by its trace on a piece of size k j.  A
condition with infinite support is bounded in every coordinate; an unbounded family escapes the bound
infinitely often, and there the traces of h can be written.  The index of h is a member of the family
together with the infinite set of places used.
-/

open OMA.S_mo_466283 Cardinal Order

namespace P466283

universe u

lemma cardT (c : Cardinal.{u}) : #(T c) = c := by simp [T]

lemma card_Iio (c : Cardinal.{u}) (a : T c) : #(Set.Iio a) < c := by
  have h1 := Ordinal.typein_lt_type (α := T c) (· < ·) a
  rw [Ordinal.type_toType, Cardinal.lt_ord, Ordinal.card_typein] at h1
  exact h1

/-- Fewer than l many elements of a regular l are bounded. -/
lemma bounded {l : Cardinal.{u}} (hl : l.IsRegular) (S : Set (T l)) (hS : #S < l) :
    ∃ a, ∀ y ∈ S, y < a := by
  rw [← not_isCofinal_iff]
  intro h
  have := Order.cof_le h
  rw [Ordinal.cof_toType, hl.cof_ord] at this
  exact absurd hS (not_lt_of_ge this)

lemma coll_bounded {l m : Cardinal.{u}} (hl : l.IsRegular) (p : Coll l m) :
    ∃ a, ∀ b x, a ≤ x → p.fn b x = none := by
  let S : Set (T l) := Set.range fun z : {z : T m × T l // p.fn z.1 z.2 ≠ none} => z.1.2
  obtain ⟨a, ha⟩ := bounded hl S (mk_range_le.trans_lt p.small)
  refine ⟨a, fun b x hx => ?_⟩
  by_contra h
  exact absurd (ha x ⟨⟨(b, x), h⟩, rfl⟩) (not_lt_of_ge hx)

/-- A set of size below m embeds in a proper initial segment of m. -/
lemma embed {m : Cardinal.{u}} (X : Type u) (hX : #X < m) :
    ∃ (b : T m) (e : X → T m), Function.Injective e ∧ ∀ x, e x < b := by
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq X
  have hlt : (#X).ord < m.ord := Cardinal.ord_lt_ord.mpr hX
  have h1 : ∀ x, Ordinal.typein r x < (#X).ord := fun x => hr ▸ Ordinal.typein_lt_type r x
  refine ⟨Ordinal.ToType.mk ⟨(#X).ord, hlt⟩,
    fun x => Ordinal.ToType.mk ⟨Ordinal.typein r x, (h1 x).trans hlt⟩, ?_, ?_⟩
  · intro x y hxy
    have := Ordinal.ToType.mk.injective hxy
    exact Ordinal.typein_injective r (congrArg Subtype.val this)
  · intro x
    exact Ordinal.ToType.mk.lt_iff_lt.mpr (h1 x)

/-- Extending a condition at one new point. -/
lemma coll_extend {l m : Cardinal.{u}} (hl : ℵ₀ ≤ l) (p : Coll l m) (b y : T m) (x : T l) (hy : y < b)
    (hx : p.fn b x = none) : ∃ q ≤ p, q.fn b x = some y := by
  classical
  refine ⟨⟨fun b' x' => if b' = b ∧ x' = x then some y else p.fn b' x', ?_, ?_⟩, ?_, ?_⟩
  · intro b' x' y' h
    by_cases hc : b' = b ∧ x' = x
    · simp only [hc, and_self, if_true, Option.some.injEq] at h
      rw [hc.1, ← h]; exact hy
    · simp only [hc, if_false] at h
      exact p.below _ _ _ h
  · have h1 : {z : T m × T l | (if z.1 = b ∧ z.2 = x then some y else p.fn z.1 z.2) ≠ none} ⊆
        insert (b, x) {z : T m × T l | p.fn z.1 z.2 ≠ none} := by
      intro z hz
      by_cases hc : z.1 = b ∧ z.2 = x
      · exact Or.inl (Prod.ext hc.1 hc.2)
      · right
        simp only [Set.mem_ofPred_eq, hc, if_false] at hz
        exact hz
    refine (mk_le_mk_of_subset h1).trans_lt (mk_insert_le.trans_lt ?_)
    exact add_lt_of_lt hl p.small (one_lt_aleph0.trans_le hl)
  · intro b' x' y' h
    have hc : ¬ (b' = b ∧ x' = x) := by
      rintro ⟨rfl, rfl⟩
      rw [hx] at h; exact absurd h (by simp)
    simp only [hc, if_false]
    exact h
  · simp

section
variable {k : ℕ → Cardinal.{u}} {K : Cardinal.{u}} (hk : StrictMono k) (hr : ∀ n, (k n).IsRegular)
  (hK : K = ⨆ n, k n) (hs : K.IsStrongLimit) (h2 : 2 ^ K = succ (succ K))

include hk hK in
lemma lt_K (n : ℕ) : k n < K := by
  rw [hK]
  exact (hk (Nat.lt_succ_self n)).trans_le (le_ciSup bddAbove_of_small (n + 1))

/-- A set of size K, cut into omega many pieces. -/
abbrev Y (k : ℕ → Cardinal.{u}) : Type u := Σ n, T (k n)

include hk hK hs in
lemma card_Y : #(Y k) = K := by
  have h0 := hs.aleph0_le
  apply le_antisymm
  · have h1 : #(Y k) ≤ #(ULift.{u} ℕ × T K) := by
      have : ∀ n, ∃ e : T (k n) → T K, Function.Injective e := fun n => by
        have : #(T (k n)) ≤ #(T K) := by rw [cardT, cardT]; exact (lt_K hk hK n).le
        obtain ⟨e⟩ := this
        exact ⟨e, e.injective⟩
      choose e he using this
      refine mk_le_of_injective (f := fun y => (⟨y.1⟩, e y.1 y.2)) ?_
      rintro ⟨n, x⟩ ⟨n', x'⟩ h
      simp only [Prod.mk.injEq, ULift.up.injEq] at h
      obtain ⟨rfl, h⟩ := h
      rw [he _ h]
    refine h1.trans ?_
    rw [mk_prod, lift_id, lift_id, cardT]
    simp only [mk_uLift, mk_nat, lift_aleph0]
    exact (mul_le_max_of_aleph0_le_left le_rfl).trans (max_le h0 le_rfl)
  · rw [hK]
    refine ciSup_le' fun n => ?_
    rw [← cardT (k n)]
    exact mk_le_of_injective (f := fun x => (⟨n, x⟩ : Y k)) fun x x' h => by simpa using h

include hk hr hK in
lemma card_piece (j : ℕ) : #{y : Y k // y.1 < j} < K := by
  have : ∀ n, ∃ e : T (k n) → T (k j), n ≤ j → Function.Injective e := fun n => by
    by_cases hn : n ≤ j
    · have : #(T (k n)) ≤ #(T (k j)) := by rw [cardT, cardT]; exact hk.monotone hn
      obtain ⟨e⟩ := this
      exact ⟨e, fun _ => e.injective⟩
    · have : Nonempty (T (k j)) := by
        rw [← mk_ne_zero_iff, cardT]; exact (hr j).ne_zero
      exact ⟨fun _ => this.some, fun h => absurd h hn⟩
  choose e he using this
  have h1 : #{y : Y k // y.1 < j} ≤ #(ULift.{u} ℕ × T (k j)) := by
    refine mk_le_of_injective (f := fun y => (⟨y.1.1⟩, e y.1.1 y.1.2)) ?_
    rintro ⟨⟨n, x⟩, hn⟩ ⟨⟨n', x'⟩, hn'⟩ h
    simp only [Prod.mk.injEq, ULift.up.injEq] at h
    obtain ⟨rfl, h⟩ := h
    simp only at hn
    rw [he _ hn.le h]
  refine (h1.trans ?_).trans_lt (lt_K hk hK j)
  rw [mk_prod, lift_id, lift_id, cardT]
  simp only [mk_uLift, mk_nat, lift_aleph0]
  exact (mul_le_max_of_aleph0_le_left le_rfl).trans (max_le (hr j).aleph0_le le_rfl)

/-- The traces on the first j pieces can be coded below k (n+1). -/
def Codes (k : ℕ → Cardinal.{u}) (n j : ℕ) : Prop :=
  ∃ (b : T (k (n + 1))) (e : Set (Y k) → T (k (n + 1))), (∀ h, e h < b) ∧
    ∀ h h', e h = e h' → ∀ y : Y k, y.1 < j → (y ∈ h ↔ y ∈ h')

lemma codes_of {n j : ℕ} (h : 2 ^ #{y : Y k // y.1 < j} < k (n + 1)) : Codes k n j := by
  rw [← mk_set] at h
  obtain ⟨b, e, he, hb⟩ := embed (Set {y : Y k // y.1 < j}) h
  refine ⟨b, fun h => e {y | y.1 ∈ h}, fun _ => hb _, fun h h' hh y hy => ?_⟩
  have := he hh
  exact Set.ext_iff.mp this ⟨y, hy⟩

include hr in
lemma codes_zero (n : ℕ) : Codes k n 0 := by
  obtain ⟨b, e, -, hb⟩ := embed (m := k (n + 1)) PUnit.{u + 1}
    (by rw [mk_punit]; exact one_lt_aleph0.trans_le (hr (n + 1)).aleph0_le)
  exact ⟨b, fun _ => e PUnit.unit, fun _ => hb _, fun _ _ _ y hy => absurd hy (Nat.not_lt_zero _)⟩

include hk hr hK hs in
lemma codes : ∃ (b : ∀ n, T (k (n + 1))) (e : ∀ n, Set (Y k) → T (k (n + 1))), (∀ n h, e n h < b n) ∧
    ∀ j, ∀ᶠ n in Filter.atTop, ∀ h h', e n h = e n h' → ∀ y : Y k, y.1 < j → (y ∈ h ↔ y ∈ h') := by
  classical
  have hg : ∀ n, Codes k n (Nat.findGreatest (Codes k n) n) := fun n =>
    Nat.findGreatest_spec (P := Codes k n) (Nat.zero_le n) (codes_zero hr n)
  choose b e hb he using hg
  refine ⟨b, e, hb, fun j => ?_⟩
  have h1 : 2 ^ #{y : Y k // y.1 < j} < K := hs.isStrongPrelimit (card_piece hk hr hK j)
  rw [hK] at h1
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup h1
  filter_upwards [Filter.eventually_ge_atTop (max N j)] with n hn h h' hh y hy
  refine he n h h' hh y (hy.trans_le (Nat.le_findGreatest ((le_max_right _ _).trans hn) ?_))
  exact codes_of (hN.trans_le (hk.monotone (((le_max_left _ _).trans hn).trans (Nat.le_succ n))))

lemma reg2 {c : Cardinal.{u}} (hc : c.IsRegular) : (succ (succ c)).IsRegular :=
  isRegular_succ (hc.aleph0_le.trans (le_succ c))

include hk hr hK hs h2 in
lemma collapse (hU : HasUnbounded k (succ K)) : Collapses (Prd k) (succ K) (succ (succ K)) := by
  obtain ⟨I, f, hI, hf⟩ := hU
  obtain ⟨b, e, hb, he⟩ := codes hk hr hK hs
  have h0 := hs.aleph0_le
  refine ⟨I × ULift.{u} (Set ℕ), Set (Y k), ?_, ?_, ?_⟩
  · rw [mk_prod, lift_id, lift_id]
    have h3 : #(ULift.{u} (Set ℕ)) ≤ succ K := by
      rw [mk_uLift, mk_set, mk_nat, lift_power, lift_aleph0, lift_two]
      have h4 : (ℵ₀ : Cardinal.{u}) < K := (hr 0).aleph0_le.trans_lt (lt_K hk hK 0)
      exact (hs.isStrongPrelimit h4).le.trans (le_succ K)
    exact (mul_le_mul' hI h3).trans_eq (mul_eq_self (h0.trans (le_succ K)))
  · rw [mk_set, card_Y hk hK hs, h2]
  · refine ⟨fun p i h => i.2.down.Infinite ∧ ∀ n ∈ i.2.down, (p n).fn (b n) (f i.1 n) = some (e n h),
      ?_, ?_, ?_⟩
    · intro p q i h hq ⟨hA, hp⟩
      exact ⟨hA, fun n hn => hq n _ _ _ (hp n hn)⟩
    · intro p i h h' ⟨hA, hp⟩ ⟨_, hp'⟩
      ext y
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (he (y.1 + 1))
      obtain ⟨n, hn, hNn⟩ := hA.exists_gt N
      have := (hp n hn).symm.trans (hp' n hn)
      exact hN n hNn.le h h' (Option.some.inj this) y (Nat.lt_succ_self _)
    · intro h p
      have hbd : ∀ n, ∃ a, ∀ b x, a ≤ x → (p n).fn b x = none := fun n => coll_bounded (reg2 (hr n)) (p n)
      choose g hg using hbd
      obtain ⟨i, hi⟩ := hf g
      have hstep : ∀ n, ∃ q ≤ p n, g n ≤ f i n → q.fn (b n) (f i n) = some (e n h) := by
        intro n
        by_cases hn : g n ≤ f i n
        · obtain ⟨q, hq, hqe⟩ := coll_extend (reg2 (hr n)).aleph0_le (p n) (b n) (e n h) (f i n)
            (hb n h) (hg n _ _ hn)
          exact ⟨q, hq, fun _ => hqe⟩
        · exact ⟨p n, le_rfl, fun hh => absurd hh hn⟩
      choose q hq hqe using hstep
      refine ⟨q, hq, (i, ⟨{n | g n ≤ f i n}⟩), ?_, fun n hn => hqe n hn⟩
      rw [← Nat.frequently_atTop_iff_infinite]
      rw [Filter.not_eventually] at hi
      exact hi.mono fun n hn => not_lt.mp hn

include hk hr hK hs h2 in
lemma card_fns : #(Fns k) ≤ succ (succ K) := by
  rw [mk_pi]
  have h1 : (prod fun n => #(T (succ (succ (k n))))) ≤ prod fun _ : ℕ => K := by
    refine prod_le_prod _ _ fun n => ?_
    rw [cardT]
    refine succ_le_of_lt ((succ_le_of_lt (hk (Nat.lt_succ_self n))).trans_lt ?_)
    exact lt_K hk hK (n + 1)
  refine h1.trans ?_
  rw [prod_const, lift_uzero, ← h2, ← power_self_eq hs.aleph0_le, mk_nat, lift_aleph0]
  exact power_le_power_left hs.ne_zero hs.aleph0_le

include hk hr hK hs h2 in
lemma scale (hU : ¬ HasUnbounded k (succ K)) : HasScale k (succ (succ K)) := by
  have hbd : ∀ (I : Type u) (f : I → Fns k), #I ≤ succ K →
      ∃ g : Fns k, ∀ i, ∀ᶠ n in Filter.atTop, f i n < g n := by
    intro I f hI
    by_contra hcon
    push Not at hcon
    refine hU ⟨I, f, hI, fun g => ?_⟩
    obtain ⟨i, hi⟩ := hcon g
    refine ⟨i, ?_⟩
    rw [Filter.not_eventually]
    exact hi.mono fun n hn => not_lt.mpr hn
  have hne : Nonempty (Fns k) := ⟨(hbd PEmpty (fun x => x.elim) (by simp)).choose⟩
  obtain ⟨e, he⟩ : ∃ e : T (succ (succ K)) → Fns k, Function.Surjective e := by
    have h1 : #(Fns k) ≤ #(T (succ (succ K))) := by
      rw [cardT]; exact card_fns hk hr hK hs h2
    obtain ⟨j⟩ := h1
    exact ⟨Function.invFun j, Function.invFun_surjective j.injective⟩
  have hstep : ∀ (a : T (succ (succ K))) (ih : ∀ b, b < a → Fns k), ∃ g : Fns k,
      (∀ b (hb : b < a), ∀ᶠ n in Filter.atTop, ih b hb n < g n) ∧
        ∀ᶠ n in Filter.atTop, e a n < g n := by
    intro a ih
    obtain ⟨g, hg⟩ := hbd (Option (Set.Iio a)) (fun o => o.elim (e a) fun b => ih b.1 b.2) (by
      rw [mk_option]
      have h1 : #(Set.Iio a) ≤ succ K := lt_succ_iff.mp (card_Iio _ a)
      have h3 : ℵ₀ ≤ succ K := hs.aleph0_le.trans (le_succ K)
      exact add_le_of_le h3 h1 (one_lt_aleph0.le.trans h3))
    exact ⟨g, fun b hb => hg (some ⟨b, hb⟩), hg none⟩
  choose G hG1 hG2 using hstep
  let F : T (succ (succ K)) → Fns k := (wellFounded_lt).fix G
  have hF : ∀ a, F a = G a fun b _ => F b := fun a => WellFounded.fix_eq _ _ _
  refine ⟨F, fun a b hab => ?_, fun g => ?_⟩
  · rw [hF b]
    exact hG1 b (fun c _ => F c) a hab
  · obtain ⟨a, rfl⟩ := he g
    refine ⟨a, ?_⟩
    rw [hF a]
    exact hG2 a (fun c _ => F c)

end

end P466283

open P466283 in
theorem OMA.solution : type_of% @OMA.S_mo_466283.main := by
  intro k K hk hr hK hs h2
  refine ⟨collapse hk hr hK hs h2, fun ⟨f, _, hf⟩ => ?_, ?_⟩
  · refine collapse hk hr hK hs h2 ⟨_, f, (cardT _).le, fun g => ?_⟩
    obtain ⟨a, ha⟩ := hf g
    refine ⟨a, fun h => ?_⟩
    obtain ⟨n, h1, h3⟩ := (ha.and h).exists
    exact absurd h1 (not_lt_of_gt h3)
  · by_cases hU : HasUnbounded k (succ K)
    · exact Or.inl (collapse hk hr hK hs h2 hU)
    · exact Or.inr (scale hk hr hK hs h2 hU)
