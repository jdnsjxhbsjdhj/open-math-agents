import OMAStatements.S_mo_353446

/-!
Diamond gives CH, so the reals can be ordered in type omega_1; conversely the order of the reals described
by the sentence has type omega_1.
-/

namespace P353446

open OMA.S_mo_353446

/-- The real with tag t coding x and y. -/
def tag (t : ℕ) (x y : Rl) : Rl
  | 0 => t
  | k + 1 => if k % 2 = 0 then x (k / 2) else y (k / 2)

lemma tag_odd (t : ℕ) (x y : Rl) (n : ℕ) : tag t x y (n + n + 1) = x n := by
  have h1 : (n + n) % 2 = 0 := by omega
  have h2 : (n + n) / 2 = n := by omega
  simp only [tag, h1, h2, if_true]

lemma tag_even (t : ℕ) (x y : Rl) (n : ℕ) : tag t x y (n + n + 1 + 1) = y n := by
  have h1 : ¬ (n + n + 1) % 2 = 0 := by omega
  have h2 : (n + n + 1) / 2 = n := by omega
  simp only [tag, h1, h2, if_false]

lemma eq_tag (t : ℕ) (x y z : Rl) :
    (z 0 = t ∧ ∀ n, z (n + n + 1) = x n ∧ z (n + n + 1 + 1) = y n) ↔ z = tag t x y := by
  constructor
  · rintro ⟨h0, h⟩
    funext k
    rcases k with _ | k
    · exact h0
    · rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
      · rw [show 2 * n = n + n by omega, tag_odd]; exact (h n).1
      · rw [show 2 * n + 1 = n + n + 1 by omega, tag_even]; exact (h n).2
  · rintro rfl
    exact ⟨rfl, fun n => ⟨tag_odd _ _ _ n, tag_even _ _ _ n⟩⟩

lemma tag_inj {t t' : ℕ} {x y x' y' : Rl} (h : tag t x y = tag t' x' y') : t = t' ∧ x = x' ∧ y = y' := by
  refine ⟨congrFun h 0, funext fun n => ?_, funext fun n => ?_⟩
  · rw [← tag_odd t x y n, h, tag_odd]
  · rw [← tag_even t x y n, h, tag_even]

section
variable (A B : Set Rl) (v : ℕ → ℕ) (r : ℕ → Rl)

lemma sat_imp (p q : Fm) : Sat A B (imp p q) v r ↔ (Sat A B p v r → Sat A B q v r) := by
  simp only [imp, Sat, not_and, not_not]

lemma sat_or (p q : Fm) : Sat A B (OMA.S_mo_353446.or p q) v r ↔ (Sat A B p v r ∨ Sat A B q v r) := by
  simp only [OMA.S_mo_353446.or, Sat]; tauto

lemma sat_iff (p q : Fm) : Sat A B (iff p q) v r ↔ (Sat A B p v r ↔ Sat A B q v r) := by
  simp only [iff, Sat, sat_imp]; tauto

lemma sat_exN (i : ℕ) (p : Fm) : Sat A B (exN i p) v r ↔ ∃ n, Sat A B p (Function.update v i n) r := by
  simp only [exN, Sat, not_forall, not_not]

lemma sat_exR (i : ℕ) (p : Fm) : Sat A B (exR i p) v r ↔ ∃ z, Sat A B p v (Function.update r i z) := by
  simp only [exR, Sat, not_forall, not_not]

lemma val_numeral (t : ℕ) : val v r (numeral t) = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [numeral, val, ih]

lemma sat_isTag (t x y : ℕ) (hx : x ≠ 10) (hy : y ≠ 10) (z : Rl) :
    Sat A B (isTag t x y) v (Function.update r 10 z) ↔ z = tag t (r x) (r y) := by
  rw [← eq_tag]
  simp only [isTag, Sat, val, val_numeral, Function.update_self, Function.update_of_ne hx,
    Function.update_of_ne hy]

lemma sat_tagA (t x y : ℕ) (hx : x ≠ 10) (hy : y ≠ 10) :
    Sat A B (tagA t x y) v r ↔ tag t (r x) (r y) ∈ A := by
  rw [tagA, sat_exR]
  simp only [Sat]
  constructor
  · rintro ⟨z, h1, h2⟩
    rw [sat_isTag A B v r t x y hx hy] at h1
    rw [Function.update_self, h1] at h2
    exact h2
  · intro h
    exact ⟨_, (sat_isTag A B v r t x y hx hy _).mpr rfl, by rw [Function.update_self]; exact h⟩

lemma sat_tagB (t x y : ℕ) (hx : x ≠ 10) (hy : y ≠ 10) :
    Sat A B (tagB t x y) v r ↔ tag t (r x) (r y) ∈ B := by
  rw [tagB, sat_exR]
  simp only [Sat]
  constructor
  · rintro ⟨z, h1, h2⟩
    rw [sat_isTag A B v r t x y hx hy] at h1
    rw [Function.update_self, h1] at h2
    exact h2
  · intro h
    exact ⟨_, (sat_isTag A B v r t x y hx hy _).mpr rfl, by rw [Function.update_self]; exact h⟩

end

/-- The properties of the order expressed by the sentence. -/
def Lin (l : Rl → Rl → Prop) : Prop :=
  (∀ x, ¬ l x x) ∧ (∀ x y z, l x y → l y z → l x z) ∧ ∀ x y, l x y ∨ x = y ∨ l y x

def Seg (l : Rl → Rl → Prop) : Prop :=
  ∀ x, ∃ e : Rl, ∀ y, l y x → ∃ n, ∀ k, y k = e ((n + k) * (n + k) + k)

def Min (l : Rl → Rl → Prop) (D : Set Rl) : Prop := (∃ x, x ∈ D) → ∃ x, x ∈ D ∧ ∀ y, y ∈ D → ¬ l y x

lemma sat_diamond (A B : Set Rl) (v : ℕ → ℕ) (r : ℕ → Rl) : Sat A B diamondFm v r ↔
    (Lin (fun x y => tag 0 x y ∈ A) ∧ Min (fun x y => tag 0 x y ∈ A) {x | tag 2 x x ∈ B} ∧
      Seg (fun x y => tag 0 x y ∈ A) ∧
      (IsClubSet (fun x y => tag 0 x y ∈ A) {x | tag 1 x x ∈ B} →
        ∃ a, tag 1 a a ∈ B ∧ ∀ x, tag 0 x a ∈ A → (tag 0 x x ∈ B ↔ tag 1 a x ∈ A))) := by
  have tA : ∀ (t x y : ℕ) (v : ℕ → ℕ) (r : ℕ → Rl), x ≠ 10 → y ≠ 10 →
      (Sat A B (tagA t x y) v r ↔ tag t (r x) (r y) ∈ A) := fun t x y v r => sat_tagA A B v r t x y
  have tB : ∀ (t x y : ℕ) (v : ℕ → ℕ) (r : ℕ → Rl), x ≠ 10 → y ≠ 10 →
      (Sat A B (tagB t x y) v r ↔ tag t (r x) (r y) ∈ B) := fun t x y v r => sat_tagB A B v r t x y
  have h1 : Sat A B linFm v r ↔ Lin (fun x y => tag 0 x y ∈ A) := by
    simp [linFm, Lin, Sat, sat_imp, sat_or, lt, eqR, tA, val, funext_iff]
  have h2 : Sat A B minFm v r ↔ Min (fun x y => tag 0 x y ∈ A) {x | tag 2 x x ∈ B} := by
    simp [minFm, Min, Sat, sat_imp, sat_exR, lt, D, tA, tB]
  have h3 : Sat A B segFm v r ↔ Seg (fun x y => tag 0 x y ∈ A) := by
    simp [segFm, Seg, Sat, sat_imp, sat_exR, sat_exN, lt, tA, val]
  have h4 : Sat A B clubFm v r ↔ IsClubSet (fun x y => tag 0 x y ∈ A) {x | tag 1 x x ∈ B} := by
    simp [clubFm, IsClubSet, Sat, sat_imp, sat_exR, lt, C, tA, tB]
  have h5 : Sat A B guessFm v r ↔
      ∃ a, tag 1 a a ∈ B ∧ ∀ x, tag 0 x a ∈ A → (tag 0 x x ∈ B ↔ tag 1 a x ∈ A) := by
    simp [guessFm, Sat, sat_imp, sat_iff, sat_exR, lt, C, X, g, tA, tB]
  simp only [diamondFm, Sat, sat_imp, h1, h2, h3, h4, h5]

/-! ### Diamond and CH -/

lemma card_W : Cardinal.mk W = Cardinal.aleph 1 := by simp [W]

lemma countable_Iio (a : W) : (Set.Iio a).Countable := by
  have h1 := Ordinal.typein_lt_type (α := W) (· < ·) a
  have h1 := Cardinal.lt_ord.mp (h1.trans_eq ((Ordinal.type_toType _).trans (Cardinal.ord_aleph 1).symm))
  rw [Ordinal.card_typein] at h1
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Order.lt_succ_iff, Cardinal.succ_aleph0]
  exact h1

lemma bounded (s : ℕ → W) : ∃ a, ∀ n, s n < a := by
  by_contra hcon
  push Not at hcon
  have h1 : (Set.univ : Set W) ⊆ ⋃ n, Set.Iic (s n) := by
    intro a _
    obtain ⟨n, hn⟩ := hcon a
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have h2 : (Set.univ : Set W).Countable := by
    refine (Set.countable_iUnion fun n => ?_).mono h1
    rw [← Set.Iio_insert]
    exact (countable_Iio _).insert _
  have h3 := h2.le_aleph0
  rw [Cardinal.mk_univ, card_W] at h3
  exact absurd h3 (not_le_of_gt Cardinal.aleph0_lt_aleph_one)

lemma diamond_ch (h : Diamond) : Cardinal.continuum.{0} = Cardinal.aleph 1 := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨j⟩ : Nonempty (ℕ ↪ W) := by
    rw [← Cardinal.le_def, card_W, Cardinal.mk_nat]
    exact Cardinal.aleph0_lt_aleph_one.le
  have hsurj : Function.Surjective fun a : W => {n : ℕ | j n ∈ S a} := by
    intro r
    obtain ⟨a, ha, h⟩ := hS (j '' r) {a | ∀ n, j n < a} (by
      refine ⟨fun x => ?_, fun a ⟨b, hb⟩ h n => ?_⟩
      · obtain ⟨a, ha⟩ := bounded fun n => Nat.casesOn n x fun n => j n
        exact ⟨a, fun n => ha (n + 1), ha 0⟩
      · obtain ⟨c, hc, -, hca⟩ := h b hb
        exact (hc n).trans hca)
    refine ⟨a, ?_⟩
    ext n
    change j n ∈ S a ↔ n ∈ r
    rw [← h (j n) (ha n)]
    exact j.injective.mem_set_image
  have h1 := Cardinal.mk_le_of_surjective hsurj
  rw [Cardinal.mk_set, card_W, Cardinal.mk_nat, Cardinal.two_power_aleph0] at h1
  exact le_antisymm h1 Cardinal.aleph_one_le_continuum

lemma card_Rl : Cardinal.mk Rl = Cardinal.continuum := by
  simp [Rl]

/-! ### The two directions -/

lemma J_inj : Function.Injective fun p : ℕ × ℕ => (p.1 + p.2) * (p.1 + p.2) + p.2 := by
  rintro ⟨n, k⟩ ⟨n', k'⟩ h
  simp only at h
  have h1 : n + k = n' + k' := by
    rcases lt_trichotomy (n + k) (n' + k') with hl | hl | hl
    · nlinarith
    · exact hl
    · nlinarith
  rw [h1] at h
  have h2 : k = k' := Nat.add_left_cancel h
  subst h2
  rw [Nat.add_right_cancel h1]

lemma forward (h : Diamond) : TrueSigma22 diamondFm := by
  have hc : Cardinal.mk W = Cardinal.mk Rl := by rw [card_W, card_Rl, diamond_ch h]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  obtain ⟨S, hS⟩ := h
  let A : Set Rl := {z | (∃ a b : W, a < b ∧ z = tag 0 (e a) (e b)) ∨
    ∃ a x : W, x ∈ S a ∧ z = tag 1 (e a) (e x)}
  have hA0 : ∀ a b : W, tag 0 (e a) (e b) ∈ A ↔ a < b := by
    intro a b
    constructor
    · rintro (⟨a', b', h, h'⟩ | ⟨a', b', h, h'⟩)
      · obtain ⟨-, h1, h2⟩ := tag_inj h'
        rw [e.injective h1, e.injective h2]; exact h
      · exact absurd (tag_inj h').1 (by norm_num)
    · exact fun h => Or.inl ⟨a, b, h, rfl⟩
  have hA1 : ∀ a x : W, tag 1 (e a) (e x) ∈ A ↔ x ∈ S a := by
    intro a x
    constructor
    · rintro (⟨a', b', h, h'⟩ | ⟨a', b', h, h'⟩)
      · exact absurd (tag_inj h').1 (by norm_num)
      · obtain ⟨-, h1, h2⟩ := tag_inj h'
        rw [e.injective h1, e.injective h2]; exact h
    · exact fun h => Or.inr ⟨a, x, h, rfl⟩
  refine ⟨A, fun B => ?_⟩
  rw [sat_diamond]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact e.forall_congr_right.mp fun a h => lt_irrefl a ((hA0 a a).mp h)
  · refine e.forall_congr_right.mp fun a => e.forall_congr_right.mp fun b =>
      e.forall_congr_right.mp fun c => ?_
    simp only [hA0]
    exact fun h h' => h.trans h'
  · refine e.forall_congr_right.mp fun a => e.forall_congr_right.mp fun b => ?_
    simp only [hA0, e.injective.eq_iff]
    exact lt_trichotomy a b
  · rintro ⟨x, hx⟩
    obtain ⟨m, hm, hmin⟩ := (wellFounded_lt (α := W)).has_min (e ⁻¹' {x | tag 2 x x ∈ B})
      ⟨e.symm x, by rw [Set.mem_preimage, e.apply_symm_apply]; exact hx⟩
    refine ⟨e m, hm, e.forall_congr_right.mp fun y hy => ?_⟩
    simp only [hA0]
    exact hmin y hy
  · refine e.forall_congr_right.mp fun a => ?_
    obtain ⟨s, hs⟩ : ∃ s : ℕ → W, ∀ y, y < a → ∃ n, s n = y := by
      by_cases hne : (Set.Iio a).Nonempty
      · obtain ⟨s, hs⟩ := (countable_Iio a).exists_eq_range hne
        exact ⟨s, fun y hy => by
          have : y ∈ Set.range s := hs ▸ hy
          exact this⟩
      · exact ⟨fun _ => a, fun y hy => absurd ⟨y, hy⟩ hne⟩
    refine ⟨Function.extend (fun p : ℕ × ℕ => (p.1 + p.2) * (p.1 + p.2) + p.2)
      (fun p => e (s p.1) p.2) 0, e.forall_congr_right.mp fun y hy => ?_⟩
    obtain ⟨n, hn⟩ := hs y ((hA0 y a).mp hy)
    refine ⟨n, fun k => ?_⟩
    rw [J_inj.extend_apply _ _ (n, k), hn]
  · rintro ⟨hC1, hC2⟩
    obtain ⟨a, ha, hguess⟩ := hS (e ⁻¹' {x | tag 0 x x ∈ B}) (e ⁻¹' {x | tag 1 x x ∈ B}) (by
      refine ⟨fun x => ?_, fun a ⟨b, hb⟩ h => ?_⟩
      · obtain ⟨y, hy, hxy⟩ := hC1 (e x)
        obtain ⟨y, rfl⟩ := e.surjective y
        exact ⟨y, hy, (hA0 _ _).mp hxy⟩
      · refine hC2 (e a) ⟨e b, (hA0 _ _).mpr hb⟩ (e.forall_congr_right.mp fun b' hb' => ?_)
        obtain ⟨c, hc, h1, h2⟩ := h b' ((hA0 _ _).mp hb')
        exact ⟨e c, hc, (hA0 _ _).mpr h1, (hA0 _ _).mpr h2⟩)
    refine ⟨e a, ha, e.forall_congr_right.mp fun x hx => ?_⟩
    rw [hA1]
    exact hguess x ((hA0 _ _).mp hx)

lemma backward (h : TrueSigma22 diamondFm) : Diamond := by
  obtain ⟨A, hA⟩ := h
  simp only [sat_diamond] at hA
  let l : Rl → Rl → Prop := fun x y => tag 0 x y ∈ A
  obtain ⟨⟨h1, h2, h3⟩, -, h5, -⟩ := hA ∅
  have hwf : WellFounded l := by
    rw [WellFounded.wellFounded_iff_has_min]
    rintro D ⟨x, hx⟩
    have hD : {x | tag 2 x x ∈ (fun x => tag 2 x x) '' D} = D := by
      ext y
      constructor
      · rintro ⟨z, hz, he⟩
        rw [← (tag_inj he).2.1]; exact hz
      · exact fun hy => ⟨y, hy, rfl⟩
    have := (hA ((fun x => tag 2 x x) '' D)).2.1
    rw [hD] at this
    exact this ⟨x, hx⟩
  have : IsWellFounded Rl l := ⟨hwf⟩
  have : Std.Trichotomous l := ⟨fun x y hxy hyx => (h3 x y).elim (fun h => absurd h hxy)
    fun h => h.elim id fun h => absurd h hyx⟩
  have : IsTrans Rl l := ⟨h2⟩
  have : IsWellOrder Rl l := {}
  have hseg : ∀ x, (Ordinal.typein l x).card ≤ Cardinal.aleph0 := by
    intro x
    rw [Ordinal.card_typein]
    obtain ⟨e, he⟩ := h5 x
    refine Cardinal.le_aleph0_iff_set_countable.mpr ?_
    refine (Set.countable_range fun n : ℕ => fun k => e ((n + k) * (n + k) + k)).mono fun y hy => ?_
    obtain ⟨n, hn⟩ := he y hy
    exact ⟨n, (funext hn).symm⟩
  have hty : Ordinal.type l = Ordinal.omega 1 := by
    apply le_antisymm
    · refine le_of_forall_lt fun o ho => ?_
      obtain ⟨x, rfl⟩ := Ordinal.typein_surj l ho
      rw [← Cardinal.ord_aleph, Cardinal.lt_ord]
      exact (hseg x).trans_lt Cardinal.aleph0_lt_aleph_one
    · rw [← Cardinal.ord_aleph, Cardinal.ord_le, Ordinal.card_type, card_Rl]
      exact Cardinal.aleph_one_le_continuum
  rw [← Ordinal.type_toType (Ordinal.omega 1)] at hty
  obtain ⟨e⟩ := Ordinal.type_eq.mp hty
  have he : ∀ a b : W, l (e.symm a) (e.symm b) ↔ a < b := fun a b => e.symm.map_rel_iff
  refine ⟨fun a => {x | tag 1 (e.symm a) (e.symm x) ∈ A}, fun X C hC => ?_⟩
  let B : Set Rl := {z | (∃ x ∈ X, z = tag 0 (e.symm x) (e.symm x)) ∨
    ∃ x ∈ C, z = tag 1 (e.symm x) (e.symm x)}
  have hB0 : ∀ x : W, tag 0 (e.symm x) (e.symm x) ∈ B ↔ x ∈ X := by
    intro x
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · rw [e.symm.injective (tag_inj h).2.1]; exact hy
      · exact absurd (tag_inj h).1 (by norm_num)
    · exact fun h => Or.inl ⟨x, h, rfl⟩
  have hB1 : ∀ x : W, tag 1 (e.symm x) (e.symm x) ∈ B ↔ x ∈ C := by
    intro x
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact absurd (tag_inj h).1 (by norm_num)
      · rw [e.symm.injective (tag_inj h).2.1]; exact hy
    · exact fun h => Or.inr ⟨x, h, rfl⟩
  obtain ⟨a, ha, hg⟩ := (hA B).2.2.2 (by
    refine ⟨fun x => ?_, fun a ⟨b, hb⟩ h => ?_⟩
    · obtain ⟨x, rfl⟩ := e.symm.surjective x
      obtain ⟨y, hy, hxy⟩ := hC.1 x
      exact ⟨e.symm y, (hB1 y).mpr hy, (he _ _).mpr hxy⟩
    · obtain ⟨a, rfl⟩ := e.symm.surjective a
      obtain ⟨b, rfl⟩ := e.symm.surjective b
      refine (hB1 a).mpr (hC.2 a ⟨b, (he _ _).mp hb⟩ fun b' hb' => ?_)
      obtain ⟨c, hc, h6, h7⟩ := h (e.symm b') ((he _ _).mpr hb')
      obtain ⟨c, rfl⟩ := e.symm.surjective c
      exact ⟨c, (hB1 c).mp hc, (he _ _).mp h6, (he _ _).mp h7⟩)
  obtain ⟨a, rfl⟩ := e.symm.surjective a
  refine ⟨a, (hB1 a).mp ha, fun x hx => ?_⟩
  rw [← hB0 x]
  exact hg (e.symm x) ((he _ _).mpr hx)

end P353446

theorem OMA.solution : type_of% @OMA.S_mo_353446.main :=
  ⟨⟨P353446.forward, P353446.backward⟩, P353446.diamond_ch⟩
