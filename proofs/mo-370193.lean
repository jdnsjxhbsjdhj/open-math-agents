import OMAStatements.S_mo_370193

/-!
A recursively enumerable sequence of computable well-orders has a computable ordered sum, whose type is
at least each of the types in the sequence.
-/

open OMA.S_mo_370193
open Nat.Partrec (Code)

namespace P370193

/-- There is a computable well-order of type o. -/
def Comp (o : Ordinal.{0}) : Prop := ∃ R : ℕ → ℕ → Bool, Computable₂ R ∧ HasType R o

lemma comp_iff (o : Ordinal.{0}) : Comp o ↔ ∃ c, Codes c o := by
  constructor
  · rintro ⟨R, hR, h⟩
    have h1 : Computable fun n : ℕ => (R n.unpair.1 n.unpair.2).toNat := by
      have h2 : Computable fun n : ℕ => R n.unpair.1 n.unpair.2 :=
        hR.comp (Computable.fst.comp Computable.unpair) (Computable.snd.comp Computable.unpair)
      refine (Computable.cond h2 (Computable.const 1) (Computable.const 0)).of_eq fun n => ?_
      cases R n.unpair.1 n.unpair.2 <;> rfl
    obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h1.partrec)
    refine ⟨c, R, fun x y => ?_, h⟩
    rw [hc]
    simp
  · rintro ⟨c, R, hc, h⟩
    refine ⟨R, ?_, h⟩
    have h1 : Partrec fun p : ℕ × ℕ => c.eval (Nat.pair p.1 p.2) :=
      Nat.Partrec.Code.eval_part.comp (Computable.const c) (Primrec₂.natPair.to_comp)
    have h2 : Computable fun p : ℕ × ℕ => (R p.1 p.2).toNat :=
      h1.of_eq_tot fun p => by rw [hc]; exact Part.mem_some _
    have h3 : Computable fun p : ℕ × ℕ => decide ((R p.1 p.2).toNat = 1) :=
      (Primrec.eq.decide.to_comp).comp h2 (Computable.const 1)
    exact h3.of_eq fun p => by cases R p.1 p.2 <;> rfl

lemma type_countable {R : ℕ → ℕ → Bool} {o : Ordinal.{0}} (h : HasType R o) :
    o < Ordinal.omega 1 := by
  obtain ⟨f, -, -, h3⟩ := h
  have h1 : (Set.Iio o).Countable := by
    refine (Set.countable_range f).mono fun a ha => ?_
    obtain ⟨x, -, hx⟩ := (h3 a).mp ha
    exact ⟨x, hx⟩
  have h2 := Cardinal.mk_Iio_ordinal o
  have h4 : Cardinal.mk (Set.Iio o) ≤ Cardinal.aleph0 := h1.le_aleph0
  rw [h2, Cardinal.lift_le_aleph0] at h4
  rw [← Cardinal.ord_aleph, Cardinal.lt_ord]
  exact h4.trans_lt Cardinal.aleph0_lt_aleph_one

/-- Order types are unique. -/
lemma type_le {R : ℕ → ℕ → Bool} {o o' : Ordinal.{0}} (h : HasType R o) (h' : HasType R o') :
    o ≤ o' := by
  obtain ⟨f, a1, a2, a3⟩ := h
  obtain ⟨f', b1, b2, b3⟩ := h'
  have key : ∀ x, R x x = true → f x ≤ f' x := by
    intro x
    induction hx : f x using WellFoundedLT.induction generalizing x with
    | _ a ih =>
    intro hxx
    subst hx
    refine le_of_forall_lt fun b hb => ?_
    obtain ⟨y, hy, rfl⟩ := (a3 b).mp (hb.trans ((a3 _).mpr ⟨x, hxx, rfl⟩))
    refine (ih _ hb y rfl hy).trans_lt ?_
    refine lt_of_le_of_ne ((b1 y x hy hxx).mp ((a1 y x hy hxx).mpr hb.le)) fun he => ?_
    exact hb.ne (congrArg f (b2 y x hy hxx he))
  refine le_of_forall_lt fun b hb => ?_
  obtain ⟨y, hy, rfl⟩ := (a3 b).mp hb
  exact (key y hy).trans_lt ((b3 _).mpr ⟨y, hy, rfl⟩)

lemma toNat_inj {a b : Bool} (h : a.toNat = b.toNat) : a = b := by
  revert h; cases a <;> cases b <;> simp

lemma eval_unique {c : Code} {R R' : ℕ → ℕ → Bool}
    (h : ∀ x y, c.eval (Nat.pair x y) = Part.some (R x y).toNat)
    (h' : ∀ x y, c.eval (Nat.pair x y) = Part.some (R' x y).toNat) : R = R' := by
  funext x y
  exact toNat_inj (Part.some_inj.mp ((h x y).symm.trans (h' x y)))

lemma ck_lt : omegaCK < Ordinal.omega 1 := by
  classical
  let t : Code → Ordinal.{0} := fun c => if h : ∃ o, Codes c o then h.choose + 1 else 0
  have h1 : ∀ c, t c < Ordinal.omega 1 := by
    intro c
    by_cases h : ∃ o, Codes c o
    · simp only [t, h, dif_pos]
      obtain ⟨R, -, hR⟩ := h.choose_spec
      exact (Cardinal.isSuccLimit_omega 1).succ_lt (type_countable hR)
    · simp only [t, h, dif_neg, not_false_eq_true]
      exact Ordinal.omega_pos 1
  refine lt_of_le_of_lt ?_ (Ordinal.iSup_lt_omega_one h1)
  refine csSup_le' ?_
  rintro o ⟨c, hc⟩
  have h : ∃ o, Codes c o := ⟨o, hc⟩
  have hle : t c ≤ ⨆ c, t c := le_ciSup (Ordinal.bddAbove_of_small) c
  refine le_trans ?_ hle
  simp only [t, h, dif_pos]
  obtain ⟨R, hR, h1⟩ := hc
  obtain ⟨R', hR', h2⟩ := h.choose_spec
  rw [← eval_unique hR hR'] at h2
  exact (type_le h1 h2).trans (Order.le_succ _)

lemma bdd : BddAbove {o : Ordinal.{0} | ∃ c, Codes c o} :=
  ⟨Ordinal.omega 1, fun _ ⟨_, _, _, h⟩ => (type_countable h).le⟩

lemma comp_down {o o' : Ordinal.{0}} (h : Comp o) (hlt : o' < o) : Comp o' := by
  obtain ⟨R, hR, f, h1, h2, h3⟩ := h
  obtain ⟨a, ha, hfa⟩ := (h3 o').mp hlt
  have hbelow : Computable fun x : ℕ => R x a && !(decide (x = a)) :=
    (Primrec.and.to_comp).comp (hR.comp Computable.id (Computable.const a))
      ((Primrec.not.to_comp).comp ((Primrec.eq.decide.to_comp).comp Computable.id (Computable.const a)))
  have hb : ∀ x, R x x = true → ((R x a && !(decide (x = a))) = true ↔ f x < o') := by
    intro x hx
    rw [Bool.and_eq_true, h1 x a hx ha, Bool.not_eq_true', decide_eq_false_iff_not, ← hfa]
    constructor
    · rintro ⟨h4, h5⟩
      exact lt_of_le_of_ne h4 fun h => h5 (h2 x a hx ha h)
    · intro h
      exact ⟨h.le, fun h5 => h.ne (congrArg f h5)⟩
  refine ⟨fun x y => R x y && ((R x a && !(decide (x = a))) && (R y a && !(decide (y = a)))), ?_, f, ?_, ?_, ?_⟩
  · exact (Primrec.and.to_comp).comp hR
      ((Primrec.and.to_comp).comp (hbelow.comp Computable.fst) (hbelow.comp Computable.snd))
  · intro x y hx hy
    rw [Bool.and_eq_true, Bool.and_eq_true] at hx hy
    rw [Bool.and_eq_true, Bool.and_eq_true, ← h1 x y hx.1 hy.1]
    exact ⟨fun h => h.1, fun h => ⟨h, hx.2.1, hy.2.1⟩⟩
  · intro x y hx hy
    rw [Bool.and_eq_true] at hx hy
    exact h2 x y hx.1 hy.1
  · intro b
    constructor
    · intro hbo
      obtain ⟨x, hx, rfl⟩ := (h3 b).mp (hbo.trans hlt)
      refine ⟨x, ?_, rfl⟩
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨hx, (hb x hx).mpr hbo, (hb x hx).mpr hbo⟩
    · rintro ⟨x, hx, rfl⟩
      rw [Bool.and_eq_true, Bool.and_eq_true] at hx
      exact (hb x hx.1).mp hx.2.1

lemma comp_succ {o : Ordinal.{0}} (h : Comp o) : Comp (o + 1) := by
  obtain ⟨R, hR, f, h1, h2, h3⟩ := h
  have hf : ∀ x, R x x = true → f x < o := fun x hx => (h3 _).mpr ⟨x, hx, rfl⟩
  let Q : ℕ → ℕ → Bool := fun x y =>
    cond (decide (y = 0)) (cond (decide (x = 0)) true (R (x - 1) (x - 1)))
      (cond (decide (x = 0)) false (R (x - 1) (y - 1)))
  have q00 : Q 0 0 = true := rfl
  have qs0 : ∀ x, Q (x + 1) 0 = R x x := fun x => rfl
  have q0s : ∀ y, Q 0 (y + 1) = false := fun y => rfl
  have qss : ∀ x y, Q (x + 1) (y + 1) = R x y := fun x y => rfl
  refine ⟨Q, ?_, fun x => Nat.casesOn x o f, ?_, ?_, ?_⟩
  · have hz : Computable fun n : ℕ => decide (n = 0) :=
      (Primrec.eq.decide.to_comp).comp Computable.id (Computable.const 0)
    have hp : Computable fun n : ℕ => n - 1 := (Primrec.pred.to_comp).of_eq fun n => rfl
    exact Computable.cond (hz.comp Computable.snd)
      (Computable.cond (hz.comp Computable.fst) (Computable.const true)
        (hR.comp (hp.comp Computable.fst) (hp.comp Computable.fst)))
      (Computable.cond (hz.comp Computable.fst) (Computable.const false)
        (hR.comp (hp.comp Computable.fst) (hp.comp Computable.snd)))
  · rintro (_ | x) (_ | y) hx hy
    · simp [q00]
    · rw [qss] at hy
      rw [q0s]
      simpa using hf y hy
    · rw [qss] at hx
      rw [qs0]
      simpa [hx] using (hf x hx).le
    · rw [qss] at hx hy ⊢
      exact h1 x y hx hy
  · rintro (_ | x) (_ | y) hx hy he
    · rfl
    · rw [qss] at hy
      exact absurd he (hf y hy).ne'
    · rw [qss] at hx
      exact absurd he (hf x hx).ne
    · rw [qss] at hx hy
      rw [h2 x y hx hy he]
  · intro a
    rw [Order.lt_add_one_iff]
    constructor
    · intro ha
      rcases ha.lt_or_eq with h | rfl
      · obtain ⟨x, hx, hxa⟩ := (h3 a).mp h
        exact ⟨x + 1, by rw [qss]; exact hx, hxa⟩
      · exact ⟨0, q00, rfl⟩
    · rintro ⟨_ | x, hx, rfl⟩
      · exact le_rfl
      · rw [qss] at hx
        exact (hf x hx).le

lemma lt_ck_iff (o : Ordinal.{0}) : o < omegaCK ↔ ∃ c, Codes c o := by
  constructor
  · intro h
    obtain ⟨o', ho', hlt⟩ := exists_lt_of_lt_csSup' h
    exact (comp_iff o).mp (comp_down ((comp_iff o').mpr ho') hlt)
  · intro h
    have h1 : ∃ c, Codes c (o + 1) := (comp_iff _).mp (comp_succ ((comp_iff o).mpr h))
    exact (Order.lt_succ o).trans_le (le_csSup bdd h1)

/-- Partial sums. -/
noncomputable def sums (o : ℕ → Ordinal.{0}) : ℕ → Ordinal.{0}
  | 0 => 0
  | n + 1 => sums o n + o n

lemma sums_mono (o : ℕ → Ordinal.{0}) : Monotone (sums o) :=
  monotone_nat_of_le_succ fun n => le_self_add

/-- The computable ordered sum. -/
lemma comp_sum (G : ℕ × ℕ → Bool) (hG : Computable G) (o : ℕ → Ordinal.{0})
    (h : ∀ i, HasType (fun x y => G (i, Nat.pair x y)) (o i)) : ∃ s, Comp s ∧ ∀ i, o i ≤ s := by
  choose f h1 h2 h3 using h
  have hf : ∀ i x, G (i, Nat.pair x x) = true → f i x < o i := fun i x hx => (h3 i _).mpr ⟨x, hx, rfl⟩
  have hbd : BddAbove (Set.range (sums o)) := Ordinal.bddAbove_of_small
  refine ⟨⨆ i, sums o i, ⟨fun s t =>
    (G (s.unpair.1, Nat.pair s.unpair.2 s.unpair.2) && G (t.unpair.1, Nat.pair t.unpair.2 t.unpair.2)) &&
      (decide (s.unpair.1 < t.unpair.1) || (decide (s.unpair.1 = t.unpair.1) &&
        G (s.unpair.1, Nat.pair s.unpair.2 t.unpair.2))), ?_, fun s => sums o s.unpair.1 + f s.unpair.1 s.unpair.2,
        ?_, ?_, ?_⟩, ?_⟩
  · have u1 : Computable fun n : ℕ => n.unpair.1 := Computable.fst.comp Computable.unpair
    have u2 : Computable fun n : ℕ => n.unpair.2 := Computable.snd.comp Computable.unpair
    have hp : Computable₂ Nat.pair := Primrec₂.natPair.to_comp
    have hfld : Computable fun s : ℕ => G (s.unpair.1, Nat.pair s.unpair.2 s.unpair.2) :=
      hG.comp (u1.pair (hp.comp u2 u2))
    refine (Primrec.and.to_comp).comp
      ((Primrec.and.to_comp).comp (hfld.comp Computable.fst) (hfld.comp Computable.snd))
      ((Primrec.or.to_comp).comp ?_ ((Primrec.and.to_comp).comp ?_ ?_))
    · exact (Primrec.nat_lt.decide.to_comp).comp (u1.comp Computable.fst) (u1.comp Computable.snd)
    · exact (Primrec.eq.decide.to_comp).comp (u1.comp Computable.fst) (u1.comp Computable.snd)
    · exact hG.comp ((u1.comp Computable.fst).pair (hp.comp (u2.comp Computable.fst) (u2.comp Computable.snd)))
  · intro s t hs ht
    have hs' : G (s.unpair.1, Nat.pair s.unpair.2 s.unpair.2) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs; exact hs.1.1
    have ht' : G (t.unpair.1, Nat.pair t.unpair.2 t.unpair.2) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true] at ht; exact ht.1.1
    beta_reduce
    rw [hs', ht']
    simp only [Bool.and_self, Bool.true_and, Bool.or_eq_true, decide_eq_true_iff, Bool.and_eq_true]
    rcases lt_trichotomy s.unpair.1 t.unpair.1 with hlt | heq | hlt
    · refine ⟨fun _ => ?_, fun _ => Or.inl hlt⟩
      have e1 : sums o s.unpair.1 + f s.unpair.1 s.unpair.2 < sums o (s.unpair.1 + 1) :=
        (add_lt_add_iff_left _).mpr (hf _ _ hs')
      exact (e1.le.trans (sums_mono o hlt)).trans le_self_add
    · rw [← heq] at ht' ⊢
      rw [add_le_add_iff_left, ← h1 _ _ _ hs' ht']
      simp
    · refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h
        · exact absurd h hlt.le.not_gt
        · exact absurd h.1 hlt.ne'
      · have e1 : sums o t.unpair.1 + f t.unpair.1 t.unpair.2 < sums o (t.unpair.1 + 1) :=
          (add_lt_add_iff_left _).mpr (hf _ _ ht')
        exact absurd h (not_le_of_gt ((e1.trans_le (sums_mono o hlt)).trans_le le_self_add))
  · intro s t hs ht he
    have hs' : G (s.unpair.1, Nat.pair s.unpair.2 s.unpair.2) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true] at hs; exact hs.1.1
    have ht' : G (t.unpair.1, Nat.pair t.unpair.2 t.unpair.2) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true] at ht; exact ht.1.1
    have aux : ∀ {s t : ℕ}, G (s.unpair.1, Nat.pair s.unpair.2 s.unpair.2) = true →
        s.unpair.1 < t.unpair.1 →
        sums o s.unpair.1 + f s.unpair.1 s.unpair.2 < sums o t.unpair.1 + f t.unpair.1 t.unpair.2 := by
      intro s t hs' hlt
      have e1 : sums o s.unpair.1 + f s.unpair.1 s.unpair.2 < sums o (s.unpair.1 + 1) :=
        (add_lt_add_iff_left _).mpr (hf _ _ hs')
      exact (e1.trans_le (sums_mono o hlt)).trans_le le_self_add
    rcases lt_trichotomy s.unpair.1 t.unpair.1 with hlt | heq | hlt
    · exact absurd he (aux hs' hlt).ne
    · simp only [← heq] at he ht'
      have h5 := h2 _ _ _ hs' ht' ((add_right_inj _).mp he)
      rw [← Nat.pair_unpair s, ← Nat.pair_unpair t, heq, h5]
    · exact absurd he (aux ht' hlt).ne'
  · intro a
    constructor
    · intro ha
      obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup' ha
      classical
      have hex : ∃ n, a < sums o n := ⟨n, hn⟩
      obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
        have := Nat.find_spec hex
        rw [h0] at this
        exact absurd this (by simp [sums])
      have h5 : a < sums o m + o m := by
        have := Nat.find_spec hex
        rw [hm] at this; exact this
      have h6 : sums o m ≤ a := not_lt.mp (Nat.find_min hex (by omega))
      have h7 : a - sums o m < o m := by
        rw [← add_lt_add_iff_left (sums o m), Ordinal.add_sub_cancel_of_le h6]; exact h5
      obtain ⟨x, hx, hxa⟩ := (h3 m _).mp h7
      refine ⟨Nat.pair m x, ?_, ?_⟩
      · simp only [Nat.unpair_pair]
        have hx' : G (m, Nat.pair x x) = true := hx
        rw [hx']; simp
      · beta_reduce
        rw [Nat.unpair_pair]
        change sums o m + f m x = a
        rw [hxa, Ordinal.add_sub_cancel_of_le h6]
    · rintro ⟨s, hs, rfl⟩
      have hs' : G (s.unpair.1, Nat.pair s.unpair.2 s.unpair.2) = true := by
        rw [Bool.and_eq_true, Bool.and_eq_true] at hs; exact hs.1.1
      have e1 : sums o s.unpair.1 + f s.unpair.1 s.unpair.2 < sums o (s.unpair.1 + 1) :=
        (add_lt_add_iff_left _).mpr (hf _ _ hs')
      exact e1.trans_le (le_ciSup hbd _)
  · intro i
    exact (le_add_self : o i ≤ sums o i + o i).trans (le_ciSup hbd (i + 1))

/-- A computable enumeration of a recursively enumerable set of programs. -/
lemma enumerate {p : Code → Prop} (hp : REPred p) :
    ∃ h : ℕ → Option Code, Computable h ∧ (∀ n c, h n = some c → p c) ∧ ∀ c, p c → ∃ n, h n = some c := by
  obtain ⟨e, he⟩ := Nat.Partrec.Code.exists_code.mp hp
  have key : ∀ c : Code, p c ↔ (e.eval (Encodable.encode c)).Dom := by
    intro c
    rw [he]
    simp [Part.assert, Part.bind]
  refine ⟨fun n => (Nat.Partrec.Code.evaln n.unpair.1 e n.unpair.2).bind
    fun _ => (Encodable.decode n.unpair.2 : Option Code), ?_, ?_, ?_⟩
  · have u1 : Computable fun n : ℕ => n.unpair.1 := Computable.fst.comp Computable.unpair
    have u2 : Computable fun n : ℕ => n.unpair.2 := Computable.snd.comp Computable.unpair
    refine Computable.option_bind ?_ ((Computable.decode.comp u2).comp Computable.fst)
    exact Nat.Partrec.Code.primrec_evaln.to_comp.comp ((u1.pair (Computable.const e)).pair u2)
  · intro n c h
    rw [Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, hc⟩ := h
    have h1 := Nat.Partrec.Code.evaln_sound hx
    have h2 : Encodable.encode c = n.unpair.2 := by
      have h4 : (Encodable.decode n.unpair.2 : Option Code) = some (Denumerable.ofNat Code n.unpair.2) :=
        Denumerable.decode_eq_ofNat _ _
      rw [h4] at hc
      rw [← Option.some.inj hc, Denumerable.encode_ofNat]
    rw [key, h2]
    exact Part.dom_iff_mem.mpr ⟨x, h1⟩
  · intro c hc
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp ((key c).mp hc)
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hx
    refine ⟨Nat.pair k (Encodable.encode c), ?_⟩
    simp only [Nat.unpair_pair, Encodable.encodek]
    rw [Option.mem_def.mp hk]; rfl

lemma re_bound {p : Code → Prop} (hp : REPred p) (hs : ∀ c, p c → ∃ o, Codes c o) :
    ∃ s, Comp s ∧ ∀ c o, p c → Codes c o → o ≤ s := by
  classical
  obtain ⟨h, hh, h1, h2⟩ := enumerate hp
  have hR : ∀ c, ∃ R : ℕ → ℕ → Bool, p c → ∀ x y, c.eval (Nat.pair x y) = Part.some (R x y).toNat := by
    intro c
    by_cases hc : p c
    · obtain ⟨o, R, hR, -⟩ := hs c hc
      exact ⟨R, fun _ => hR⟩
    · exact ⟨fun _ _ => false, fun h => absurd h hc⟩
  choose R hR using hR
  let G : ℕ × ℕ → Bool := fun q => match h q.1 with
    | none => false
    | some c => R c q.2.unpair.1 q.2.unpair.2
  have hG : Computable G := by
    have hv : Partrec fun q : ℕ × ℕ => (Option.casesOn (h q.1) (Part.some 0) fun c => c.eval q.2 : Part ℕ) := by
      refine Partrec.optionCasesOn_right (hh.comp Computable.fst) (Computable.const 0) ?_
      exact Nat.Partrec.Code.eval_part.comp Computable.snd (Computable.snd.comp Computable.fst)
    have hv2 : Computable fun q => (G q).toNat := by
      refine hv.of_eq_tot fun q => ?_
      simp only [G]
      cases hq : h q.1 with
      | none => exact Part.mem_some _
      | some c =>
        have := hR c (h1 _ _ hq) q.2.unpair.1 q.2.unpair.2
        rw [Nat.pair_unpair] at this
        simp only [this]
        exact Part.mem_some _
    refine ((Primrec.eq.decide.to_comp).comp hv2 (Computable.const 1)).of_eq fun q => ?_
    cases G q <;> rfl
  have hGR : ∀ i c R', h i = some c → (∀ x y, c.eval (Nat.pair x y) = Part.some (R' x y).toNat) →
      (fun x y => G (i, Nat.pair x y)) = R' := by
    intro i c R' hi hR'
    rw [← eval_unique (hR c (h1 _ _ hi)) hR']
    funext x y
    simp only [G, hi, Nat.unpair_pair]
  have hty : ∀ i, ∃ o, HasType (fun x y => G (i, Nat.pair x y)) o := by
    intro i
    cases hi : h i with
    | none =>
      have : (fun x y => G (i, Nat.pair x y)) = fun _ _ => false := by
        funext x y; simp only [G, hi]
      rw [this]
      exact ⟨0, fun _ => 0, by simp, by simp, by simp⟩
    | some c =>
      obtain ⟨o, R', hR', ho⟩ := hs c (h1 _ _ hi)
      rw [hGR i c R' hi hR']
      exact ⟨o, ho⟩
  choose o ho using hty
  obtain ⟨s, hs1, hs2⟩ := comp_sum G hG o ho
  refine ⟨s, hs1, ?_⟩
  rintro c o' hc ⟨R', hR', ho'⟩
  obtain ⟨i, hi⟩ := h2 c hc
  have h5 := ho i
  rw [hGR i c R' hi hR'] at h5
  exact (type_le ho' h5).trans (hs2 i)

lemma ordinal_lt {S : Type} [Primcodable S] {wo : Code → S} (hw : Computable wo) {T : S → Prop}
    (hT : REPred T) (hs : Sound wo T) : proofOrdinal wo T < omegaCK := by
  have hp : REPred fun c => T (wo c) := Partrec.comp hT hw
  obtain ⟨s, h1, h2⟩ := re_bound hp hs
  refine lt_of_le_of_lt (csSup_le' ?_) ((lt_ck_iff s).mpr ((comp_iff s).mp h1))
  rintro o ⟨c, hc, ho⟩
  exact h2 c o hc ho

end P370193

open P370193 in
theorem OMA.solution : type_of% @OMA.S_mo_370193.main := by
  refine ⟨⟨ck_lt, lt_ck_iff⟩, ?_⟩
  intro S _ wo hw hinj
  have hle : ∀ T : S → Prop, proofOrdinal wo T ≤ omegaCK := by
    intro T
    refine csSup_le' ?_
    rintro o ⟨c, -, ho⟩
    exact ((lt_ck_iff o).mpr ⟨c, ho⟩).le
  refine ⟨hle, ?_, fun T hT hs => ordinal_lt hw hT hs, ?_, ?_⟩
  · rintro gamma hg ⟨T, hT⟩
    exact absurd (hT.trans_le (hle T)) (not_lt_of_ge hg)
  · intro T hT
    have h1 : proofOrdinal wo T = omegaCK := by
      unfold proofOrdinal omegaCK
      congr 1
      ext o
      exact ⟨fun ⟨c, _, ho⟩ => ⟨c, ho⟩, fun ⟨c, ho⟩ => ⟨c, (hT _).mpr ⟨c, rfl, o, ho⟩, ho⟩⟩
    refine ⟨h1, fun hre => ?_⟩
    have hs : Sound wo T := by
      intro c hc
      obtain ⟨c', he, ho⟩ := (hT _).mp hc
      rw [hinj he]; exact ho
    exact absurd h1 (ordinal_lt hw hre hs).ne
  · intro gamma hg
    obtain ⟨c, hc⟩ := (comp_iff _).mp (comp_succ ((comp_iff gamma).mpr ((lt_ck_iff gamma).mp hg)))
    refine ⟨fun s => s = wo c, ?_, ?_, ?_⟩
    · classical
      exact ComputablePred.to_re ⟨fun a => inferInstance,
        (Primrec.eq.decide.to_comp).comp Computable.id (Computable.const (wo c))⟩
    · intro c' hc'
      rw [hinj hc']; exact ⟨_, hc⟩
    · refine (Order.lt_succ gamma).trans_le (le_csSup ?_ ⟨c, rfl, hc⟩)
      exact ⟨Ordinal.omega 1, fun _ ⟨_, _, _, _, h⟩ => (type_countable h).le⟩
