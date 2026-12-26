import OMAStatements.S_mo_451816

/-!
# Concatenating all well-orders computable from an oracle

Source: https://mathoverflow.net/questions/451816
Credit: @Kay0k1
-/

namespace Mo451816

open OMA.S_mo_451816

/-! ### Computability -/

lemma compIn_iff (w F : ℕ → ℕ) : CompIn w F ↔
    Nat.RecursiveIn {(fun n => Part.some (w n) : ℕ →. ℕ)} (fun n => Part.some (F n)) := by
  unfold CompIn ComputableIn
  exact RecursiveIn.iff_nat

lemma compIn_self (w : ℕ → ℕ) : CompIn w w :=
  (compIn_iff w w).2 (.oracle _ rfl)

lemma compIn_primrec (w F : ℕ → ℕ) (h : Primrec F) : CompIn w F := h.computableIn

lemma compIn_comp {w F G : ℕ → ℕ} (hF : CompIn w F) (hG : CompIn w G) :
    CompIn w fun n => F (G n) := by
  rw [compIn_iff] at *
  refine (Nat.RecursiveIn.comp hF hG).of_eq fun n => ?_
  simp

lemma compIn_pair {w F G : ℕ → ℕ} (hF : CompIn w F) (hG : CompIn w G) :
    CompIn w fun n => Nat.pair (F n) (G n) := by
  rw [compIn_iff] at *
  refine (Nat.RecursiveIn.pair hF hG).of_eq fun n => ?_
  simp [Seq.seq]

lemma compIn_trans {w E F : ℕ → ℕ} (hF : CompIn E F) (hE : CompIn w E) : CompIn w F := by
  rw [compIn_iff] at *
  refine hF.subst ?_
  rintro g rfl
  exact hE

lemma compIn_sec {w E : ℕ → ℕ} (hE : CompIn w E) (e : ℕ) : CompIn w (sec E e) :=
  compIn_comp (F := E) (G := fun p => Nat.pair e p) hE
    (compIn_primrec w _ (Primrec₂.natPair.comp (Primrec.const e) Primrec.id))

lemma compIn_concat (E : ℕ → ℕ) : CompIn E (concat E) := by
  let pre : ℕ → ℕ := fun p => Nat.pair (Nat.unpair (Nat.unpair p).1).1
    (Nat.pair (Nat.unpair (Nat.unpair p).1).2 (Nat.unpair (Nat.unpair p).2).2)
  let post : ℕ → ℕ := fun q =>
    if (Nat.unpair (Nat.unpair (Nat.unpair q).1).1).1 <
        (Nat.unpair (Nat.unpair (Nat.unpair q).1).2).1 then 1
    else if (Nat.unpair (Nat.unpair (Nat.unpair q).1).1).1 =
        (Nat.unpair (Nat.unpair (Nat.unpair q).1).2).1 then (Nat.unpair q).2 else 0
  have l : ∀ {f : ℕ → ℕ}, Primrec f → Primrec fun p => (Nat.unpair (f p)).1 :=
    fun h => Primrec.fst.comp (Primrec.unpair.comp h)
  have r : ∀ {f : ℕ → ℕ}, Primrec f → Primrec fun p => (Nat.unpair (f p)).2 :=
    fun h => Primrec.snd.comp (Primrec.unpair.comp h)
  have hpre : Primrec pre := Primrec₂.natPair.comp (l (l Primrec.id))
    (Primrec₂.natPair.comp (r (l Primrec.id)) (r (r Primrec.id)))
  have hpost : Primrec post := by
    refine Primrec.ite ?_ (Primrec.const 1) (Primrec.ite ?_ (r Primrec.id) (Primrec.const 0))
    · exact Primrec.nat_lt.comp (l (l (l Primrec.id))) (l (r (l Primrec.id)))
    · exact Primrec.eq.comp (l (l (l Primrec.id))) (l (r (l Primrec.id)))
  have h := compIn_comp (compIn_primrec E post hpost) (compIn_pair (compIn_primrec E id Primrec.id)
    (compIn_comp (compIn_self E) (compIn_primrec E pre hpre)))
  have e : concat E = fun n => post (Nat.pair (id n) (E (pre n))) := by
    funext n
    simp [post, pre, concat]
  rw [e]
  exact h

/-! ### Countability -/

/-- Programs with an oracle. -/
inductive OC
  | zero | succ | left | right | oracle
  | pair (a b : OC) | comp (a b : OC) | prec (a b : OC) | rfind (a : OC)

/-- An injective translation to programs without an oracle. -/
def OC.tr : OC → Nat.Partrec.Code
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => .rfind' .zero
  | .pair a b => .pair a.tr b.tr
  | .comp a b => .comp a.tr b.tr
  | .prec a b => .prec a.tr b.tr
  | .rfind a => .rfind' (.rfind' a.tr)

lemma OC.tr_inj : Function.Injective OC.tr := by
  intro a
  induction a with
  | zero | succ | left | right | oracle => intro b h; cases b <;> simp_all [OC.tr]
  | pair a b h1 h2 | comp a b h1 h2 | prec a b h1 h2 =>
    intro c h
    cases c <;> simp only [OC.tr, reduceCtorEq, Nat.Partrec.Code.pair.injEq,
      Nat.Partrec.Code.comp.injEq, Nat.Partrec.Code.prec.injEq] at h
    rw [h1 h.1, h2 h.2]
  | rfind a h1 =>
    intro c h
    cases c <;> simp only [OC.tr, reduceCtorEq, Nat.Partrec.Code.rfind'.injEq] at h
    rw [h1 h]

instance : Countable OC := OC.tr_inj.countable

/-- Evaluation. -/
def OC.ev (g : ℕ →. ℕ) : OC → (ℕ →. ℕ)
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => (Nat.unpair n).1
  | .right => fun n => (Nat.unpair n).2
  | .oracle => g
  | .pair a b => fun n => (Nat.pair <$> a.ev g n <*> b.ev g n)
  | .comp a b => fun n => b.ev g n >>= a.ev g
  | .prec a b => fun p =>
        let (x, n) := Nat.unpair p
        n.rec (a.ev g x) fun y IH => do
          let i ← IH
          b.ev g (Nat.pair x (Nat.pair y i))
  | .rfind a => fun x => Nat.rfind fun n => (fun m => m = 0) <$> a.ev g (Nat.pair x n)

lemma exists_code (g f : ℕ →. ℕ) (h : Nat.RecursiveIn {g} f) : ∃ c : OC, c.ev g = f := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | oracle k hk => exact ⟨.oracle, hk.symm⟩
  | pair _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    exact ⟨.pair a b, rfl⟩
  | comp _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    exact ⟨.comp a b, rfl⟩
  | prec _ _ h1 h2 =>
    obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    exact ⟨.prec a b, rfl⟩
  | rfind _ h1 =>
    obtain ⟨a, rfl⟩ := h1
    exact ⟨.rfind a, rfl⟩

lemma countable_comp (w : ℕ → ℕ) : {F | CompIn w F ∧ IsWO F}.Countable := by
  have h : ∀ F : {F | CompIn w F ∧ IsWO F}, ∃ c : OC,
      c.ev (fun n => Part.some (w n)) = fun n => Part.some (F.1 n) := fun F =>
    exists_code _ _ ((compIn_iff w F.1).1 F.2.1)
  choose c hc using h
  refine Function.Injective.countable (f := c) fun F G h => ?_
  apply Subtype.ext
  funext n
  have h1 := hc F
  rw [h, hc G] at h1
  exact (Part.some_injective (congrFun h1 n)).symm

/-! ### The standard order and lists -/

/-- The usual order of the natural numbers. -/
def std : ℕ → ℕ := fun p => if (Nat.unpair p).1 < (Nat.unpair p).2 then 1 else 0

lemma std_primrec : Primrec std :=
  Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair)) (Primrec.const 1) (Primrec.const 0)

lemma rel_std : CRel std = fun m n => m < n := by
  funext m n
  simp [CRel, std]

lemma isWO_std : IsWO std := by
  unfold IsWO
  rw [rel_std]
  infer_instance

lemma sec_mk (f : ℕ → ℕ → ℕ) (e : ℕ) :
    sec (fun p => f (Nat.unpair p).1 (Nat.unpair p).2) e = f e := by
  funext p
  simp [sec]

lemma exists_lists (w : ℕ → ℕ) : ∃ E, Lists w E := by
  have hn : {F | CompIn w F ∧ IsWO F}.Nonempty :=
    ⟨std, compIn_primrec w _ std_primrec, isWO_std⟩
  obtain ⟨f, hf⟩ := (countable_comp w).exists_eq_range hn
  refine ⟨fun p => f (Nat.unpair p).1 (Nat.unpair p).2, fun F => ?_⟩
  have h1 : (CompIn w F ∧ IsWO F) ↔ F ∈ Set.range f := by rw [← hf]; rfl
  rw [h1]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e, (sec_mk f e).symm⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e, (sec_mk f e).symm⟩

/-! ### The concatenation -/

lemma rel_concat (E : ℕ → ℕ) (u v : ℕ) : CRel (concat E) u v ↔
    (Nat.unpair u).1 < (Nat.unpair v).1 ∨ ((Nat.unpair u).1 = (Nat.unpair v).1 ∧
      CRel (sec E (Nat.unpair u).1) (Nat.unpair u).2 (Nat.unpair v).2) := by
  unfold CRel concat sec
  simp only [Nat.unpair_pair]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1, h2]
  · simp [h1, h2]

lemma isWO_concat (E : ℕ → ℕ) (h : ∀ e, IsWO (sec E e)) : IsWO (concat E) := by
  have wf : WellFounded (CRel (concat E)) := by
    have key : ∀ e x, Acc (CRel (concat E)) (Nat.pair e x) := by
      intro e
      induction e using Nat.strong_induction_on with
      | _ e ih =>
        intro x
        haveI : IsWellOrder ℕ (CRel (sec E e)) := h e
        induction x using (IsWellFounded.wf (r := CRel (sec E e))).induction with
        | _ x ihx =>
          refine Acc.intro _ fun u hu => ?_
          rw [rel_concat, Nat.unpair_pair] at hu
          rw [← Nat.pair_unpair u]
          rcases hu with hu | ⟨h1, h2⟩
          · exact ih _ hu _
          · simp only at h1 h2
            rw [h1] at h2 ⊢
            exact ihx _ h2
    refine ⟨fun u => ?_⟩
    rw [← Nat.pair_unpair u]
    exact key _ _
  refine { wf := wf, trichotomous := ?_ }
  intro u v h1 h2
  rw [rel_concat] at h1 h2
  push_neg at h1 h2
  have h3 : (Nat.unpair u).1 = (Nat.unpair v).1 := le_antisymm h2.1 h1.1
  have h4 := h1.2 h3
  have h5 := h2.2 h3.symm
  rw [← h3] at h5
  haveI : IsWellOrder ℕ (CRel (sec E (Nat.unpair u).1)) := h _
  have h6 : (Nat.unpair u).2 = (Nat.unpair v).2 :=
    Std.Trichotomous.trichotomous (r := CRel (sec E (Nat.unpair u).1)) _ _ h4 h5
  rw [← Nat.pair_unpair u, ← Nat.pair_unpair v, h3, h6]

/-- An embedding into a proper initial segment. -/
lemma type_lt_of {α β : Type} (r : α → α → Prop) (s : β → β → Prop) [IsWellOrder α r]
    [IsWellOrder β s] (f : α → β) (hf : ∀ a b, r a b → s (f a) (f b)) (t : β)
    (ht : ∀ a, s (f a) t) : Ordinal.type r < Ordinal.type s := by
  have h1 : Ordinal.type r ≤ Ordinal.typein s t := by
    rw [← Ordinal.type_subrel]
    exact (RelEmbedding.ofMonotone (s := Subrel s (fun b => s b t)) (fun a => ⟨f a, ht a⟩)
      fun a b h => hf a b h).ordinal_type_le
  exact h1.trans_lt (Ordinal.typein_lt_type s t)

lemma sec_lt (E : ℕ → ℕ) (h : IsWO (concat E)) (e : ℕ) (b : Ordinal.{0})
    (hb : HasType (sec E e) b) : b < @Ordinal.type ℕ (CRel (concat E)) h := by
  obtain ⟨h1, rfl⟩ := hb
  haveI : IsWellOrder ℕ (CRel (concat E)) := h
  refine type_lt_of _ _ (fun x => Nat.pair e x) ?_ (Nat.pair (e + 1) 0) ?_
  · intro x y hxy
    rw [rel_concat]
    simp only [Nat.unpair_pair]
    exact Or.inr ⟨trivial, hxy⟩
  · intro x
    rw [rel_concat]
    simp only [Nat.unpair_pair]
    exact Or.inl (Nat.lt_succ_self e)

/-- Finite parts of a list are computable. -/
lemma trunc (w E : ℕ → ℕ) (hE : ∀ e, CompIn w (sec E e) ∧ IsWO (sec E e)) (n : ℕ) :
    ∃ D, CompIn w D ∧ (∀ e, IsWO (sec D e)) ∧ ∀ e < n, sec D e = sec E e := by
  induction n with
  | zero =>
    refine ⟨fun p => std (Nat.unpair p).2,
      compIn_primrec w _ (std_primrec.comp (Primrec.snd.comp Primrec.unpair)), fun e => ?_, ?_⟩
    · have : sec (fun p => std (Nat.unpair p).2) e = std := by funext p; simp [sec]
      rw [this]
      exact isWO_std
    · intro e he
      exact absurd he (Nat.not_lt_zero e)
  | succ n ih =>
    obtain ⟨D, h1, h2, h3⟩ := ih
    have hs : ∀ e, sec (fun p => if (Nat.unpair p).1 = n then E (Nat.pair n (Nat.unpair p).2)
        else D p) e = if e = n then sec E n else sec D e := by
      intro e
      funext p
      simp only [sec, Nat.unpair_pair]
      split_ifs <;> rfl
    refine ⟨fun p => if (Nat.unpair p).1 = n then E (Nat.pair n (Nat.unpair p).2) else D p,
      ?_, ?_, ?_⟩
    · let post : ℕ → ℕ := fun q => if (Nat.unpair (Nat.unpair q).1).1 = n
        then (Nat.unpair (Nat.unpair q).2).1 else (Nat.unpair (Nat.unpair q).2).2
      have l : ∀ {f : ℕ → ℕ}, Primrec f → Primrec fun p => (Nat.unpair (f p)).1 :=
        fun h => Primrec.fst.comp (Primrec.unpair.comp h)
      have r : ∀ {f : ℕ → ℕ}, Primrec f → Primrec fun p => (Nat.unpair (f p)).2 :=
        fun h => Primrec.snd.comp (Primrec.unpair.comp h)
      have hpost : Primrec post := Primrec.ite
        (Primrec.eq.comp (l (l Primrec.id)) (Primrec.const n))
        (l (r Primrec.id)) (r (r Primrec.id))
      have h := compIn_comp (compIn_primrec w post hpost)
        (compIn_pair (compIn_primrec w id Primrec.id)
          (compIn_pair (compIn_comp (hE n).1 (compIn_primrec w _ (r Primrec.id))) h1))
      have e : (fun p => if (Nat.unpair p).1 = n then E (Nat.pair n (Nat.unpair p).2) else D p)
          = fun p => post (Nat.pair (id p) (Nat.pair (sec E n (Nat.unpair (id p)).2) (D p))) := by
        funext p
        simp [post, sec]
      rw [e]
      exact h
    · intro e
      rw [hs]
      split_ifs
      · exact (hE n).2
      · exact h2 e
    · intro e he
      rw [hs]
      split_ifs with h
      · rw [h]
      · exact h3 e (by omega)

lemma concat_type (w E : ℕ → ℕ) (hE : Lists w E) (h : IsWO (concat E)) :
    IsLUB (types w) (@Ordinal.type ℕ (CRel (concat E)) h) := by
  haveI : IsWellOrder ℕ (CRel (concat E)) := h
  have hE' : ∀ e, CompIn w (sec E e) ∧ IsWO (sec E e) := fun e => (hE _).2 ⟨e, rfl⟩
  constructor
  · rintro a ⟨F, h1, h2⟩
    obtain ⟨e, rfl⟩ := (hE F).1 ⟨h1, h2.1⟩
    exact (sec_lt E h e a h2).le
  · intro b hb
    refine le_of_forall_lt fun c hc => ?_
    obtain ⟨t, rfl⟩ := Ordinal.typein_surj (CRel (concat E)) hc
    obtain ⟨D, h1, h2, h3⟩ := trunc w E hE' ((Nat.unpair t).1 + 1)
    haveI hD : IsWellOrder ℕ (CRel (concat D)) := isWO_concat D h2
    have h4 : Ordinal.type (CRel (concat D)) ≤ b :=
      hb ⟨concat D, compIn_trans (compIn_concat D) h1, hD, rfl⟩
    refine lt_of_lt_of_le ?_ h4
    change Ordinal.type (Subrel (CRel (concat E)) (fun x => CRel (concat E) x t)) < _
    have agree : ∀ u v, CRel (concat E) v t ∨ v = t → CRel (concat E) u v → CRel (concat D) u v := by
      intro u v hv huv
      have h5 : (Nat.unpair v).1 ≤ (Nat.unpair t).1 := by
        rcases hv with hv | rfl
        · rw [rel_concat] at hv
          rcases hv with hv | hv
          · exact hv.le
          · exact hv.1.le
        · exact le_rfl
      rw [rel_concat] at huv ⊢
      rcases huv with huv | ⟨h6, h7⟩
      · exact Or.inl huv
      · refine Or.inr ⟨h6, ?_⟩
        rw [h3 _ (by omega)]
        exact h7
    refine type_lt_of _ _ (fun x => x.1) ?_ t ?_
    · intro x y hxy
      exact agree _ _ (Or.inl y.2) hxy
    · intro x
      exact agree _ _ (Or.inr rfl) x.2

end Mo451816

open OMA.S_mo_451816 Mo451816 in
theorem OMA.solution : type_of% @OMA.S_mo_451816.main := by
  intro w
  obtain ⟨E0, hE0⟩ := exists_lists w
  have wo : ∀ E, Lists w E → IsWO (concat E) := fun E hE =>
    isWO_concat E fun e => ((hE _).2 ⟨e, rfl⟩).2
  have ht : ∀ E, Lists w E → HasType (concat E) (sSup (types w)) := fun E hE =>
    ⟨wo E hE, ((concat_type w E hE (wo E hE)).csSup_eq
      ⟨_, std, compIn_primrec w _ std_primrec, isWO_std, rfl⟩).symm⟩
  have no : ∀ E, Lists w E → ¬ CompIn w (concat E) := by
    intro E hE hc
    obtain ⟨e, he⟩ := (hE _).1 ⟨hc, wo E hE⟩
    have h1 := sec_lt E (wo E hE) e _ (by rw [← he]; exact ⟨wo E hE, rfl⟩)
    exact lt_irrefl _ h1
  refine ⟨⟨E0, hE0⟩, fun E hE => ⟨compIn_concat E, ht E hE, ?_, ?_, ?_, no E hE⟩, ?_, ?_, ?_⟩
  · intro d e hde
    rw [rel_concat]
    simp only [Nat.unpair_pair]
    exact Or.inl hde
  · intro u
    refine ⟨(Nat.unpair u).1 + 1, ?_⟩
    rw [rel_concat]
    simp only [Nat.unpair_pair]
    exact Or.inl (Nat.lt_succ_self _)
  · exact fun hc => no E hE (compIn_trans (compIn_concat E) hc)
  · exact ⟨_, (concat_type w E0 hE0 (wo E0 hE0)).1⟩
  · rintro ⟨F, h1, h2⟩
    obtain ⟨e, he⟩ := (hE0 F).1 ⟨h1, h2.1⟩
    obtain ⟨h3, h4⟩ := ht E0 hE0
    have h5 := sec_lt E0 h3 e _ (he ▸ h2)
    rw [h4] at h5
    exact lt_irrefl _ h5
  · intro E hc hE
    refine ⟨_, ⟨concat E, compIn_trans (compIn_concat E) hc, isWO_concat E hE, rfl⟩, ?_⟩
    exact fun e b hb => sec_lt E _ e b hb
