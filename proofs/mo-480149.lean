import OMAStatements.S_mo_480149

open Nat.Partrec (Code)
open OMA.S_mo_480149 Encodable Denumerable

namespace OMA.P480149

theorem otype_eq {e : Code} (h : IsWellOrder ℕ (rel e)) : otype e = @Ordinal.type ℕ (rel e) h := dif_pos h

/-! ### the sum of a sequence of well-orders, where the block 0 comes last -/

def bl (i j : ℕ) : Prop := i ≠ 0 ∧ (j = 0 ∨ i < j)

def S (r : ℕ → ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  bl x.unpair.1 y.unpair.1 ∨ (x.unpair.1 = y.unpair.1 ∧ r x.unpair.1 x.unpair.2 y.unpair.2)

theorem bl_wf : WellFounded bl := by
  have h1 : ∀ i, i ≠ 0 → Acc bl i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      refine ⟨_, fun j hj => ih j ?_ hj.1⟩
      exact hj.2.resolve_left hi
  refine ⟨fun i => ?_⟩
  by_cases hi : i = 0
  · exact ⟨_, fun j hj => h1 j hj.1⟩
  · exact h1 i hi

theorem S_wo {r : ℕ → ℕ → ℕ → Prop} (hr : ∀ i, IsWellOrder ℕ (r i)) : IsWellOrder ℕ (S r) := by
  have h1 : ∀ i a, Acc (S r) (Nat.pair i a) := by
    intro i
    induction i using bl_wf.induction with
    | _ i ih =>
      intro a
      have hwf : WellFounded (r i) := (hr i).wf
      induction a using hwf.induction with
      | _ a ih' =>
        refine ⟨_, fun y hy => ?_⟩
        unfold S at hy
        rw [Nat.unpair_pair] at hy
        rw [← Nat.pair_unpair y]
        rcases hy with hy | ⟨hy, hy'⟩
        · exact ih _ hy _
        · simp only at hy hy'
          rw [hy] at hy' ⊢
          exact ih' _ hy'
  have h2 : WellFounded (S r) := ⟨fun x => by rw [← Nat.pair_unpair x]; exact h1 _ _⟩
  refine { wf := h2, trichotomous := ?_ }
  intro x y hx hy
  unfold S at hx hy
  push Not at hx hy
  have h3 : x.unpair.1 = y.unpair.1 := by
    have h4 := hx.1
    have h5 := hy.1
    unfold bl at h4 h5
    omega
  have h6 := hx.2 h3
  have h7 := hy.2 h3.symm
  rw [← h3] at h7
  have h8 : x.unpair.2 = y.unpair.2 := by
    haveI := hr x.unpair.1
    rcases trichotomous_of (r x.unpair.1) x.unpair.2 y.unpair.2 with h | h | h
    · exact absurd h h6
    · exact h
    · exact absurd h h7
  rw [← Nat.pair_unpair x, ← Nat.pair_unpair y, h3, h8]

/-- each block except the last one is shorter than the part below the beginning of the last one -/
theorem block_le {r : ℕ → ℕ → ℕ → Prop} (hr : ∀ i, IsWellOrder ℕ (r i)) {i : ℕ} (hi : i ≠ 0) :
    @Ordinal.type ℕ (r i) (hr i) ≤ @Ordinal.typein ℕ (S r) (S_wo hr) (Nat.pair 0 0) := by
  haveI := S_wo hr
  haveI := hr i
  rw [← Ordinal.type_subrel, Ordinal.type_le_iff']
  refine ⟨⟨⟨fun a => ⟨Nat.pair i a, ?_⟩, ?_⟩, ?_⟩⟩
  · show S r (Nat.pair i a) (Nat.pair 0 0)
    unfold S
    rw [Nat.unpair_pair, Nat.unpair_pair]
    exact Or.inl ⟨hi, Or.inl rfl⟩
  · intro a b h
    have h1 := congrArg Subtype.val h
    exact (Nat.pair_eq_pair.1 h1).2
  · intro a b
    show S r (Nat.pair i a) (Nat.pair i b) ↔ r i a b
    unfold S
    rw [Nat.unpair_pair, Nat.unpair_pair]
    constructor
    · rintro (h | h)
      · exact absurd h.2 (by simp only; omega)
      · exact h.2
    · exact fun h => Or.inr ⟨rfl, h⟩

/-! ### computability -/

theorem p1 : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
theorem p2 : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair

def blb (i j : ℕ) : Bool := (!(i == 0)) && ((j == 0) || (i + 1 - j == 0))

theorem blb_iff (i j : ℕ) : blb i j = true ↔ bl i j := by
  unfold blb bl
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.or_eq_true, beq_iff_eq]
  refine and_congr Iff.rfl (or_congr Iff.rfl ?_)
  omega

theorem blb_prim {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun n => blb (f n) (g n) :=
  Primrec.and.comp (Primrec.not.comp (Primrec.beq.comp hf (Primrec.const 0)))
    (Primrec.or.comp (Primrec.beq.comp hg (Primrec.const 0))
      (Primrec.beq.comp (Primrec.nat_sub.comp (Primrec.succ.comp hf) hg) (Primrec.const 0)))

def G (f : ℕ → Code) (n : ℕ) : Part ℕ :=
  cond (blb n.unpair.1.unpair.1 n.unpair.2.unpair.1) (Part.some 1)
    (cond (n.unpair.1.unpair.1 == n.unpair.2.unpair.1)
      ((f n.unpair.1.unpair.1).eval (Nat.pair n.unpair.1.unpair.2 n.unpair.2.unpair.2)) (Part.some 0))

theorem G_partrec {f : ℕ → Code} (hf : Primrec f) : Partrec (G f) := by
  have x1 := p1.comp p1
  have x2 := p2.comp p1
  have y1 := p1.comp p2
  have y2 := p2.comp p2
  refine Partrec.cond (blb_prim x1 y1).to_comp (Computable.const 1).partrec ?_
  refine Partrec.cond (Primrec.beq.comp x1 y1).to_comp ?_ (Computable.const 0).partrec
  exact Code.eval_part.comp (hf.comp x1).to_comp (Primrec₂.natPair.comp x2 y2).to_comp

theorem sum_code {f : ℕ → Code} (hf : Primrec f) (hw : ∀ i, IsComputableWO (f i)) :
    ∃ e : Code, (∀ n, (e.eval n).Dom) ∧ rel e = S fun i => rel (f i) := by
  obtain ⟨e, he⟩ := Code.exists_code.1 (Partrec.nat_iff.1 (G_partrec hf))
  refine ⟨e, fun n => ?_, ?_⟩
  · rw [he]
    unfold G
    cases blb n.unpair.1.unpair.1 n.unpair.2.unpair.1
    · cases (n.unpair.1.unpair.1 == n.unpair.2.unpair.1)
      · exact trivial
      · exact (hw _).1 _
    · exact trivial
  · funext x y
    apply propext
    unfold rel S
    rw [he]
    unfold G
    rw [Nat.unpair_pair]
    simp only
    rw [← blb_iff]
    cases h1 : blb x.unpair.1 y.unpair.1
    · cases h2 : (x.unpair.1 == y.unpair.1)
      · rw [beq_eq_false_iff_ne] at h2
        simp [h2]
      · rw [beq_iff_eq] at h2
        simp [h2]
    · simp

theorem std_code : ∃ e : Code, IsComputableWO e := by
  have h : Primrec fun n : ℕ => cond (n.unpair.1 + 1 - n.unpair.2 == 0) 1 0 :=
    Primrec.cond (Primrec.beq.comp (Primrec.nat_sub.comp (Primrec.succ.comp p1) p2) (Primrec.const 0))
      (Primrec.const 1) (Primrec.const 0)
  obtain ⟨e, he⟩ := Code.exists_code.1 (Partrec.nat_iff.1 h.to_comp.partrec)
  refine ⟨e, fun n => by rw [he]; exact trivial, ?_⟩
  have : rel e = fun a b => a < b := by
    funext a b
    apply propext
    unfold rel
    rw [he]
    show 1 ∈ Part.some (cond ((Nat.pair a b).unpair.1 + 1 - (Nat.pair a b).unpair.2 == 0) 1 0) ↔ _
    rw [Part.mem_some_iff, Nat.unpair_pair]
    simp only
    cases h1 : (a + 1 - b == 0)
    · rw [beq_eq_false_iff_ne] at h1
      simp only [cond_false, one_ne_zero, false_iff]
      omega
    · rw [beq_iff_eq] at h1
      simp only [cond_true, true_iff]
      omega
  rw [this]
  infer_instance

/-- a sequence of programs that runs through `P` -/
theorem enum {P : Code → Prop} (hP : REPred P) (hs : ∀ e, P e → IsComputableWO e) :
    ∃ f : ℕ → Code, Primrec f ∧ (∀ i, IsComputableWO (f i)) ∧ ∀ e, P e → ∃ i, i ≠ 0 ∧ f i = e := by
  obtain ⟨e0, h0⟩ := std_code
  obtain ⟨c, hc⟩ := Code.exists_code.1 hP
  have hdom : ∀ e, (c.eval (encode e)).Dom ↔ P e := by
    intro e
    rw [hc]
    simp [Part.assert]
  let f : ℕ → Code := fun n =>
    cond (Code.evaln n.unpair.1 c n.unpair.2).isSome (ofNat Code n.unpair.2) e0
  refine ⟨f, ?_, ?_, ?_⟩
  · refine Primrec.cond ?_ ((Primrec.ofNat Code).comp p2) (Primrec.const e0)
    exact Primrec.option_isSome.comp (Code.primrec_evaln.comp ((p1.pair (Primrec.const c)).pair p2))
  · intro n
    show IsComputableWO (cond _ _ _)
    cases h : (Code.evaln n.unpair.1 c n.unpair.2).isSome
    · exact h0
    · refine hs _ ((hdom _).1 ?_)
      show (c.eval (encode (ofNat Code n.unpair.2))).Dom
      rw [encode_ofNat]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
      exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩
  · intro e he
    obtain ⟨x, hx⟩ := Part.dom_iff_mem.1 ((hdom e).2 he)
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 hx
    refine ⟨Nat.pair k (encode e), ?_, ?_⟩
    · intro h
      have h1 : k = 0 := by
        have := congrArg (fun n => n.unpair.1) h
        simpa using this
      rw [h1] at hk
      simp [Code.evaln] at hk
    · show cond _ _ _ = _
      rw [Nat.unpair_pair]
      simp only
      have h2 : (Code.evaln k c (encode e)).isSome = true := Option.isSome_iff_exists.2 ⟨x, hk⟩
      rw [h2, cond_true, ofNat_encode]

theorem le_ordinalOf {P : Code → Prop} {e : Code} (h : P e) : otype e ≤ ordinalOf P :=
  le_ciSup (f := fun e : {e // P e} => otype e.1) Ordinal.bddAbove_of_small ⟨e, h⟩

theorem ordinalOf_le {P : Code → Prop} {o : Ordinal} (h : ∀ e, P e → otype e ≤ o) : ordinalOf P ≤ o :=
  ciSup_le' fun e => h e.1 e.2

theorem bound {P : Code → Prop} (hP : REPred P) (hs : ∀ e, P e → IsComputableWO e) :
    ∃ e, IsComputableWO e ∧ (∃ (h : IsWellOrder ℕ (rel e)) (a : ℕ), @Ordinal.typein ℕ (rel e) h a = ordinalOf P) ∧
      ordinalOf P < otype e := by
  obtain ⟨f, hf, hw, hf'⟩ := enum hP hs
  obtain ⟨e, he, he'⟩ := sum_code hf hw
  have hr : ∀ i, IsWellOrder ℕ (rel (f i)) := fun i => (hw i).2
  have h1 : IsWellOrder ℕ (rel e) := by rw [he']; exact S_wo hr
  have h2 : ordinalOf P < otype e := by
    have h3 : ordinalOf P ≤ @Ordinal.typein ℕ (S fun i => rel (f i)) (S_wo hr) (Nat.pair 0 0) := by
      refine ordinalOf_le fun d hd => ?_
      obtain ⟨i, hi, rfl⟩ := hf' d hd
      rw [otype_eq (hr i)]
      exact block_le hr hi
    refine h3.trans_lt ?_
    rw [otype_eq h1]
    simp only [he']
    exact @Ordinal.typein_lt_type ℕ _ (S_wo hr) _
  refine ⟨e, ⟨he, h1⟩, ⟨h1, ?_⟩, h2⟩
  rw [otype_eq h1] at h2
  exact @Ordinal.typein_surj ℕ (rel e) h1 _ h2

end OMA.P480149

open OMA.P480149 in
theorem OMA.solution : type_of% @OMA.S_mo_480149.main := by
  refine ⟨fun P hP hs => ?_, fun P Q h _ => ordinalOf_le fun e he => le_ordinalOf (h e he), fun h => ?_⟩
  · obtain ⟨e, he, h1, h2⟩ := bound hP hs
    exact ⟨h2.trans_le (le_ordinalOf (P := IsComputableWO) he), e, he, h1,
      fun h => absurd (le_ordinalOf h) (not_le.2 h2), fun Q _ hQ => h2.trans_le (le_ordinalOf hQ)⟩
  · obtain ⟨e, he, -, h2⟩ := bound h fun _ => id
    exact absurd (le_ordinalOf (P := IsComputableWO) he) (not_le.2 h2)
