import OMAStatements.S_mo_496485

/-!
If Ax' = Ax + alpha had only a computable speed-up over Ax, then the theorems of Ax + beta, for beta
contradicting alpha, would be decidable: chi follows from Ax + beta iff Ax proves beta -> chi, and
beta -> chi has a proof in Ax + alpha which can be found effectively.
-/

open OMA.S_mo_496485

namespace P496485

/-- Bounded search. -/
def exB (n : ℕ) (p : ℕ → Bool) : Bool := Nat.rec false (fun j acc => acc || p j) n

lemma exB_iff (n : ℕ) (p : ℕ → Bool) : exB n p = true ↔ ∃ j < n, p j = true := by
  induction n with
  | zero => simp [exB]
  | succ n ih =>
    have : exB (n + 1) p = (exB n p || p n) := rfl
    rw [this, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
      · exact Or.inl ⟨j, h1, h⟩
      · exact Or.inr h

lemma exB_comp {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool} (hn : Computable n)
    (hp : Computable₂ p) : Computable fun a => exB (n a) (p a) := by
  have h : Computable₂ fun (a : α) (y : ℕ × Bool) => y.2 || p a y.1 :=
    (Primrec.or.to_comp).comp (Computable.snd.comp Computable.snd)
      (hp.comp Computable.fst (Computable.fst.comp Computable.snd))
  exact Computable.nat_rec hn (Computable.const false) h

section
variable {F : Type} [Primcodable F] {bot : F} {imp : F → F → F}

/-- The proof checker. -/
def chk [DecidableEq F] (bot : F) (imp : F → F → F) (A : F → Bool) (l : List F) (a : F) : Bool :=
  (decide (0 < l.length) && decide (l.getD (l.length - 1) bot = a)) &&
    !(exB l.length fun i => !(A (l.getD i bot) ||
      exB i fun j => exB i fun k => decide (l.getD k bot = imp (l.getD j bot) (l.getD i bot))))

lemma chk_iff [DecidableEq F] {A : F → Bool} {Ax : F → Prop} (hA : ∀ a, A a = true ↔ Ax a) (l : List F)
    (a : F) : chk bot imp A l a = true ↔ IsProof bot imp Ax l a := by
  unfold chk IsProof
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [Bool.not_eq_true', ← Bool.not_eq_true, exB_iff]
  push Not
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  rw [ne_eq, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, hA, exB_iff]
  refine or_congr_right (exists_congr fun j => and_congr_right fun _ => ?_)
  rw [exB_iff]
  exact exists_congr fun k => and_congr_right fun _ => decide_eq_true_iff

lemma eq_comp [DecidableEq F] {α : Type*} [Primcodable α] {f g : α → F} (hf : Computable f)
    (hg : Computable g) : Computable fun a => decide (f a = g a) :=
  ((Primrec.eq (α := F)).decide.to_comp).comp hf hg

lemma chk_comp [DecidableEq F] (hi : Computable₂ imp) {A : F → Bool} (hA : Computable A) :
    Computable₂ (chk bot imp A) := by
  have hget : Computable₂ fun (l : List F) (n : ℕ) => l.getD n bot := (Primrec.list_getD bot).to_comp
  have hor : Computable₂ or := Primrec.or.to_comp
  have hand : Computable₂ and := Primrec.and.to_comp
  have hnot : Computable not := Primrec.not.to_comp
  have h1 : Computable₂ fun (l : List F) (i : ℕ) => exB i fun j => exB i fun k =>
      decide (l.getD k bot = imp (l.getD j bot) (l.getD i bot)) := by
    refine exB_comp (α := List F × ℕ)
      (p := fun x j => exB x.2 fun k => decide (x.1.getD k bot = imp (x.1.getD j bot) (x.1.getD x.2 bot)))
      Computable.snd ?_
    refine exB_comp (α := (List F × ℕ) × ℕ)
      (p := fun y k => decide (y.1.1.getD k bot = imp (y.1.1.getD y.2 bot) (y.1.1.getD y.1.2 bot)))
      (Computable.snd.comp Computable.fst) ?_
    have l1 : Computable fun z : ((List F × ℕ) × ℕ) × ℕ => z.1.1.1 :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    exact eq_comp (hget.comp l1 Computable.snd)
      (hi.comp (hget.comp l1 (Computable.snd.comp Computable.fst))
        (hget.comp l1 (Computable.snd.comp (Computable.fst.comp Computable.fst))))
  have h2 : Computable fun l : List F => exB l.length fun i => !(A (l.getD i bot) ||
      exB i fun j => exB i fun k => decide (l.getD k bot = imp (l.getD j bot) (l.getD i bot))) := by
    refine exB_comp Computable.list_length ?_
    exact hnot.comp (hor.comp (hA.comp hget) h1)
  have h3 : Computable fun l : List F => decide (0 < l.length) :=
    ((Primrec.nat_lt.decide.to_comp).comp (Computable.const 0) Computable.list_length)
  have h4 : Computable fun l : List F => l.getD (l.length - 1) bot :=
    hget.comp Computable.id ((Primrec.nat_sub.to_comp).comp Computable.list_length (Computable.const 1))
  exact hand.comp (hand.comp (h3.comp Computable.fst) (eq_comp (h4.comp Computable.fst) Computable.snd))
    (hnot.comp (h2.comp Computable.fst))

omit [Primcodable F]

/-- Derivability. -/
inductive Der (imp : F → F → F) (Ax : F → Prop) : F → Prop
  | ax (a) : Ax a → Der imp Ax a
  | mp (a b) : Der imp Ax a → Der imp Ax (imp a b) → Der imp Ax b

/-- All lines of l are justified. -/
def Ok (bot : F) (imp : F → F → F) (Ax : F → Prop) (l : List F) : Prop :=
  ∀ i < l.length, Ax (l.getD i bot) ∨ ∃ j < i, ∃ k < i, l.getD k bot = imp (l.getD j bot) (l.getD i bot)

lemma getD_left (l l' : List F) {i : ℕ} (h : i < l.length) : (l ++ l').getD i bot = l.getD i bot :=
  List.getD_append _ _ _ _ h

lemma getD_right (l l' : List F) (i : ℕ) : (l ++ l').getD (l.length + i) bot = l'.getD i bot := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

lemma Ok.append {Ax : F → Prop} {l l' : List F} (h : Ok bot imp Ax l) (h' : Ok bot imp Ax l') :
    Ok bot imp Ax (l ++ l') := by
  intro i hi
  rcases lt_or_ge i l.length with h1 | h1
  · rcases h i h1 with h2 | ⟨j, hj, k, hk, h2⟩
    · left; rwa [getD_left _ _ h1]
    · right
      refine ⟨j, hj, k, hk, ?_⟩
      rw [getD_left _ _ h1, getD_left _ _ (hj.trans h1), getD_left _ _ (hk.trans h1), h2]
  · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le h1
    rw [List.length_append] at hi
    rcases h' i' (by omega) with h2 | ⟨j, hj, k, hk, h2⟩
    · left; rwa [getD_right]
    · right
      refine ⟨l.length + j, by omega, l.length + k, by omega, ?_⟩
      rw [getD_right, getD_right, getD_right, h2]

lemma prov_of_der {Ax : F → Prop} {a : F} (h : Der imp Ax a) : Prov bot imp Ax a := by
  induction h with
  | ax a h =>
    refine ⟨[a], by simp, by simp, fun i hi => Or.inl ?_⟩
    have : i = 0 := by simpa using hi
    subst this; simpa using h
  | mp a b _ _ ih1 ih2 =>
    obtain ⟨l1, p1, e1, o1⟩ := ih1
    obtain ⟨l2, p2, e2, o2⟩ := ih2
    have o3 := Ok.append (bot := bot) o1 o2
    have hj : (l1 ++ l2).getD (l1.length - 1) bot = a := by rw [getD_left _ _ (by omega), e1]
    have hk : (l1 ++ l2).getD (l1.length + (l2.length - 1)) bot = imp a b := by rw [getD_right, e2]
    have hb : ((l1 ++ l2) ++ [b]).getD (l1 ++ l2).length bot = b := by
      simp
    have hlen : (l1 ++ l2).length = l1.length + l2.length := List.length_append
    refine ⟨(l1 ++ l2) ++ [b], by simp, ?_, ?_⟩
    · have : ((l1 ++ l2) ++ [b]).length - 1 = (l1 ++ l2).length := by simp
      rw [this, hb]
    · intro i hi
      rcases lt_or_ge i (l1 ++ l2).length with h1 | h1
      · rcases o3 i h1 with h2 | ⟨j, hj, k, hk, h2⟩
        · left; rwa [getD_left _ _ h1]
        · right
          refine ⟨j, hj, k, hk, ?_⟩
          rw [getD_left _ _ h1, getD_left _ _ (hj.trans h1), getD_left _ _ (hk.trans h1), h2]
      · have hi' : i = (l1 ++ l2).length := by
          have : ((l1 ++ l2) ++ [b]).length = (l1 ++ l2).length + 1 := by simp [Nat.add_assoc]
          omega
        subst hi'
        right
        refine ⟨l1.length - 1, by omega, l1.length + (l2.length - 1), by omega, ?_⟩
        have e3 := getD_left (bot := bot) (l1 ++ l2) [b] (i := l1.length - 1) (by omega)
        have e4 := getD_left (bot := bot) (l1 ++ l2) [b] (i := l1.length + (l2.length - 1)) (by omega)
        rw [hb, e3, e4, hj, hk]

lemma der_of_prov {Ax : F → Prop} {a : F} (h : Prov bot imp Ax a) : Der imp Ax a := by
  obtain ⟨l, h0, rfl, h⟩ := h
  have : ∀ i < l.length, Der imp Ax (l.getD i bot) := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases h i hi with h1 | ⟨j, hj, k, hk, h1⟩
      · exact Der.ax _ h1
      · have h2 := ih k hk (hk.trans hi)
        rw [h1] at h2
        exact Der.mp _ _ (ih j hj (hj.trans hi)) h2
  exact this _ (by omega)

lemma Der.mono {Ax Ax' : F → Prop} (hh : ∀ a, Ax a → Ax' a) {a : F} (h : Der imp Ax a) :
    Der imp Ax' a := by
  induction h with
  | ax a h => exact Der.ax a (hh a h)
  | mp a b _ _ h1 h2 => exact Der.mp a b h1 h2

variable {Ax : F → Prop} (hK : ∀ a b, Ax (imp a (imp b a)))
  (hS : ∀ a b c, Ax (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))) (hE : ∀ a, Ax (imp bot a))
include hK hS

lemma deduction {b a : F} (h : Der imp (Plus Ax b) a) : Der imp Ax (imp b a) := by
  induction h with
  | ax a h =>
    rcases h with h | rfl
    · exact Der.mp _ _ (Der.ax _ h) (Der.ax _ (hK a b))
    · exact Der.mp _ _ (Der.ax _ (hK a a)) (Der.mp _ _ (Der.ax _ (hK a (imp a a))) (Der.ax _ (hS _ _ _)))
  | mp a c _ _ h1 h2 => exact Der.mp _ _ h1 (Der.mp _ _ h2 (Der.ax _ (hS _ _ _)))

lemma prov_plus (b a : F) : Prov bot imp (Plus Ax b) a ↔ Prov bot imp Ax (imp b a) := by
  constructor
  · intro h
    exact prov_of_der (deduction hK hS (der_of_prov h))
  · intro h
    refine prov_of_der (Der.mp _ _ (Der.ax _ (Or.inr rfl)) ?_)
    exact (der_of_prov h).mono fun a h => Or.inl h

include hE

/-- From contradictory axioms everything follows. -/
lemma explode {al be : F} (hc : be = imp al bot ∨ al = imp be bot) (chi : F) :
    Prov bot imp (Plus Ax al) (imp be chi) := by
  have hK' : ∀ a b, Plus Ax al (imp a (imp b a)) := fun a b => Or.inl (hK a b)
  have hS' : ∀ a b c, Plus Ax al (imp (imp a (imp b c)) (imp (imp a b) (imp a c))) :=
    fun a b c => Or.inl (hS a b c)
  refine prov_of_der (deduction hK' hS' ?_)
  have h1 : Der imp (Plus (Plus Ax al) be) al := Der.ax _ (Or.inl (Or.inr rfl))
  have h2 : Der imp (Plus (Plus Ax al) be) be := Der.ax _ (Or.inr rfl)
  have h3 : Der imp (Plus (Plus Ax al) be) bot := by
    rcases hc with h | h
    · exact Der.mp _ _ h1 (h ▸ h2)
    · exact Der.mp _ _ h2 (h ▸ h1)
  exact Der.mp _ _ h3 (Der.ax _ (Or.inl (Or.inl (hE chi))))

end

/-- Effective search for a witness which always exists. -/
lemma search {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β] {p : α → β → Bool}
    (hp : Computable₂ p) (h : ∀ a, ∃ b, p a b = true) :
    ∃ g : α → β, Computable g ∧ ∀ a, p a (g a) = true := by
  let q : α → ℕ → Option β := fun a n =>
    (Encodable.decode (α := β) n).bind fun b => bif p a b then some b else none
  have hq : Computable₂ q := by
    refine Computable.option_bind (Computable.decode.comp Computable.snd) ?_
    exact Computable.cond (hp.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.option_some.comp Computable.snd) (Computable.const none)
  have hr := Partrec.rfindOpt hq
  have hd : ∀ a, (Nat.rfindOpt (q a)).Dom := by
    intro a
    obtain ⟨b, hb⟩ := h a
    exact Nat.rfindOpt_dom.mpr ⟨Encodable.encode b, b, by simp [q, hb]⟩
  refine ⟨fun a => (Nat.rfindOpt (q a)).get (hd a), ?_, ?_⟩
  · exact hr.of_eq_tot fun a => Part.get_mem _
  · intro a
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec (Part.get_mem (hd a))
    simp only [q, Option.mem_def, Option.bind_eq_some_iff] at hn
    obtain ⟨b, -, hb⟩ := hn
    by_cases hpb : p a b = true
    · rw [hpb] at hb
      simp only [cond_true, Option.some.injEq] at hb
      exact (congrArg (fun z => p a z = true) hb).mp hpb
    · simp only [Bool.not_eq_true] at hpb
      rw [hpb] at hb
      exact absurd hb (by simp)

lemma speed {F : Type} [Primcodable F] {bot : F} {imp : F → F → F} (hi : Computable₂ imp)
    {Ax : F → Prop} (hAx : ComputablePred Ax) (hK : ∀ a b, Ax (imp a (imp b a)))
    (hS : ∀ a b c, Ax (imp (imp a (imp b c)) (imp (imp a b) (imp a c)))) (hE : ∀ a, Ax (imp bot a))
    {al be : F} (hc : be = imp al bot ∨ al = imp be bot)
    (hU : ¬ ComputablePred (Prov bot imp (Plus Ax be))) : SpeedUp bot imp Ax (Plus Ax al) := by
  classical
  intro len ⟨hlen, B, hB, hBl⟩ f hf
  by_contra hcon
  push Not at hcon
  apply hU
  obtain ⟨D, hD⟩ := hAx
  let A : F → Bool := fun a => decide (Ax a)
  have hA : Computable A := hD
  have hA1 : ∀ a, A a = true ↔ Ax a := fun a => decide_eq_true_iff
  let A' : F → Bool := fun a => A a || decide (a = al)
  have hA' : Computable A' :=
    (Primrec.or.to_comp).comp hA (eq_comp Computable.id (Computable.const al))
  have hA1' : ∀ a, A' a = true ↔ Plus Ax al a := by
    intro a
    simp only [A', Bool.or_eq_true, hA1, decide_eq_true_iff]
    rfl
  have himp : Computable fun chi : F => imp be chi := hi.comp (Computable.const be) Computable.id
  obtain ⟨g, hg, hg1⟩ := search (α := F) (β := List F)
    (p := fun chi l => chk bot imp A' l (imp be chi))
    ((chk_comp hi hA').comp Computable.snd (himp.comp Computable.fst)) (fun chi => by
      obtain ⟨l, hl⟩ := explode hK hS hE hc chi
      exact ⟨l, (chk_iff hA1' l _).mpr hl⟩)
  let N : F → ℕ := fun chi => B (f (len (g chi))) + 1
  have hN : Computable N := Computable.succ.comp (hB.comp (hf.comp (hlen.comp hg)))
  let q : F → ℕ → Bool := fun chi n =>
    Option.casesOn (Encodable.decode (α := List F) n) false fun l => chk bot imp A l (imp be chi)
  have hq : Computable₂ q := by
    refine Computable.option_casesOn (Computable.decode.comp Computable.snd) (Computable.const false) ?_
    exact (chk_comp hi hA).comp Computable.snd (himp.comp (Computable.fst.comp Computable.fst))
  have hfin := exB_comp hN hq
  have hiff : ∀ chi, exB (N chi) (q chi) = true ↔ Prov bot imp (Plus Ax be) chi := by
    intro chi
    rw [exB_iff, prov_plus hK hS]
    constructor
    · rintro ⟨n, -, hn⟩
      simp only [q] at hn
      cases hdec : (Encodable.decode n : Option (List F)) with
      | none => rw [hdec] at hn; exact absurd hn (by simp)
      | some l => rw [hdec] at hn; exact ⟨l, (chk_iff hA1 l _).mp hn⟩
    · intro h
      obtain ⟨l', hl', hle⟩ := hcon (imp be chi) h (g chi) ((chk_iff hA1' _ _).mp (hg1 chi))
      refine ⟨Encodable.encode l', Nat.lt_succ_of_le (hBl _ _ hle), ?_⟩
      simp only [q, Encodable.encodek]
      exact (chk_iff hA1 l' _).mpr hl'
  refine ⟨fun a => Classical.propDecidable _, hfin.of_eq fun chi => ?_⟩
  rw [Bool.eq_iff_iff, hiff, decide_eq_true_iff]

end P496485

open P496485 in
theorem OMA.solution : type_of% @OMA.S_mo_496485.main := by
  intro F _ bot imp hi Ax hAx hK hS hE phi
  exact ⟨fun h => speed hi hAx hK hS hE (Or.inl rfl) h, fun h => speed hi hAx hK hS hE (Or.inr rfl) h⟩
