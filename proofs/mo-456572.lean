import OMAStatements.S_mo_456572
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_456572

namespace OMA.Mo456572.Orbit

protected structure Symmetry (A : Presentation) where
  perm : ℕ ≃ ℕ
  zero : perm 0 = 0
  act : ∀ s v, A.act s (v.map perm) = perm (A.act s v)
  test : ∀ s v, A.test s (v.map perm) = A.test s v


open OMA.Mo456572.Orbit (Symmetry)
protected def Cover (A : Presentation) (v l : List ℕ) : Prop :=
  ∀ x, ∃ y ∈ l, ∃ s : Symmetry A, (∀ a ∈ v, s.perm a = a) ∧ s.perm x = y

end OMA.Mo456572.Orbit


open OMA.Mo456572.Orbit (Symmetry Cover)
open OMA.S_mo_456572

namespace OMA.Mo456572.Adequacy

open Encodable

protected abbrev Rel (f : ℕ → ℕ) (g : ℕ → ℕ) : Prop :=
  Nat.RecursiveIn {fun x => Part.some (f x)} (fun x => Part.some (g x))

protected def env (n : ℕ) : List ℕ := (decode n).getD []

open OMA.Mo456572.Adequacy (Rel env)
protected def EffectiveCover (A : Presentation) (f : ℕ → ℕ) : Prop :=
  ∃ c : ℕ → ℕ, Rel f c ∧ ∀ n, Cover A (env n) (env (c n))

end OMA.Mo456572.Adequacy

open OMA.S_mo_456572

namespace OMA.R_mo_456572_R1

protected structure Marking where
  hit : ℕ → ℕ → Bool
  computable_hit : Computable₂ hit
  unique_hit : ∀ n s t, hit n s = true → hit n t = true → s = t

open OMA.R_mo_456572_R1 (Marking)

private def haltsBy (c : Nat.Partrec.Code) (n s : ℕ) : Bool :=
  (c.evaln s n).isSome

private theorem haltsBy_mono (c : Nat.Partrec.Code) (n : ℕ) {s t : ℕ} (h : s ≤ t)
    (hs : haltsBy c n s = true) : haltsBy c n t = true := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hs
  exact Option.isSome_iff_exists.mpr ⟨a, Nat.Partrec.Code.evaln_mono h ha⟩

private def markingOfCode (c : Nat.Partrec.Code) : Marking where
  hit := fun n s => haltsBy c n s && !haltsBy c n (s - 1)
  computable_hit := by
    have h : Primrec fun p : ℕ × ℕ => haltsBy c p.1 p.2 :=
      Primrec.option_isSome.comp (Nat.Partrec.Code.primrec_evaln.comp
        ((Primrec.snd.pair (Primrec.const c)).pair Primrec.fst))
    exact (Primrec.and.comp h (Primrec.not.comp (h.comp
      (Primrec.fst.pair (Primrec.pred.comp Primrec.snd))))).to_comp
  unique_hit := by
    intro n s t hs ht
    have key : ∀ a b, a < b → (haltsBy c n a && !haltsBy c n (a - 1)) = true →
        (haltsBy c n b && !haltsBy c n (b - 1)) = true → False := by
      intro a b hab ha hb
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at ha hb
      have hm := haltsBy_mono c n (show a ≤ b - 1 by omega) ha.1
      simp_all
    rcases lt_trichotomy s t with h | h | h
    · exact (key s t h hs ht).elim
    · exact h
    · exact (key t s h ht hs).elim

private theorem markingOfCode_hit (c : Nat.Partrec.Code) (n : ℕ) :
    (∃ s, (markingOfCode c).hit n s = true) ↔ (c.eval n).Dom := by
  constructor
  · rintro ⟨s, hs⟩
    change (haltsBy c n s && !haltsBy c n (s - 1)) = true at hs
    simp only [Bool.and_eq_true] at hs
    have hp := hs.1
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hp
    exact (Nat.Partrec.Code.evaln_sound ha).1
  · intro h
    have hex : ∃ s, haltsBy c n s = true := by
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp (Part.get_mem h)
      exact ⟨s, Option.isSome_iff_exists.mpr ⟨_, hs⟩⟩
    let s := Nat.find hex
    have hs : haltsBy c n s = true := Nat.find_spec hex
    have hpos : 0 < s := by
      by_contra hn
      have hz : s = 0 := by omega
      simp [hz, haltsBy, Nat.Partrec.Code.evaln] at hs
    have hprev : haltsBy c n (s - 1) = false :=
      Bool.eq_false_iff.mpr (Nat.find_min hex (show s - 1 < Nat.find hex by omega))
    exact ⟨s, by change (haltsBy c n s && !haltsBy c n (s - 1)) = true; simp [hs,hprev]⟩

private theorem exists_marking_of_re (p : ℕ → Prop) (hp : REPred p) :
    ∃ m : Marking, ∀ n, (∃ s, m.hit n s = true) ↔ p n := by
  have hp' := Partrec.nat_iff.mp (hp.map (Computable.const (0 : ℕ)).to₂)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hp'
  refine ⟨markingOfCode c, fun n => (markingOfCode_hit _ _).trans ?_⟩
  rw [hc]
  simp [Part.assert, Part.map]
protected noncomputable def Marking.answer (m : Marking) (n : ℕ) : ℕ :=
  open Classical in if ∃ s, m.hit n s = true then 1 else 2

protected def Marking.edge (m : Marking) (x y : ℕ) : Bool :=
  let n := (y / 2).unpair.1
  let s := (y / 2).unpair.2
  (x == 2 * n) && (y % 2 == 1) && m.hit n s

protected def Marking.presentation (m : Marking) : Presentation where
  functions := []
  relations := [2]
  act := fun _ _ => 0
  test := fun _ v => m.edge (v.getD 0 0) (v.getD 1 0)
  computable_act := Computable.const 0
  computable_test := by
    have x : Primrec fun p : ℕ × List ℕ => p.2.getD 0 0 :=
      (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 0)
    have y : Primrec fun p : ℕ × List ℕ => p.2.getD 1 0 :=
      (Primrec.list_getD 0).comp Primrec.snd (Primrec.const 1)
    have z := Primrec.nat_div.comp y (Primrec.const 2)
    have n := Primrec.fst.comp (Primrec.unpair.comp z)
    have s := Primrec.snd.comp (Primrec.unpair.comp z)
    have hx := Primrec.beq.comp x (Primrec.nat_double.comp n)
    have hy := Primrec.beq.comp (Primrec.nat_mod.comp y (Primrec.const 2)) (Primrec.const 1)
    exact Primrec.and.to_comp.comp (Primrec.and.comp hx hy).to_comp
      (m.computable_hit.comp n.to_comp s.to_comp)

protected def Adequate (A : Presentation) (f : ℕ → ℕ) : Prop :=
  ∀ p : Formula, p.valid A 0 → p.holds A [] → ∃ e, p.realizes A f [] e

open OMA.R_mo_456572_R1 (Adequate)

private noncomputable def characteristic (p : ℕ → Prop) (n : ℕ) : ℕ :=
  open Classical in if p n then 1 else 2

def H1 : Prop :=
  ∃ p : ℕ → ℕ → Prop, (∀ i, REPred (p i)) ∧ ∀ i j, i ≠ j →
    ¬ Nat.RecursiveIn {fun x => Part.some (characteristic (p j) x)}
        (fun x => Part.some (characteristic (p i) x))

def H2 : Prop :=
  ∀ m : Marking, OMA.Mo456572.Adequacy.EffectiveCover m.presentation m.answer

def H3 : Prop :=
  ∀ (f : ℕ → ℕ) (e : ℕ),
    Nat.RecursiveIn {fun x => Part.some (f x)} (oracleEval e f)

def H4 : Prop := ∀ A f, OMA.Mo456572.Adequacy.EffectiveCover A f → Adequate A f

open OMA.S_mo_456572

private def edgeAtom : Atom :=
  .relation 0 2 (fun i => .var (if i = 0 then 1 else 0))

private def tagSentence : Formula :=
  .all (.disj (.ex (.atom edgeAtom)) (.all (.negAtom edgeAtom)))

private theorem edgeAtom_holds (m : Marking) (x y : ℕ) :
    edgeAtom.holds m.presentation [y, x] ↔ m.edge x y = true := by
  rfl

private theorem tag_valid (m : Marking) : tagSentence.valid m.presentation 0 := by
  simp [tagSentence, edgeAtom, Formula.valid, Atom.valid, Term.valid, Marking.presentation]

private theorem tag_holds (m : Marking) : tagSentence.holds m.presentation [] := by
  classical
  change ∀ x, (∃ y, edgeAtom.holds m.presentation [y, x]) ∨
    ∀ y, ¬ edgeAtom.holds m.presentation [y, x]
  intro x
  by_cases h : ∃ y, edgeAtom.holds m.presentation [y, x]
  · exact Or.inl h
  · exact Or.inr fun y hy => h ⟨y, hy⟩

private theorem exists_edge (m : Marking) (n : ℕ) :
    (∃ y, m.edge (2 * n) y = true) ↔ (∃ s, m.hit n s = true) := by
  constructor
  · rintro ⟨y, hy⟩
    simp only [Marking.edge, Bool.and_eq_true, beq_iff_eq] at hy
    have hn : n = (y / 2).unpair.1 := by omega
    exact ⟨(y / 2).unpair.2, by simpa [hn] using hy.2⟩
  · rintro ⟨s, hs⟩
    use 2 * Nat.pair n s + 1
    have hd : (2 * Nat.pair n s + 1) / 2 = Nat.pair n s := by omega
    have hm : (2 * Nat.pair n s + 1) % 2 = 1 := by omega
    simp [Marking.edge, hd, hm, hs]

private theorem tag_correct (m : Marking) (f : ℕ → ℕ) (x e : ℕ)
    (h : (Formula.disj (.ex (.atom edgeAtom)) (.all (.negAtom edgeAtom))).realizes
      m.presentation f [2 * x] e) : e.unpair.1 = m.answer x := by
  classical
  rcases h with ⟨h, he⟩ | ⟨h, he⟩
  · have hv : ∃ y, m.edge (2 * x) y = true :=
      ⟨e.unpair.2.unpair.2, (edgeAtom_holds _ _ _).1 he⟩
    rw [h, Marking.answer, if_pos ((exists_edge _ _).1 hv)]
  · have hn : ¬ ∃ s, m.hit x s = true := by
      intro hs
      obtain ⟨y, hy⟩ := (exists_edge _ _).2 hs
      obtain ⟨d, _, hd⟩ := he y
      exact hd ((edgeAtom_holds _ _ _).2 hy)
    rw [h, Marking.answer, if_neg hn]

private theorem tag_extract (h3 : H3) (m : Marking) (f : ℕ → ℕ) (e : ℕ)
    (h : tagSentence.realizes m.presentation f [] e) :
    Nat.RecursiveIn {fun x => Part.some (f x)} (fun x => Part.some (m.answer x)) := by
  refine (Nat.RecursiveIn.comp .left
    ((h3 f e).comp (Primrec.nat_iff.1 Primrec.nat_double).recursiveIn)).of_eq_tot ?_
  intro x
  obtain ⟨d, hd, hr⟩ := h (2 * x)
  simp only [Part.bind_eq_bind, Part.coe_some, Part.bind_some]
  exact Part.mem_bind_iff.2 ⟨d, hd, by simpa using (tag_correct m f x d hr).symm⟩

private theorem adequate_of_le {A B : Presentation} {f : ℕ → ℕ}
    (h : SKLe A B) (hb : Adequate B f) : Adequate A f := by
  obtain ⟨tr, t, _, ht⟩ := h
  intro p hv hp
  obtain ⟨q, hqv, _, hq, htr⟩ := ht p hv hp
  obtain ⟨e, he⟩ := hb q hqv hq
  obtain ⟨d, _, hd⟩ := htr f e he
  exact ⟨d, hd⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_456572.main := by
  classical
  intro h1 h2 h3 h4
  have had (m : Marking) : Adequate m.presentation m.answer := by
    exact h4 _ _ (h2 m)
  obtain ⟨p, hp, hsep⟩ := h1
  have hex (i : ℕ) := exists_marking_of_re (p i) (hp i)
  choose m hhit using hex
  have hchar (i : ℕ) : (m i).answer = characteristic (p i) := by
    funext n
    simp only [Marking.answer, characteristic, hhit]
  have hm (i j : ℕ) (hij : i ≠ j) :
      ¬ Nat.RecursiveIn {fun x => Part.some ((m j).answer x)}
        (fun x => Part.some ((m i).answer x)) := by
    rw [hchar, hchar]
    exact hsep i j hij
  have sep : ∀ i j, i ≠ j → ¬ Adequate (m i).presentation (m j).answer := by
    intro i j hij ha
    obtain ⟨e, he⟩ := ha tagSentence (tag_valid _) (tag_holds _)
    exact hm i j hij (tag_extract h3 _ _ e he)
  let A := fun i => (m i).presentation
  have sepLe : ∀ i j, i ≠ j → ¬ SKLe (A i) (A j) :=
    fun i j hij h => sep i j hij (adequate_of_le h (had (m j)))
  refine ⟨⟨A 0, A 1, sepLe 0 1 (by decide), sepLe 1 0 (by decide)⟩, ?_⟩
  intro l
  let pairwise := fun i (B : Presentation) => SKLe (A i) B ∧ SKLe B (A i)
  have unique : ∀ i j B, pairwise i B → pairwise j B → i = j := by
    intro i j B hi hj
    by_contra hn
    exact sep i j hn (adequate_of_le hi.1 (adequate_of_le hj.2 (had (m j))))
  let rep : Presentation → ℕ := fun B =>
    if h : ∃ i, pairwise i B then Classical.choose h else 0
  let n := (l.map rep).sum + 1
  refine ⟨A n, ?_⟩
  intro B hB hn
  have hrep : rep B = n := by
    have h : ∃ i, pairwise i B := ⟨n, hn⟩
    exact (dif_pos h).trans (unique _ _ _ (Classical.choose_spec h) hn)
  have hle : rep B ≤ (l.map rep).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem hB)
  omega

end OMA.R_mo_456572_R1


-- Credit: @bigdegenenergy

open OMA.S_mo_456572

open OMA.S_mo_456572

namespace OMA.Mo456572.PriorityCompiler

open Encodable Filter

private def prefixCode (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  encode (List.ofFn fun i : Fin l => f i)

private structure Approx (f : ℕ → ℕ) (g : ℕ →. ℕ) where
  run : ℕ × ℕ →. ℕ
  partrec_run : Partrec run
  sound : ∀ x l d, d ∈ run (x, prefixCode f l) → d ∈ g x
  complete : ∀ x d, d ∈ g x → ∀ᶠ l in atTop, d ∈ run (x, prefixCode f l)

private def Approx.ignore {f : ℕ → ℕ} {g : ℕ →. ℕ} (h : Partrec g) :
    Approx f g where
  run := fun p => g p.1
  partrec_run := h.comp Computable.fst
  sound := fun _ _ _ hd => hd
  complete := fun _ _ hd => .of_forall fun _ => hd

private def Approx.query (f : ℕ → ℕ) : Approx f (fun x => Part.some (f x)) where
  run := fun p => ((decode (α := List ℕ) p.2).bind fun L => L[p.1]? : Option ℕ)
  partrec_run := Computable.ofOption (Primrec.option_bind
    (Primrec.decode.comp Primrec.snd)
    (Primrec.list_getElem?.comp₂ Primrec₂.right (Primrec.fst.comp₂ Primrec₂.left))).to_comp
  sound := by
    intro x l d hd
    have h : x < l ∧ f x = d := by
      simpa [prefixCode, Part.mem_coe, Option.mem_def, List.getElem?_eq_some_iff] using hd
    exact Part.mem_some_iff.mpr h.2.symm
  complete := by
    intro x d hd
    filter_upwards [eventually_gt_atTop x] with l hl
    have he := Part.mem_some_iff.mp hd
    simp [prefixCode, hl, he]

private theorem pairForm (u v : Part ℕ) :
    (Nat.pair <$> u <*> v) = u.bind (fun x => v.map (Nat.pair x)) := by
  apply Part.ext
  intro d
  simp only [seq_eq_bind_map, Part.bind_eq_bind, Part.map_eq_map,
    Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨funx, ⟨x, hx, rfl⟩, y, hy, he⟩
    exact ⟨x, hx, y, hy, he⟩
  · rintro ⟨x, hx, y, hy, he⟩
    exact ⟨Nat.pair x, ⟨x, hx, rfl⟩, y, hy, he⟩

private def Approx.pair {f : ℕ → ℕ} {g h : ℕ →. ℕ} (a : Approx f g) (b : Approx f h) :
    Approx f (fun n => Nat.pair <$> g n <*> h n) where
  run := fun p => Nat.pair <$> a.run p <*> b.run p
  partrec_run := by
    have hg : Partrec₂ fun (p : ℕ × ℕ) x => (b.run p).map (Nat.pair x) :=
      (b.partrec_run.comp Computable.fst |>.map
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp.to₂).to₂
    exact (a.partrec_run.bind hg).of_eq fun p => (pairForm _ _).symm
  sound := by
    intro x l d hd
    rw [pairForm] at hd ⊢
    obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
    obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).mp hy'
    exact Part.mem_bind_iff.mpr ⟨y, a.sound _ _ _ hy,
      (Part.mem_map_iff _).mpr ⟨z, b.sound _ _ _ hz, rfl⟩⟩
  complete := by
    intro x d hd
    rw [pairForm] at hd
    obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
    obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).mp hy'
    filter_upwards [a.complete _ _ hy, b.complete _ _ hz] with l hyl hzl
    rw [pairForm]
    exact Part.mem_bind_iff.mpr ⟨y, hyl, (Part.mem_map_iff _).mpr ⟨z, hzl, rfl⟩⟩

private def Approx.comp {f : ℕ → ℕ} {g h : ℕ →. ℕ} (a : Approx f g) (b : Approx f h) :
    Approx f (fun n => h n >>= g) where
  run := fun p => (b.run p).bind fun y => a.run (y, p.2)
  partrec_run := b.partrec_run.bind (a.partrec_run.comp
    (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂
  sound := by
    intro x l d hd
    obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
    exact Part.mem_bind_iff.mpr ⟨y, b.sound _ _ _ hy, a.sound _ _ _ hy'⟩
  complete := by
    intro x d hd
    obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
    filter_upwards [b.complete _ _ hy, a.complete _ _ hy'] with l hyl hdl
    exact Part.mem_bind_iff.mpr ⟨y, hyl, hdl⟩

private def recur (g h : ℕ →. ℕ) (x n : ℕ) : Part ℕ :=
  n.rec (g x) fun y ih => ih.bind fun z => h (Nat.pair x (Nat.pair y z))

private def Approx.prec {f : ℕ → ℕ} {g h : ℕ →. ℕ} (a : Approx f g) (b : Approx f h) :
    Approx f (fun p => recur g h p.unpair.1 p.unpair.2) where
  run := fun p => recur (fun x => a.run (x, p.2)) (fun x => b.run (x, p.2))
    p.1.unpair.1 p.1.unpair.2
  partrec_run := by
    have hstep : Partrec₂ fun (p : ℕ × ℕ) (v : ℕ × ℕ) =>
        b.run (Nat.pair p.1.unpair.1 (Nat.pair v.1 v.2), p.2) :=
      (b.partrec_run.comp
        ((Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.snd.comp Primrec.fst)).to_comp).to₂
    exact Partrec.nat_rec ((Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to_comp)
      (a.partrec_run.comp
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair Primrec.snd).to_comp) hstep
  sound := by
    intro p l d
    change d ∈ recur (fun x => a.run (x, prefixCode f l))
      (fun x => b.run (x, prefixCode f l)) p.unpair.1 p.unpair.2 →
      d ∈ recur g h p.unpair.1 p.unpair.2
    generalize p.unpair.2 = n
    induction n generalizing d with
    | zero => exact a.sound _ _ _
    | succ n ih =>
      intro hd
      obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
      exact Part.mem_bind_iff.mpr ⟨y, ih _ hy, b.sound _ _ _ hy'⟩
  complete := by
    intro p d
    change d ∈ recur g h p.unpair.1 p.unpair.2 → ∀ᶠ l in atTop,
      d ∈ recur (fun x => a.run (x, prefixCode f l)) (fun x => b.run (x, prefixCode f l))
        p.unpair.1 p.unpair.2
    generalize p.unpair.2 = n
    induction n generalizing d with
    | zero => exact a.complete _ _
    | succ n ih =>
      intro hd
      obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
      filter_upwards [ih _ hy, b.complete _ _ hy'] with l hyl hdl
      exact Part.mem_bind_iff.mpr ⟨y, hyl, hdl⟩

private noncomputable def Approx.rfind {f : ℕ → ℕ} {g : ℕ →. ℕ} (a : Approx f g) :
    Approx f (fun x => Nat.rfind fun n => (fun m => decide (m = 0)) <$> g (Nat.pair x n)) where
  run := fun p => Nat.rfind fun n => (fun m => decide (m = 0)) <$> a.run (Nat.pair p.1 n, p.2)
  partrec_run := by
    have test : Computable₂ fun (_ : (ℕ × ℕ) × ℕ) (m : ℕ) => decide (m = 0) :=
      (Primrec.eq.comp (Primrec.snd : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2)
        (Primrec.const 0)).decide.to_comp.to₂
    exact Partrec.rfind <| Partrec.to₂ <| (a.partrec_run.comp
      ((Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
        (Primrec.snd.comp Primrec.fst)).to_comp).map test
  sound := by
    intro x l d hd
    obtain ⟨hy, hm⟩ := Nat.mem_rfind.mp hd
    apply Nat.mem_rfind.mpr
    constructor
    · obtain ⟨y, hy, he⟩ := (Part.mem_map_iff _).mp hy
      exact (Part.mem_map_iff _).mpr ⟨y, a.sound _ _ _ hy, he⟩
    · intro n hn
      obtain ⟨z, hz, he⟩ := (Part.mem_map_iff _).mp (hm hn)
      exact (Part.mem_map_iff _).mpr ⟨z, a.sound _ _ _ hz, he⟩
  complete := by
    intro x d hd
    obtain ⟨hy, hm⟩ := Nat.mem_rfind.mp hd
    obtain ⟨y, hy, he⟩ := (Part.mem_map_iff _).mp hy
    have ha : ∀ i : Fin d, ∀ᶠ l in atTop,
        false ∈ (fun m : ℕ => decide (m = 0)) <$> a.run (Nat.pair x i, prefixCode f l) := by
      intro i
      obtain ⟨z, hz, hne⟩ := (Part.mem_map_iff _).mp (hm i.isLt)
      filter_upwards [a.complete _ _ hz] with l hzl
      exact (Part.mem_map_iff _).mpr ⟨z, hzl, hne⟩
    have hall := Filter.eventually_all.mpr ha
    filter_upwards [a.complete _ _ hy, hall] with l hyl hl
    exact Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨y, hyl, he⟩, fun {n} hn => hl ⟨n, hn⟩⟩

private theorem compileAux (f : ℕ → ℕ) {g : ℕ →. ℕ}
    (hg : Nat.RecursiveIn {fun x => Part.some (f x)} g) : Nonempty (Approx f g) := by
  induction hg with
  | zero => exact ⟨.ignore (Computable.const 0).partrec⟩
  | succ => exact ⟨.ignore Primrec.succ.to_comp.partrec⟩
  | left => exact ⟨.ignore (Primrec.fst.comp Primrec.unpair).to_comp.partrec⟩
  | right => exact ⟨.ignore (Primrec.snd.comp Primrec.unpair).to_comp.partrec⟩
  | oracle g h =>
    have he : g = (fun x => Part.some (f x)) := h
    subst g
    exact ⟨.query f⟩
  | pair _ _ a b => exact ⟨a.some.pair b.some⟩
  | comp _ _ a b => exact ⟨a.some.comp b.some⟩
  | prec _ _ a b => exact ⟨a.some.prec b.some⟩
  | rfind _ a => exact ⟨a.some.rfind⟩

private theorem eval_eq_of_approx {f : ℕ → ℕ} {g : ℕ →. ℕ} (a : Approx f g)
    (c : Nat.Partrec.Code) (x input : ℕ)
    (evalEq : ∀ l, c.eval (Nat.pair input (prefixCode f l)) = a.run (x, prefixCode f l)) :
    oracleEval (encode c + 1) f input = g x := by
  let stages := fun s : ℕ => c.evaln s.unpair.2 (Nat.pair input (prefixCode f s.unpair.1))
  change Nat.rfindOpt (fun s : ℕ => (Nat.Partrec.Code.ofNatCode (encode c)).evaln s.unpair.2
    (Nat.pair input (prefixCode f s.unpair.1))) = g x
  rw [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode]
  change Nat.rfindOpt stages = g x
  have sound : ∀ d ∈ Nat.rfindOpt stages, d ∈ g x := by
    intro d hd
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hd
    have hs' := Nat.Partrec.Code.evaln_sound hs
    change d ∈ c.eval (Nat.pair input (prefixCode f s.unpair.1)) at hs'
    exact a.sound _ _ _ (evalEq _ ▸ hs')
  apply Part.ext
  intro d
  refine ⟨sound d, fun hd => ?_⟩
  obtain ⟨l, hl⟩ := (a.complete _ _ hd).exists
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp ((evalEq l).symm ▸ hl)
  have dh : (Nat.rfindOpt stages).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Nat.pair l t, d, by simpa [stages] using ht⟩
  have hv := Part.get_mem dh
  rwa [Part.mem_unique (sound _ hv) hd] at hv


theorem exists_index_factory (f : ℕ → ℕ) {g : ℕ →. ℕ}
    (hg : Nat.RecursiveIn {fun x => Part.some (f x)} g) :
    ∃ idx : ℕ → ℕ, Computable idx ∧
      ∀ v x, oracleEval (idx v) f x = g (Nat.pair v x) := by
  obtain ⟨a⟩ := compileAux f hg
  let program : ℕ →. ℕ := fun n =>
    a.run (Nat.pair n.unpair.1 n.unpair.2.unpair.1, n.unpair.2.unpair.2)
  let leftProj : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
  let rightProj : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hprog : Partrec program := a.partrec_run.comp
    ((Primrec₂.natPair.comp leftProj (leftProj.comp rightProj)).pair (rightProj.comp rightProj)).to_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hprog)
  refine ⟨fun v => encode (c.curry v) + 1, ?_, fun v x => ?_⟩
  · exact (Primrec.succ.comp (Primrec.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id))).to_comp
  · apply eval_eq_of_approx a
    intro l
    rw [Nat.Partrec.Code.eval_curry, hc]
    simp [program]

end OMA.Mo456572.PriorityCompiler

namespace OMA.Mo456572.Priority

open Encodable

private abbrev Positive := List (ℕ × ℕ)
private abbrev Slots := List (ℕ × (ℕ × Bool))
private abbrev State := Positive × Slots

private def bit (l : Positive) (i x : ℕ) : ℕ :=
  if (i, x) ∈ l then 1 else 2

private theorem bitPrim :
    Primrec fun p : Positive × (ℕ × ℕ) => bit p.1 p.2.1 p.2.2 := by
  apply (Primrec.ite
    (Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.snd Primrec.fst)
      (Primrec.list_length.comp Primrec.fst)) (Primrec.const 1) (Primrec.const 2)).of_eq
  intro p
  simp [bit, List.idxOf_lt_length_iff]

private def target (p : ℕ) := p.unpair.1
private def oracle (p : ℕ) := p.unpair.2.unpair.1
private def program (p : ℕ) := Nat.Partrec.Code.ofNatCode p.unpair.2.unpair.2

private def stagePriority (s : ℕ) := s.unpair.1
private def stageLength (s : ℕ) := s.unpair.2.unpair.1
private def stageTime (s : ℕ) := s.unpair.2.unpair.2

private def run (s : ℕ) (pos : Positive) (w : ℕ) : Option ℕ :=
  (program (stagePriority s)).evaln (stageTime s) (Nat.pair w
    (encode ((List.range (stageLength s)).map (bit pos (oracle (stagePriority s))))))

private theorem runPrim :
    Primrec fun p : (ℕ × Positive) × ℕ => run p.1.1 p.1.2 p.2 := by
  let leftProj : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
  let rightProj : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hp : Primrec fun p : (ℕ × Positive) × ℕ => stagePriority p.1.1 :=
    leftProj.comp (Primrec.fst.comp Primrec.fst)
  have hlength : Primrec fun p : (ℕ × Positive) × ℕ => stageLength p.1.1 :=
    (leftProj.comp rightProj).comp (Primrec.fst.comp Primrec.fst)
  have htime : Primrec fun p : (ℕ × Positive) × ℕ => stageTime p.1.1 :=
    (rightProj.comp rightProj).comp (Primrec.fst.comp Primrec.fst)
  have hcode : Primrec fun p : (ℕ × Positive) × ℕ => program (stagePriority p.1.1) :=
    (Primrec.ofNat Nat.Partrec.Code).comp ((rightProj.comp rightProj).comp hp)
  have hb : Primrec₂ fun (p : (ℕ × Positive) × ℕ) i => bit p.1.2 (oracle (stagePriority p.1.1)) i :=
    (bitPrim.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      (((leftProj.comp rightProj).comp (hp.comp Primrec.fst)).pair Primrec.snd))).to₂
  exact Nat.Partrec.Code.primrec_evaln.comp ((htime.pair hcode).pair
    (Primrec₂.natPair.comp Primrec.snd (Primrec.encode.comp
      (Primrec.list_map (Primrec.list_range.comp hlength) hb))))

-- A successful action marks its witness if the program returned a value other than one.
-- It discards every slot of lower priority. A new slot always uses the current stage as its witness.
private def advanceFound (x : ℕ × State) (wd : ℕ × Bool) : State :=
  let p := stagePriority x.1
  if wd.2 then x.2 else
    (run x.1 x.2.1 wd.1).casesOn x.2 (fun d =>
      let positives := if d = 1 then x.2.1 else (target p, wd.1) :: x.2.1
      (positives, (p, wd.1, true) :: x.2.2.filter (fun e => e.1 < p)))

private def advance (s : ℕ) (state : State) : State :=
  let p := stagePriority s
  (state.2.lookup p).casesOn (state.1, (p, s, false) :: state.2) (advanceFound (s, state))

private theorem advancePrim : Primrec₂ advance := by
  let leftProj : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
  have hp : Primrec fun x : ℕ × State => stagePriority x.1 := leftProj.comp Primrec.fst
  have hlookup : Primrec fun x : ℕ × State => x.2.2.lookup (stagePriority x.1) :=
    Primrec.listLookup.comp hp (Primrec.snd.comp Primrec.snd)
  have hnew : Primrec fun x : ℕ × State =>
      (x.2.1, (stagePriority x.1, x.1, false) :: x.2.2) :=
    (Primrec.fst.comp Primrec.snd).pair (Primrec.list_cons.comp
      (hp.pair (Primrec.fst.pair (Primrec.const false))) (Primrec.snd.comp Primrec.snd))
  have hcase : Primrec₂ advanceFound := by
    let x : Primrec (@Prod.fst (ℕ × State) (ℕ × Bool)) := Primrec.fst
    let wd : Primrec (@Prod.snd (ℕ × State) (ℕ × Bool)) := Primrec.snd
    change Primrec fun w : (ℕ × State) × (ℕ × Bool) => advanceFound w.1 w.2
    unfold advanceFound
    apply Primrec.ite (Primrec.eq.comp (Primrec.snd.comp wd) (Primrec.const true)) (Primrec.snd.comp x)
    apply Primrec.option_casesOn
      (runPrim.comp (((Primrec.fst.comp x).pair (Primrec.fst.comp (Primrec.snd.comp x))).pair
        (Primrec.fst.comp wd))) (Primrec.snd.comp x)
    let Y := ((ℕ × State) × (ℕ × Bool)) × ℕ
    let xl : Primrec fun y : Y => y.1.1 := x.comp Primrec.fst
    let wl : Primrec fun y : Y => y.1.2.1 := (Primrec.fst.comp wd).comp Primrec.fst
    let pl : Primrec fun y : Y => stagePriority y.1.1.1 := hp.comp xl
    let pos : Primrec fun y : Y => y.1.1.2.1 := Primrec.fst.comp (Primrec.snd.comp xl)
    let sl : Primrec fun y : Y => y.1.1.2.2 := Primrec.snd.comp (Primrec.snd.comp xl)
    have keep : PrimrecRel fun (e : ℕ × (ℕ × Bool)) (r : ℕ) => e.1 < r :=
      Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) Primrec.snd
    change Primrec fun a : Y => _
    exact (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 1)) pos
      (Primrec.list_cons.comp ((leftProj.comp pl).pair wl) pos)).pair
      (Primrec.list_cons.comp (pl.pair (wl.pair (Primrec.const true))) (keep.listFilter.comp sl pl))
  exact (Primrec.option_casesOn hlookup hnew hcase).to₂

private def stage : ℕ → State :=
  Nat.rec ([], []) advance

private theorem stagePrim : Primrec stage :=
  Primrec.nat_rec₁ ([], []) advancePrim

private theorem pos_subset (s : ℕ) (x : State) : x.1 ⊆ (advance s x).1 := by
  intro a ha
  unfold advance
  cases hx : x.2.lookup (stagePriority s) with
  | none => simpa [hx] using ha
  | some wd =>
    rcases wd with ⟨w, done⟩
    cases done
    · cases hr : run s x.1 w with
      | none => simpa [hx, advanceFound, hr] using ha
      | some d =>
        by_cases h : d = 1
        · simpa [hx, advanceFound, hr, h] using ha
        · simpa [hx, advanceFound, hr, h] using List.mem_cons_of_mem (target (stagePriority s), w) ha
    · simpa [hx, advanceFound] using ha

private theorem pos_mono {s t : ℕ} (h : s ≤ t) : (stage s).1 ⊆ (stage t).1 := by
  induction t, h using Nat.le_induction with
  | base => exact fun _ h => h
  | succ t _ ih => exact fun _ h => pos_subset t (stage t) (ih h)

def marked (i x : ℕ) : Prop := ∃ s, (i, x) ∈ (stage s).1

theorem marked_re (i : ℕ) : REPred (marked i) := by
  let test := fun (x s : ℕ) => bit (stage s).1 i x == 1
  have hp : Primrec₂ test :=
    Primrec.beq.comp (bitPrim.comp
      ((Primrec.fst.comp (stagePrim.comp Primrec.snd)).pair
        ((Primrec.const i).pair Primrec.fst))) (Primrec.const 1)
  have h : Partrec fun x => Nat.rfind fun s => (Part.some (test x s) : Part Bool) :=
    Partrec.rfind hp.to_comp.partrec₂
  refine h.dom_re.of_eq fun x => ?_
  refine (Nat.rfind_dom (p := (fun s => Part.some (test x s)))).trans ?_
  simp [test, bit, marked]

end OMA.Mo456572.Priority
namespace OMA.Mo456572.Priority

private def slot (s p : ℕ) : Option (ℕ × Bool) :=
  (stage s).2.lookup p

private def action (s : ℕ) : Option (ℕ × ℕ) :=
  match slot s (stagePriority s) with
  | some (w, false) => (run s (stage s).1 w).map (Prod.mk w)
  | _ => none

private theorem action_spec {s w d : ℕ} :
    action s = some (w, d) ↔
      slot s (stagePriority s) = some (w, false) ∧ run s (stage s).1 w = some d := by
  unfold action
  cases h : slot s (stagePriority s) with
  | none => simp
  | some ab =>
    rcases ab with ⟨a, b⟩
    cases b with
    | true => simp
    | false =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Option.some.injEq, and_true]
      grind

private theorem lookup_keep (l : Slots) (p r : ℕ) (h : p < r) :
    (l.filter fun e => e.1 < r).lookup p = l.lookup p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨key, val⟩
    by_cases he : key = p
    · subst key
      simp [h, List.lookup]
    · have hb : (p == key) = false := by simp [Ne.symm he]
      by_cases hk : key < r <;> simp [List.lookup, hb, hk, ih]

private theorem lookup_drop (l : Slots) (p r : ℕ) (h : r ≤ p) :
    (l.filter fun e => e.1 < r).lookup p = none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases a with ⟨key, val⟩
    by_cases hk : key < r
    · have he : key ≠ p := by omega
      have hb : (p == key) = false := by simp [Ne.symm he]
      simp [hk, List.lookup, hb, ih]
    · simpa [hk] using ih

private theorem slot_action {s p w d : ℕ} (ha : action s = some (w, d)) :
    slot (s + 1) p = if p = stagePriority s then some (w, true)
      else if p < stagePriority s then slot s p else none := by
  obtain ⟨hs, hr⟩ := action_spec.mp ha
  change (advance s (stage s)).2.lookup p = _
  simp only [advance]
  rw [show (stage s).2.lookup (stagePriority s) = some (w, false) from hs]
  simp only [advanceFound, Bool.false_eq_true, if_false, hr]
  by_cases h : p = stagePriority s
  · subst p
    simp [List.lookup]
  · have hb : (p == stagePriority s) = false := by simp [h]
    by_cases hp : p < stagePriority s
    · simp [List.lookup, h, hb, hp, lookup_keep _ _ _ hp, slot]
    · have hd : stagePriority s ≤ p := by omega
      simp [List.lookup, h, hb, hp, lookup_drop _ _ _ hd]

private theorem slot_quiet {s p : ℕ} (ha : action s = none) :
    slot (s + 1) p =
    if p = stagePriority s ∧ slot s p = none then some (s, false) else slot s p := by
  change (advance s (stage s)).2.lookup p = _
  simp only [advance]
  unfold action at ha
  cases hs : slot s (stagePriority s) with
  | none =>
    rw [show (stage s).2.lookup (stagePriority s) = none from hs]
    by_cases h : p = stagePriority s
    · subst p
      have hh : (stage s).2.lookup (stagePriority s) = none := hs
      simp [hh, slot, List.lookup]
    · have hb : (p == stagePriority s) = false := by simp [h]
      simp [h, hb, slot, List.lookup]
  | some a =>
    rcases a with ⟨w, b⟩
    rw [show (stage s).2.lookup (stagePriority s) = some (w, b) from hs]
    have hd : ¬(p = stagePriority s ∧ slot s p = none) := by
      rintro ⟨rfl, hn⟩
      rw [hs] at hn
      contradiction
    simp only [if_neg hd]
    cases b
    · have hr : run s (stage s).1 w = none := by
        rw [hs] at ha
        simpa using ha
      simp [hr, slot, advanceFound]
    · rfl

private def quietBelow (p t : ℕ) : Prop :=
  ∀ s ≥ t, stagePriority s < p → action s = none

private theorem done_persists {p s w : ℕ} (hs : slot s p = some (w, true))
    (hq : quietBelow p s) : ∀ t ≥ s, slot t p = some (w, true) := by
  intro t hst
  induction t, hst using Nat.le_induction with
  | base => exact hs
  | succ t ht ih =>
    cases ht' : action t with
    | none => simp [slot_quiet ht', ih]
    | some wd =>
      rcases wd with ⟨w', d⟩
      have hne : stagePriority t ≠ p := by
        intro h
        have hh := (action_spec.mp ht').1
        rw [h, ih] at hh
        simp at hh
      have hlt : p < stagePriority t := by
        by_contra h
        have hh := hq t ht (by omega)
        rw [ht'] at hh
        contradiction
      rw [slot_action ht', if_neg hne.symm, if_pos hlt, ih]

-- After the last action of higher priority, a slot changes from pending to done at most once.
private theorem finite_injury (p : ℕ) : ∃ t, quietBelow p t := by
  induction p with
  | zero => exact ⟨0, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ p ih =>
    obtain ⟨t, ht⟩ := ih
    classical
    by_cases h : ∃ s ≥ t, stagePriority s = p ∧ (action s).isSome
    · obtain ⟨s, hs, hp, hs'⟩ := h
      obtain ⟨⟨w,d⟩, ha⟩ := Option.isSome_iff_exists.mp hs'
      have ha' : action s = some (w,d) := ha
      have hw : slot (s+1) p = some (w,true) := by
        simp [slot_action ha', hp]
      have hq : quietBelow p (s + 1) :=
        fun u hu => ht u (by omega)
      refine ⟨s+1, fun u hu hup => ?_⟩
      by_cases hu' : stagePriority u < p
      · exact hq u hu hu'
      have he : stagePriority u = p := by omega
      unfold action
      rw [he, done_persists hw hq u hu]
    · refine ⟨t, fun s hs hp => ?_⟩
      by_cases hlt : stagePriority s < p
      · exact ht s hs hlt
      have he : stagePriority s = p := by omega
      cases hact : action s with
      | none => rfl
      | some a => exact (h ⟨s, hs, he, by simp [hact]⟩).elim

end OMA.Mo456572.Priority
namespace OMA.Mo456572.Priority

private theorem positive_action {s w d : ℕ} (ha : action s = some (w, d)) :
    (stage (s+1)).1 = if d = 1 then (stage s).1 else (target (stagePriority s), w) :: (stage s).1 := by
  obtain ⟨hs, hr⟩ := action_spec.mp ha
  change (advance s (stage s)).1 = _
  simp [advance, advanceFound, show (stage s).2.lookup (stagePriority s) = some (w, false) from hs, hr]

private theorem positive_quiet {s : ℕ} (ha : action s = none) :
    (stage (s+1)).1 = (stage s).1 := by
  change (advance s (stage s)).1 = _
  unfold action at ha
  cases hs : slot s (stagePriority s) with
  | none =>
    simp [advance, show (stage s).2.lookup (stagePriority s) = none from hs]
  | some wd =>
    rcases wd with ⟨w,b⟩
    cases b with
    | false =>
      have hr : run s (stage s).1 w = none := by simpa [hs] using ha
      simp [advance, advanceFound,
        show (stage s).2.lookup (stagePriority s) = some (w, false) from hs, hr]
    | true =>
      simp [advance, advanceFound, show (stage s).2.lookup (stagePriority s) = some (w, true) from hs]

private theorem slot_origin {s p w : ℕ} {b : Bool} (h : slot s p = some (w,b)) :
    w < s ∧ stagePriority w = p := by
  induction s generalizing b with
  | zero => simp [slot, stage] at h
  | succ s ih =>
    cases ha : action s with
    | none =>
      rw [slot_quiet ha] at h
      split at h
      · rename_i hnew
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨by omega, by rw [← h.1, ← hnew.1]⟩
      · obtain ⟨hlt, hr⟩ := ih h
        exact ⟨by omega, hr⟩
    | some wd =>
      rcases wd with ⟨x,d⟩
      rw [slot_action ha] at h
      split at h
      · rename_i hp
        have hh := (action_spec.mp ha).1
        rw [← hp] at hh
        have hw : x = w := congrArg Prod.fst (Option.some.inj h)
        rw [hw] at hh
        obtain ⟨hlt, he⟩ := ih hh
        exact ⟨by omega, he⟩
      · split at h
        · obtain ⟨hlt, he⟩ := ih h
          exact ⟨by omega, he⟩
        · contradiction

private theorem no_pending_after_action {s w d : ℕ} (ha : action s = some (w,d)) :
    ∀ t > s, slot t (stagePriority s) ≠ some (w,false) := by
  let p := stagePriority s
  have hw : w < s := (slot_origin (action_spec.mp ha).1).1
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    simp [slot_action ha]
  | succ t ht ih =>
    intro h
    cases ht' : action t with
    | none =>
      rw [slot_quiet ht'] at h
      split at h
      · have hw' := congrArg Prod.fst (Option.some.inj h)
        omega
      · exact ih h
    | some a =>
      obtain ⟨y,e⟩ := a
      rw [slot_action ht'] at h
      split at h
      · simp at h
      · split at h
        · exact ih h
        · contradiction

private theorem action_unique {s t w d e : ℕ} (hs : action s = some (w,d)) (ht : action t = some (w,e)) :
    s = t := by
  have hps := (slot_origin (action_spec.mp hs).1).2
  have hpt := (slot_origin (action_spec.mp ht).1).2
  rcases lt_trichotomy s t with h | h | h
  · exact (no_pending_after_action hs t h (by simpa [← hps, hpt] using (action_spec.mp ht).1)).elim
  · exact h
  · exact (no_pending_after_action ht s h (by simpa [← hpt, hps] using (action_spec.mp hs).1)).elim

private theorem marked_action (i w : ℕ) :
    marked i w ↔ ∃ s d, action s = some (w,d) ∧ target (stagePriority s) = i ∧ d ≠ 1 := by
  constructor
  · rintro ⟨s, hs⟩
    induction s with
    | zero => simp [stage] at hs
    | succ s ih =>
      cases ha : action s with
      | none => exact ih (positive_quiet ha ▸ hs)
      | some wd =>
        rcases wd with ⟨z,d⟩
        rw [positive_action ha] at hs
        split at hs
        · exact ih hs
        · rename_i hd
          obtain hz | hz := List.mem_cons.mp hs
          · obtain ⟨hi, hz⟩ := Prod.mk.inj hz
            exact ⟨s,d, by rwa [hz], hi.symm, hd⟩
          · exact ih hz
  · rintro ⟨s,d,ha,hi,hd⟩
    exact ⟨s+1, by simp [positive_action ha, hi, hd]⟩

private noncomputable def answer (i x : ℕ) : ℕ :=
  open Classical in if marked i x then 1 else 2

private theorem prefix_stable (j l : ℕ) :
    ∃ s, ∀ t ≥ s, ∀ x < l, bit (stage t).1 j x = answer j x := by
  classical
  have hw (x : Fin l) : ∀ᶠ t in Filter.atTop, bit (stage t).1 j x = answer j x := by
    by_cases hm : marked j x
    · obtain ⟨s,hs⟩ := hm
      filter_upwards [Filter.eventually_ge_atTop s] with t ht
      simp [bit, answer, show marked j x from ⟨s, hs⟩, pos_mono ht hs]
    · exact Filter.Eventually.of_forall fun t => by
        have h : (j,(x : ℕ)) ∉ (stage t).1 := fun ht => hm ⟨t,ht⟩
        simp [bit, answer, hm, h]
  obtain ⟨s,hs⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hw)
  exact ⟨s, fun t htx x hx => hs t htx ⟨x,hx⟩⟩

private theorem no_low_witness {s p : ℕ} (hreset : ∀ q > p, slot (s+1) q = none) :
    ∀ t ≥ s + 1, ∀ q > p, ∀ w b, slot t q = some (w,b) → s < w := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro q hq w b hs
    rw [hreset q hq] at hs
    contradiction
  | succ t ht ih =>
    intro q hq w b hs
    cases hact : action t with
    | none =>
      rw [slot_quiet hact] at hs
      split at hs
      · have hw : _ = w := congrArg Prod.fst (Option.some.inj hs)
        omega
      · exact ih q hq w b hs
    | some a =>
      obtain ⟨x,d⟩ := a
      rw [slot_action hact] at hs
      split at hs
      · rename_i hEq
        have hw : x = w := congrArg Prod.fst (Option.some.inj hs)
        have hp := (action_spec.mp hact).1
        rw [← hEq, hw] at hp
        exact ih q hq w false hp
      · split at hs
        · exact ih q hq w b hs
        · contradiction

-- A permanent action preserves its oracle prefix. Every later witness at lower priority
-- was allocated after the action and lies above the prefix.
private theorem stable_action_prefix {s w d : ℕ} (hact : action s = some (w,d))
    (hq : quietBelow (stagePriority s) (s+1))
    (hne : target (stagePriority s) ≠ oracle (stagePriority s)) :
    ∀ x < stageLength s, bit (stage s).1 (oracle (stagePriority s)) x =
      answer (oracle (stagePriority s)) x := by
  let p := stagePriority s
  let j := oracle p
  have hlen : stageLength s ≤ s := (Nat.unpair_left_le _).trans (Nat.unpair_right_le _)
  have hr : ∀ q > p, slot (s+1) q = none := by
    intro q hq'
    simp [slot_action hact, show q ≠ stagePriority s by omega, show ¬q < stagePriority s by omega]
  have hp : slot (s+1) p = some (w,true) := by simp [slot_action hact, p]
  intro x hx
  have hbase : ((j,x) ∈ (stage (s+1)).1) ↔ ((j,x) ∈ (stage s).1) := by
    rw [positive_action hact]
    by_cases hd : d = 1
    · simp [hd]
    · simp [hd, j, p, Prod.mk.injEq, Ne.symm hne]
  have hstay : ∀ t ≥ s+1, ((j,x) ∈ (stage t).1) ↔ ((j,x) ∈ (stage s).1) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hbase
    | succ t ht ih =>
      cases ha : action t with
      | none => rw [positive_quiet ha, ih]
      | some wd =>
        rcases wd with ⟨y,d'⟩
        have hr' : p < stagePriority t := by
          by_contra h
          have hh : stagePriority t ≤ p := by omega
          obtain hlt | he := lt_or_eq_of_le hh
          · have hno := hq t ht hlt
            rw [ha] at hno
            contradiction
          · have hdone := done_persists hp hq t ht
            have hh := (action_spec.mp ha).1
            rw [he, hdone] at hh
            simp at hh
        have hy := no_low_witness hr t ht _ hr' y false (action_spec.mp ha).1
        rw [positive_action ha]
        by_cases hd : d' = 1
        · simpa [hd] using ih
        · simpa [hd, Prod.mk.injEq, show x ≠ y by omega] using ih
  classical
  have he : marked j x ↔ (j,x) ∈ (stage s).1 := by
    constructor
    · rintro ⟨t,ht⟩
      by_cases ht' : s+1 ≤ t
      · exact (hstay t ht').mp ht
      · exact pos_mono (show t ≤ s by omega) ht
    · exact fun h => ⟨s,h⟩
  change bit (stage s).1 j x = answer j x
  by_cases hm : marked j x
  · simp [bit, answer, hm, he.mp hm]
  · have hn : (j,x) ∉ (stage s).1 := fun hh => hm (he.mpr hh)
    simp [bit, answer, hm, hn]

end OMA.Mo456572.Priority
open Encodable

namespace OMA.Mo456572.Priority

private theorem codePrefix_eq (s j l : ℕ)
    (h : ∀ x < l, bit (stage s).1 j x = answer j x) :
    encode ((List.range l).map (bit (stage s).1 j)) =
    OMA.Mo456572.PriorityCompiler.prefixCode (answer j) l := by
  unfold OMA.Mo456572.PriorityCompiler.prefixCode
  congr 1
  apply List.ext_getElem (by simp)
  intro x hx hx'
  have hlt : x < l := by simpa using hx
  simpa using h x hlt

private theorem eventually_done (p : ℕ) (c : Nat.Partrec.Code)
    (hc : program p = c)
    (htot : ∀ x, ∃ l d, d ∈ c.eval (Nat.pair x (OMA.Mo456572.PriorityCompiler.prefixCode (answer (oracle p)) l))) :
    ∃ s w, ∀ t ≥ s, slot t p = some (w,true) := by
  classical
  obtain ⟨t, hquiet⟩ := finite_injury p
  by_contra h
  have hf (s : ℕ) (hs : t ≤ s) (hp : stagePriority s = p) : action s = none := by
    cases ha : action s with
    | none => rfl
    | some wd =>
      obtain ⟨w,d⟩ := wd
      have hh : slot (s+1) p = some (w,true) := by simp [slot_action ha,hp]
      exact (h ⟨s+1,w,done_persists hh fun u hu => hquiet u (by omega)⟩).elim
  have hn (s : ℕ) (hs : t ≤ s) (w : ℕ) : slot s p ≠ some (w,true) :=
    fun hw => h ⟨s,w,done_persists hw fun u hu => hquiet u (by omega)⟩
  let s := Nat.pair p t
  have hts : t ≤ s := Nat.right_le_pair _ _
  have hp : stagePriority s = p := by simp [s, stagePriority]
  have hw : ∃ w, slot (s+1) p = some (w,false) := by
    cases ha : slot s p with
    | none => exact ⟨s, by simp [slot_quiet (hf _ hts hp), hp, ha]⟩
    | some a =>
      obtain ⟨w,b⟩ := a
      cases b with
      | true => exact (hn _ hts w ha).elim
      | false => exact ⟨w, by simp [slot_quiet (hf _ hts hp), hp, ha]⟩
  obtain ⟨w,hw⟩ := hw
  have hslt : ∀ u ≥ s+1, slot u p = some (w,false) := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => exact hw
    | succ u hu ih =>
      cases hu' : action u with
      | none => simp [slot_quiet hu', ih]
      | some a =>
        have hup : p < stagePriority u := by
          by_contra hn
          obtain hel | heq := lt_or_eq_of_le (Nat.le_of_not_gt hn)
          · have hno := hquiet u (by omega) hel
            rw [hu'] at hno
            contradiction
          · have hno := hf u (by omega) heq
            rw [hu'] at hno
            contradiction
        obtain ⟨x,d⟩ := a
        simp [slot_action hu', ih, ne_of_lt hup, hup]
  obtain ⟨l,d,hd⟩ := htot w
  obtain ⟨fuel,hfuel⟩ := Nat.Partrec.Code.evaln_complete.mp hd
  obtain ⟨u,hu⟩ := prefix_stable (oracle p) l
  let v := max (s+1) (max u fuel)
  let z := Nat.pair p (Nat.pair l v)
  have hv : v ≤ z := (Nat.right_le_pair l v).trans (Nat.right_le_pair p (Nat.pair l v))
  have hzp : stagePriority z = p := by simp [z, stagePriority]
  have hzl : stageLength z = l := by simp [z, stageLength]
  have hzt : stageTime z = v := by simp [z, stageTime]
  have hz : s+1 ≤ z := (le_max_left _ _).trans hv
  have hvu : u ≤ z := ((le_max_left _ _).trans (le_max_right _ _)).trans hv
  have hh := hslt z hz
  have hre : run z (stage z).1 w = some d := by
    rw [run, hzp, hzl, hzt, hc, codePrefix_eq _ _ _ (hu z hvu)]
    exact Nat.Partrec.Code.evaln_mono ((le_max_right _ _).trans (le_max_right _ _)) hfuel
  have hact : action z = some (w,d) := action_spec.mpr ⟨by simpa [hzp] using hh,hre⟩
  have hno := hf z (by omega) hzp
  rw [hact] at hno
  contradiction

private theorem permanent_action {p : ℕ}
    (h : ∃ s w, ∀ t ≥ s, slot t p = some (w,true)) :
    ∃ s w d, stagePriority s = p ∧ action s = some (w,d) ∧ quietBelow p (s+1) := by
  classical
  let n := Nat.find (show ∃ s, ∃ w, ∀ t ≥ s, slot t p = some (w,true) from h)
  obtain ⟨w, hw⟩ := Nat.find_spec (show ∃ s, ∃ w, ∀ t ≥ s, slot t p = some (w,true) from h)
  change ∀ t ≥ n, slot t p = some (w,true) at hw
  have hn : n ≠ 0 := by
    intro hzero
    have hh := hw 0 (by omega)
    simp [slot, stage] at hh
  let s := n - 1
  have hsn : s+1 = n := by omega
  have hcur := hw (s+1) (by omega)
  have hprev : slot s p ≠ some (w,true) := by
    intro hp
    have hm := Nat.find_min (show ∃ s, ∃ w, ∀ t ≥ s, slot t p = some (w,true) from h)
      (show s < n by omega)
    apply hm
    refine ⟨w, fun t ht => ?_⟩
    by_cases hts : t = s
    · simpa [hts] using hp
    · exact hw t (by omega)
  have hquiet : quietBelow p (s+1) := by
    intro t ht hlt
    cases ha : action t with
    | none => rfl
    | some wd =>
      obtain ⟨a,b⟩ := wd
      have hh := hw (t+1) (by omega)
      rw [slot_action ha, if_neg (show p ≠ stagePriority t by omega),
        if_neg (show ¬p < stagePriority t by omega)] at hh
      contradiction
  cases ha : action s with
  | none =>
    rw [slot_quiet ha] at hcur
    split at hcur
    · simp at hcur
    · exact (hprev hcur).elim
  | some wd =>
    obtain ⟨a,b⟩ := wd
    rw [slot_action ha] at hcur
    split at hcur
    · rename_i he
      have ha' : a = w := congrArg Prod.fst (Option.some.inj hcur)
      exact ⟨s,w,b,he.symm,by simpa [ha'] using ha,hquiet⟩
    · split at hcur
      · exact (hprev hcur).elim
      · contradiction

-- A total computation yields a permanent action. Its recorded output disagrees with
-- the final membership bit at the witness.
theorem independent (i j : ℕ) (hij : i ≠ j) :
    ¬ Nat.RecursiveIn {fun x => Part.some (answer j x)}
      (fun x => Part.some (answer i x)) := by
  intro h
  obtain ⟨a⟩ := OMA.Mo456572.PriorityCompiler.compileAux (answer j) h
  obtain ⟨c,hc⟩ := Nat.Partrec.Code.exists_code.mp
    ((Partrec₂.unpaired' (f := fun x l => a.run (x,l))).mpr a.partrec_run)
  let p := Nat.pair i (Nat.pair j (encode c))
  have hi : target p = i := by simp [p, target]
  have hj : oracle p = j := by simp [p, oracle]
  have hp : program p = c := by
    simp [p, program, ← Nat.Partrec.Code.ofNatCode_eq]
  have htot (x : ℕ) : ∃ l d, d ∈ c.eval
      (Nat.pair x (OMA.Mo456572.PriorityCompiler.prefixCode (answer (oracle p)) l)) := by
    obtain ⟨l,hl⟩ := (a.complete x (answer i x) (Part.mem_some _)).exists
    exact ⟨l, answer i x, by simpa [hc,Nat.unpaired,hj] using hl⟩
  obtain ⟨s,w,d,hsp,ha,hq⟩ := permanent_action (eventually_done p c hp htot)
  have hn : target (stagePriority s) ≠ oracle (stagePriority s) := by simpa [hsp,hi,hj] using hij
  have hq' : quietBelow (stagePriority s) (s+1) := by simpa [hsp] using hq
  have heq := codePrefix_eq s (oracle (stagePriority s)) (stageLength s)
    (stable_action_prefix ha hq' hn)
  have hr := (action_spec.mp ha).2
  rw [run, heq, hsp, hp, hj] at hr
  have hd := Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hr)
  have hmem : d ∈ a.run (w, OMA.Mo456572.PriorityCompiler.prefixCode (answer j) (stageLength s)) := by
    simpa [hc,Nat.unpaired] using hd
  have hdi : d = answer i w := (Part.mem_some_iff.mp (a.sound _ _ _ hmem))
  classical
  by_cases hd1 : d = 1
  · have hm : ¬ marked i w := by
      intro hm
      obtain ⟨t,b,ht,_,hb⟩ := (marked_action _ _).mp hm
      have hst := action_unique ha ht
      subst t
      rw [ha] at ht
      simp [hd1] at ht
      exact hb ht.symm
    simp [answer, hm, hd1] at hdi
  · have hm : marked i w := (marked_action _ _).mpr ⟨s,d,ha,by rw [hsp,hi],hd1⟩
    exact hd1 (by simpa [answer, hm] using hdi)

end OMA.Mo456572.Priority

open OMA.Mo456572.Priority

theorem OMA.P_mo_456572.leaf1 : OMA.R_mo_456572_R1.H1 := by
  exact ⟨marked, marked_re, independent⟩


-- Credit: @bigdegenenergy

open OMA.R_mo_456572_R1 (Marking)
open OMA.Mo456572.Orbit (Symmetry Cover)
open OMA.Mo456572.Adequacy (Rel env EffectiveCover)

open OMA.S_mo_456572 OMA.Mo456572.Orbit

namespace OMA.Mo456572.Matching

structure Model (A : Presentation) where
  mate : ℕ → ℕ
  color : ℕ → Bool
  inv : Function.Involutive mate
  flip : ∀ x, mate x ≠ x → color (mate x) = !color x
  symm : ∀ p : ℕ ≃ ℕ, p 0 = 0 → (∀ x, color (p x) = color x) →
    (∀ x, mate (p x) = p (mate x)) → ∃ s : Symmetry A, s.perm = p

private theorem inv_ne_fixed {m : ℕ → ℕ} (hm : Function.Involutive m) {a x : ℕ}
    (ha : m a = a) (hx : x ≠ a) : m x ≠ a := by
  intro h
  exact hx (by rw [← hm x, h, ha])

private theorem swap_fixed {A : Presentation} (M : Model A) {x y : ℕ}
    (hxc : M.mate x = x) (hyc : M.mate y = y) (hc : M.color x = M.color y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ s : Symmetry A, s.perm = Equiv.swap x y := by
  let p := Equiv.swap x y
  have hzero : p 0 = 0 := Equiv.swap_apply_of_ne_of_ne hx0.symm hy0.symm
  have hcolor (a : ℕ) : M.color (p a) = M.color a := by
    simp only [p, Equiv.swap_apply_def]
    split_ifs with h h' <;> simp_all
  have hmate (a : ℕ) : M.mate (p a) = p (M.mate a) := by
    by_cases hx : a = x
    · subst a
      simp [p, hxc, hyc]
    by_cases hy : a = y
    · subst a
      simp [p, hxc, hyc]
    · rw [show p a = a from Equiv.swap_apply_of_ne_of_ne hx hy]
      exact (Equiv.swap_apply_of_ne_of_ne (inv_ne_fixed M.inv hxc hx)
        (inv_ne_fixed M.inv hyc hy)).symm
  exact M.symm p hzero hcolor hmate

private theorem swap_edges {A : Presentation} (M : Model A) {x y : ℕ}
    (hxc : M.mate x ≠ x) (hyc : M.mate y ≠ y)
    (hxy : x ≠ y) (hxy' : M.mate x ≠ y)
    (hc : M.color x = M.color y)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) (hx0' : M.mate x ≠ 0) (hy0' : M.mate y ≠ 0) :
    ∃ s : Symmetry A, s.perm = (Equiv.swap x y).trans (Equiv.swap (M.mate x) (M.mate y)) := by
  let p := (Equiv.swap x y).trans (Equiv.swap (M.mate x) (M.mate y))
  have hneq : M.mate x ≠ M.mate y := fun h => hxy (M.inv.injective h)
  have hmyx : M.mate y ≠ x := fun h => hxy' (by rw [← h, M.inv y])
  have hpx : p x = y := by
    simp [p, Equiv.swap_apply_of_ne_of_ne hxy'.symm hyc.symm]
  have hpy : p y = x := by
    simp [p, Equiv.swap_apply_of_ne_of_ne hxc.symm hmyx.symm]
  have hpmx : p (M.mate x) = M.mate y := by
    simp [p, Equiv.swap_apply_of_ne_of_ne hxc hxy']
  have hpmy : p (M.mate y) = M.mate x := by
    simp [p, Equiv.swap_apply_of_ne_of_ne hmyx hyc]
  have fixed (z : ℕ) (h₁ : z ≠ x) (h₂ : z ≠ y)
      (h₃ : z ≠ M.mate x) (h₄ : z ≠ M.mate y) : p z = z := by
    simp [p, Equiv.swap_apply_of_ne_of_ne h₁ h₂, Equiv.swap_apply_of_ne_of_ne h₃ h₄]
  have hzero : p 0 = 0 := fixed 0 hx0.symm hy0.symm hx0'.symm hy0'.symm
  have hcolor (z : ℕ) : M.color (p z) = M.color z := by
    by_cases h₁ : z = x
    · simpa [h₁, hpx] using hc.symm
    by_cases h₂ : z = y
    · simpa [h₂, hpy] using hc
    by_cases h₃ : z = M.mate x
    · simpa [h₃, hpmx, M.flip x hxc, M.flip y hyc] using congrArg Bool.not hc.symm
    by_cases h₄ : z = M.mate y
    · simpa [h₄, hpmy, M.flip x hxc, M.flip y hyc] using congrArg Bool.not hc
    · rw [fixed _ h₁ h₂ h₃ h₄]
  have hmate (z : ℕ) : M.mate (p z) = p (M.mate z) := by
    by_cases h₁ : z = x
    · simp [h₁, hpx, hpmx]
    by_cases h₂ : z = y
    · simp [h₂, hpy, hpmy]
    by_cases h₃ : z = M.mate x
    · simp [h₃, hpmx, hpx, M.inv x, M.inv y]
    by_cases h₄ : z = M.mate y
    · simp [h₄, hpmy, hpy, M.inv x, M.inv y]
    · rw [fixed _ h₁ h₂ h₃ h₄]
      exact (fixed _ (fun h => h₃ (by rw [← h, M.inv z]))
        (fun h => h₄ (by rw [← h, M.inv z]))
        (fun h => h₁ (M.inv.injective h)) (fun h => h₂ (M.inv.injective h))).symm
  exact M.symm p hzero hcolor hmate

def Touches {A : Presentation} (M : Model A) (v : List ℕ) (x : ℕ) : Prop :=
  x ∈ 0 :: v ∨ M.mate x ∈ 0 :: v

def sameKind {A : Presentation} (M : Model A) (x y : ℕ) : Prop :=
  (M.mate x = x ↔ M.mate y = y) ∧ M.color x = M.color y

theorem cover_of_reps {A : Presentation} (M : Model A) (v l : List ℕ)
    (h₁ : ∀ x, Touches M v x → x ∈ l)
    (h₂ : ∀ x, ¬ Touches M v x → ∃ y ∈ l, ¬ Touches M v y ∧ sameKind M x y) :
    Cover A v l := by
  intro x
  obtain ⟨ident, hi⟩ := M.symm (Equiv.refl _) rfl (fun _ => rfl) (fun _ => rfl)
  by_cases hx : Touches M v x
  · exact ⟨x, h₁ x hx, ident, fun _ _ => by rw [hi]; rfl, by rw [hi]; rfl⟩
  obtain ⟨y, hy, hy', hk, hc⟩ := h₂ x hx
  by_cases hxy : x = y
  · exact ⟨y, hy, ident, fun _ _ => by rw [hi]; rfl, by simpa [hi] using hxy⟩
  have hx0 : x ≠ 0 := fun h => hx (.inl (by simp [h]))
  have hy0 : y ≠ 0 := fun h => hy' (.inl (by simp [h]))
  have hmx0 : M.mate x ≠ 0 := fun h => hx (.inr (by simp [h]))
  have hmy0 : M.mate y ≠ 0 := fun h => hy' (.inr (by simp [h]))
  by_cases hfix : M.mate x = x
  · obtain ⟨s, hs⟩ := swap_fixed M hfix (hk.mp hfix) hc hx0 hy0
    refine ⟨y, hy, s, fun a ha => ?_, by rw [hs, Equiv.swap_apply_left]⟩
    rw [hs, Equiv.swap_apply_of_ne_of_ne]
    · exact fun h => hx (.inl (List.mem_cons_of_mem _ (h ▸ ha)))
    · exact fun h => hy' (.inl (List.mem_cons_of_mem _ (h ▸ ha)))
  · have hyfix : M.mate y ≠ y := fun h => hfix (hk.mpr h)
    have hmy : M.mate x ≠ y := by
      intro h
      have hh := M.flip x hfix
      rw [h, hc] at hh
      exact (Bool.not_eq_self _).mp hh.symm
    obtain ⟨s, hs⟩ := swap_edges M hfix hyfix hxy hmy hc hx0 hy0 hmx0 hmy0
    refine ⟨y, hy, s, fun a ha => ?_, ?_⟩
    · have hax : a ≠ x := fun h => hx (.inl (List.mem_cons_of_mem _ (h ▸ ha)))
      have hay : a ≠ y := fun h => hy' (.inl (List.mem_cons_of_mem _ (h ▸ ha)))
      have hamx : a ≠ M.mate x := fun h => hx (.inr (List.mem_cons_of_mem _ (h ▸ ha)))
      have hamy : a ≠ M.mate y := fun h => hy' (.inr (List.mem_cons_of_mem _ (h ▸ ha)))
      rw [hs, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hax hay,
        Equiv.swap_apply_of_ne_of_ne hamx hamy]
    · rw [hs, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hmy.symm hyfix.symm]

end OMA.Mo456572.Matching
open OMA.R_mo_456572_R1 OMA.Mo456572.Orbit OMA.Mo456572.Matching

namespace OMA.Mo456572.MarkedModel

private def Edge (m : Marking) (x y : ℕ) : Prop := m.edge x y = true

private theorem edge_spec (m : Marking) (x y : ℕ) :
    Edge m x y ↔ x = 2 * (y / 2).unpair.1 ∧ y % 2 = 1 ∧
      m.hit (y / 2).unpair.1 (y / 2).unpair.2 = true := by
  simp [Edge, Marking.edge, and_assoc]

private theorem out_even {m : Marking} {x y : ℕ} (h : Edge m x y) : x % 2 = 0 := by
  rw [(edge_spec _ _ _).mp h |>.1]
  omega

private theorem in_odd {m : Marking} {x y : ℕ} (h : Edge m x y) : y % 2 = 1 :=
  (edge_spec _ _ _).mp h |>.2.1

private theorem out_unique {m : Marking} {x y z : ℕ} (hy : Edge m x y) (hz : Edge m x z) :
    y = z := by
  obtain ⟨hxy, hy, hhy⟩ := (edge_spec m x y).mp hy
  obtain ⟨hxz, hz, hhz⟩ := (edge_spec m x z).mp hz
  have h₁ : (y / 2).unpair.1 = (z / 2).unpair.1 := by omega
  have h₂ : (y / 2).unpair.2 = (z / 2).unpair.2 :=
    m.unique_hit _ _ _ hhy (h₁.symm ▸ hhz)
  have hh : Nat.unpair (y / 2) = Nat.unpair (z / 2) := Prod.ext h₁ h₂
  have hh' := congrArg (Function.uncurry Nat.pair) hh
  simp [Function.uncurry, Nat.pair_unpair] at hh'
  omega

private theorem in_unique {m : Marking} {x y z : ℕ} (hx : Edge m x z) (hy : Edge m y z) :
    x = y := ((edge_spec _ _ _).mp hx).1.trans ((edge_spec _ _ _).mp hy).1.symm

def Neighbor (m : Marking) (x y : ℕ) : Prop := Edge m x y ∨ Edge m y x

private theorem neighbor_unique {m : Marking} {x y z : ℕ}
    (hy : Neighbor m x y) (hz : Neighbor m x z) : y = z := by
  rcases hy with hy | hy <;> rcases hz with hz | hz
  · exact out_unique hy hz
  · have hy' := out_even hy
    have hz' := in_odd hz
    omega
  · have hy' := in_odd hy
    have hz' := out_even hz
    omega
  · exact in_unique hy hz

private theorem neighbor_ne {m : Marking} {x y : ℕ} (h : Neighbor m x y) : x ≠ y := by
  rintro rfl
  have h' := h.elim id id
  have ho := out_even h'
  have hi := in_odd h'
  omega

noncomputable def mate (m : Marking) (x : ℕ) : ℕ :=
  open Classical in
  if h : ∃ y, Neighbor m x y then Classical.choose h else x

private theorem mate_of_edge {m : Marking} {x y : ℕ} (h : Neighbor m x y) :
    mate m x = y := by
  classical
  have ex : ∃ y, Neighbor m x y := ⟨y, h⟩
  exact (dif_pos ex).trans (neighbor_unique (Classical.choose_spec ex) h)

private theorem mate_neighbor {m : Marking} {x : ℕ} (h : mate m x ≠ x) :
    Neighbor m x (mate m x) := by
  classical
  by_cases ex : ∃ y, Neighbor m x y
  · rw [mate, dif_pos ex]
    exact Classical.choose_spec ex
  · exact False.elim (h (by simp [mate, ex]))

private theorem mate_inv (m : Marking) : Function.Involutive (mate m) := by
  intro x
  by_cases h : mate m x = x
  · simp [h]
  · exact mate_of_edge ((mate_neighbor h).elim Or.inr Or.inl)

noncomputable def color (m : Marking) (x : ℕ) : Bool :=
  open Classical in decide (∃ y, Edge m x y)

private theorem color_iff (m : Marking) (x : ℕ) :
    color m x = true ↔ ∃ y, Edge m x y := by
  simp [color]

private theorem color_flip (m : Marking) (x : ℕ) (h : mate m x ≠ x) :
    color m (mate m x) = !color m x := by
  have key : ∀ {x y}, Edge m x y → color m x = true ∧ color m y = false := by
    intro x y he
    refine ⟨(color_iff _ _).mpr ⟨y, he⟩, Bool.eq_false_iff.mpr ?_⟩
    intro hc
    obtain ⟨z, hz⟩ := (color_iff _ _).mp hc
    have h₁ := in_odd he
    have h₂ := out_even hz
    omega
  rcases mate_neighbor h with h | h
  · obtain ⟨h₁, h₂⟩ := key h
    simp [h₁, h₂]
  · obtain ⟨h₁, h₂⟩ := key h
    simp [h₁, h₂]

private theorem edge_iff (m : Marking) (x y : ℕ) :
    Edge m x y ↔ color m x = true ∧ mate m x = y := by
  constructor
  · intro h
    exact ⟨(color_iff _ _).mpr ⟨y, h⟩, mate_of_edge (.inl h)⟩
  · rintro ⟨h, he⟩
    obtain ⟨z, hz⟩ := (color_iff _ _).mp h
    rwa [← he, mate_of_edge (.inl hz)]

noncomputable def model (m : Marking) : Model m.presentation where
  mate := mate m
  color := color m
  inv := mate_inv m
  flip := color_flip m
  symm := by
    intro p hp hc hm
    refine ⟨⟨p, hp, fun _ _ => hp.symm, ?_⟩, rfl⟩
    intro r v
    have map_getD (i : ℕ) : (v.map p).getD i 0 = p (v.getD i 0) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases v[i]? with
      | none => simpa using hp.symm
      | some n => rfl
    change m.edge ((v.map p).getD 0 0) ((v.map p).getD 1 0) = m.edge (v.getD 0 0) (v.getD 1 0)
    rw [map_getD, map_getD]
    apply Bool.eq_iff_iff.mpr
    change Edge m (p (v.getD 0 0)) (p (v.getD 1 0)) ↔ Edge m (v.getD 0 0) (v.getD 1 0)
    simp [edge_iff, hc, hm]

end OMA.Mo456572.MarkedModel
open OMA.S_mo_456572 OMA.R_mo_456572_R1
open OMA.Mo456572.Orbit OMA.Mo456572.Adequacy OMA.Mo456572.Matching OMA.Mo456572.MarkedModel
open Encodable

namespace OMA.Mo456572.MarkedCover

private theorem fromComp {f g : ℕ → ℕ} (hg : Computable g) : Rel f g :=
  RecursiveIn.iff_nat.mp hg.partrec.recursiveIn

private theorem prim {f g : ℕ → ℕ} (hg : Primrec g) : Rel f g := fromComp hg.to_comp

private theorem comp {f g h : ℕ → ℕ} (hg : Rel f g) (hh : Rel f h) :
    Rel f (g ∘ h) := (hg.comp hh).of_eq fun _ => by simp

private theorem paired {f g h : ℕ → ℕ} (hg : Rel f g) (hh : Rel f h) :
    Rel f (fun n => Nat.pair (g n) (h n)) := (hg.pair hh).of_eq fun _ => by
  rw [Part.map_eq_map, Part.map_some, show Part.some (Nat.pair _) = pure (Nat.pair _) from rfl,
    pure_seq, Part.map_eq_map, Part.map_some]

private theorem comp₂ {f g h : ℕ → ℕ} {k : ℕ → ℕ → ℕ} (hk : Primrec₂ k)
    (hg : Rel f g) (hh : Rel f h) : Rel f (fun n => k (g n) (h n)) :=
  (comp (prim (Primrec₂.unpaired.mpr hk)) (paired hg hh)).of_eq
    fun n => by simp [Nat.unpaired]

private theorem recur {f g h : ℕ → ℕ} (hg : Rel f g) (hh : Rel f h) :
    Rel f (fun p => p.unpair.2.rec (g p.unpair.1) fun y z => h (Nat.pair p.unpair.1 (Nat.pair y z))) := by
  apply (Nat.RecursiveIn.prec hg hh).of_eq
  intro p
  dsimp only
  generalize p.unpair = q
  rcases q with ⟨a, k⟩
  dsimp only
  let G (n : ℕ) : Part ℕ := Nat.rec (motive := fun _ => Part ℕ) (Part.some (g a))
    (fun y (ih : Part ℕ) => ih.bind fun z => Part.some (h (Nat.pair a (Nat.pair y z)))) n
  change G k = _
  induction k with
  | zero => rfl
  | succ k ih =>
    change (G k).bind _ = _
    rw [ih, Part.bind_some]


private theorem least {f g : ℕ → ℕ} (hg : Rel f g)
    (hex : ∀ n, ∃ k, g (Nat.pair n k) = 0) :
    Rel f (fun n => open Classical in Nat.find (hex n)) := by
  classical
  refine (Nat.RecursiveIn.rfind hg).of_eq_tot ?_
  intro n
  apply Nat.mem_rfind.mpr
  constructor
  · simpa using Nat.find_spec (hex n)
  · intro k hk
    have h := Nat.find_min (hex n) hk
    simpa using h

private theorem leftPrim : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
private theorem rightPrim : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair

private def flag (b : Bool) : ℕ := if b then 1 else 0

private theorem flagPrim : Primrec flag := Primrec.dom_bool _

private def combine (a b : ℕ) : ℕ := if a = 1 ∧ b = 1 then 1 else 0

private theorem combinePrim : Primrec₂ combine :=
  Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).and
    (Primrec.eq.comp Primrec.snd (Primrec.const 1))) (Primrec.const 1) (Primrec.const 0)

private def alt (a b : ℕ) : ℕ := if a = 1 ∨ b = 1 then 1 else 0

private theorem altPrim : Primrec₂ alt :=
  Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).or
    (Primrec.eq.comp Primrec.snd (Primrec.const 1))) (Primrec.const 1) (Primrec.const 0)

private def invert (a : ℕ) : ℕ := if a = 1 then 0 else 1

private theorem invertPrim : Primrec invert :=
  Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 1)) (Primrec.const 0) (Primrec.const 1)

private def boundAll (g : ℕ → ℕ) (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => combine (g (Nat.pair x k)) (boundAll g x k)

private theorem all_spec (g : ℕ → ℕ) (x k : ℕ) :
    boundAll g x k = 1 ↔ ∀ j < k, g (Nat.pair x j) = 1 := by
  induction k with
  | zero => simp [boundAll]
  | succ k ih =>
    simp only [boundAll, combine, ite_eq_left_iff, Nat.zero_ne_one, imp_false, Decidable.not_not, ih]
    constructor
    · rintro ⟨hk, ha⟩ j hj
      obtain hj | rfl : j < k ∨ j = k := by omega
      · exact ha _ hj
      · exact hk
    · intro h
      exact ⟨h _ (Nat.lt_succ_self _), fun j hj => h _ (by omega)⟩

private theorem boundAllRel {f g : ℕ → ℕ} (hg : Rel f g) :
    Rel f (fun n => boundAll g n.unpair.1 n.unpair.2) := by
  let step := fun n : ℕ => combine (g (Nat.pair n.unpair.1 n.unpair.2.unpair.1)) n.unpair.2.unpair.2
  have hs : Rel f step := comp₂ combinePrim (comp hg (prim (Primrec₂.natPair.comp leftPrim
    (leftPrim.comp rightPrim)))) (prim (rightPrim.comp rightPrim))
  apply (recur (prim (Primrec.const 1)) hs).of_eq
  intro n
  dsimp only
  generalize n.unpair = p
  rcases p with ⟨x, k⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    change Part.some (step (Nat.pair x (Nat.pair k _))) = _
    have he := Part.mem_some_iff.mp (ih ▸ Part.mem_some _)
    simp only [step, Nat.unpair_pair, boundAll]
    simp only [step, Nat.unpair_pair] at he
    rw [he]

private def boundAny (g : ℕ → ℕ) (x k : ℕ) : ℕ :=
  invert (boundAll (invert ∘ g) x k)

private theorem any_spec (g : ℕ → ℕ) (x k : ℕ) :
    boundAny g x k = 1 ↔ ∃ j < k, g (Nat.pair x j) = 1 := by
  classical
  simp [boundAny, invert, all_spec, Function.comp_def]

private theorem boundAnyRel {f g : ℕ → ℕ} (hg : Rel f g) :
    Rel f (fun n => boundAny g n.unpair.1 n.unpair.2) :=
  comp (prim invertPrim) (boundAllRel (comp (prim invertPrim) hg))

private noncomputable def hasNb (m : Marking) (x : ℕ) : ℕ :=
  if x % 2 = 0 then if m.answer (x / 2) = 1 then 1 else 0
  else flag (m.hit (x / 2).unpair.1 (x / 2).unpair.2)

private theorem hasNbRel (m : Marking) : Rel m.answer (hasNb m) := by
  have divPrim := Primrec.nat_div.comp Primrec.id (Primrec.const 2)
  have hitComp := m.computable_hit.comp (leftPrim.comp divPrim).to_comp (rightPrim.comp divPrim).to_comp
  have flagComp := flagPrim.to_comp.comp hitComp
  have relAnswer : Rel m.answer m.answer :=
    .oracle _ (Set.mem_singleton _)
  let op := fun n : ℕ => if n.unpair.1 % 2 = 0 then
      (if n.unpair.2.unpair.1 = 1 then 1 else 0) else n.unpair.2.unpair.2
  have opPrim : Primrec op :=
    Primrec.ite (Primrec.eq.comp
      (Primrec.nat_mod.comp leftPrim (Primrec.const 2)) (Primrec.const 0))
      (Primrec.ite (Primrec.eq.comp (leftPrim.comp rightPrim) (Primrec.const 1))
        (Primrec.const 1) (Primrec.const 0))
      (rightPrim.comp rightPrim)
  exact (comp (prim opPrim) (paired (prim Primrec.id)
    (paired (comp relAnswer (prim divPrim)) (fromComp flagComp)))).of_eq
    fun n => by simp [op, hasNb]

private theorem nonempty_spec (m : Marking) (x : ℕ) :
    hasNb m x = 1 ↔ ∃ y, Neighbor m x y := by
  classical
  by_cases h : x % 2 = 0
  · have hdiv : x = 2 * (x / 2) := by omega
    constructor
    · intro hx
      have hs : ∃ s, m.hit (x / 2) s = true := by
        simpa [hasNb, h, Marking.answer] using hx
      obtain ⟨s, hs⟩ := hs
      refine ⟨2 * Nat.pair (x / 2) s + 1, Or.inl ((edge_spec _ _ _).mpr ?_)⟩
      have hd : (2 * Nat.pair (x / 2) s + 1) / 2 = Nat.pair (x / 2) s := by omega
      have hm : (2 * Nat.pair (x / 2) s + 1) % 2 = 1 := by omega
      rw [hd, Nat.unpair_pair]
      exact ⟨hdiv, hm, hs⟩
    · rintro ⟨y, hy | hy⟩
      · obtain ⟨hxy, _, hhit⟩ := (edge_spec _ _ _).mp hy
        have hx : x / 2 = (y / 2).unpair.1 := by omega
        have hs : ∃ s, m.hit (x / 2) s = true := ⟨_, by simpa [hx] using hhit⟩
        simp [hasNb, h, Marking.answer, hs]
      · have k := in_odd hy
        omega
  · have hodd : x % 2 = 1 := by omega
    constructor
    · intro hx
      have hh : m.hit (x / 2).unpair.1 (x / 2).unpair.2 = true := by simpa [hasNb, h, flag] using hx
      exact ⟨2 * (x / 2).unpair.1, .inr ((edge_spec _ _ _).mpr ⟨rfl, hodd, hh⟩)⟩
    · rintro ⟨y, hy | hy⟩
      · exact (h (out_even hy)).elim
      · simp [hasNb, h, flag, ((edge_spec _ _ _).mp hy).2.2]

private noncomputable def nbSearch (m : Marking) (p : ℕ) : ℕ :=
  if p.unpair.2 = 0 then hasNb m p.unpair.1
  else invert (flag (m.edge p.unpair.1 p.unpair.2.pred || m.edge p.unpair.2.pred p.unpair.1))

private theorem nbSearchRel (m : Marking) : Rel m.answer (nbSearch m) := by
  let lookup := fun p : ℕ => flag (m.edge p.unpair.1 p.unpair.2.pred || m.edge p.unpair.2.pred p.unpair.1)
  have he : Computable₂ m.edge := by
    have z := Primrec.nat_div.comp (Primrec.snd : Primrec fun p : ℕ × ℕ => p.2) (Primrec.const 2)
    have n := leftPrim.comp z
    have s := rightPrim.comp z
    have hx := Primrec.beq.comp Primrec.fst (Primrec.nat_double.comp n)
    have hy := Primrec.beq.comp
      (Primrec.nat_mod.comp (Primrec.snd : Primrec fun p : ℕ × ℕ => p.2) (Primrec.const 2))
      (Primrec.const 1)
    exact Primrec.and.to_comp.comp (Primrec.and.comp hx hy).to_comp
      (m.computable_hit.comp n.to_comp s.to_comp)
  have hl : Computable lookup :=
    flagPrim.to_comp.comp (Primrec.or.to_comp.comp
      (he.comp leftPrim.to_comp (Primrec.pred.comp rightPrim).to_comp)
      (he.comp (Primrec.pred.comp rightPrim).to_comp leftPrim.to_comp))
  let chooseSide : ℕ → ℕ := fun p => if p.unpair.1 = 0 then p.unpair.2.unpair.1 else p.unpair.2.unpair.2
  have hchoose : Primrec chooseSide :=
    Primrec.ite (Primrec.eq.comp leftPrim (Primrec.const 0))
      (leftPrim.comp rightPrim) (rightPrim.comp rightPrim)
  exact (comp (prim hchoose) (paired (prim rightPrim) (paired
    (comp (hasNbRel m) (prim leftPrim)) (comp (prim invertPrim) (fromComp hl))))).of_eq
    fun n => by simp [nbSearch, chooseSide, lookup]

private theorem nbSearch_spec (m : Marking) (x k : ℕ) :
    nbSearch m (Nat.pair x k) = 0 ↔
      (k = 0 ∧ ¬∃ y, Neighbor m x y) ∨ (k ≠ 0 ∧ Neighbor m x k.pred) := by
  have hb : hasNb m x = 0 ∨ hasNb m x = 1 := by
    unfold hasNb flag
    split_ifs <;> simp
  cases k with
  | zero =>
    simp only [nbSearch, Nat.unpair_pair, ite_true, true_and, ne_eq, not_true_eq_false,
      false_and, or_false, ← nonempty_spec]
    rcases hb with h | h <;> simp [h]
  | succ k =>
    cases h₁ : m.edge x k <;> cases h₂ : m.edge k x <;>
      simp [nbSearch, Nat.unpair_pair, invert, flag, Neighbor, Edge, h₁, h₂]

private theorem computedMate (m : Marking) : Rel m.answer (mate m) := by
  classical
  have hex (x : ℕ) : ∃ k, nbSearch m (Nat.pair x k) = 0 := by
    by_cases h : ∃ y, Neighbor m x y
    · obtain ⟨y, hy⟩ := h
      exact ⟨y + 1, (nbSearch_spec _ _ _).mpr (Or.inr ⟨by omega, hy⟩)⟩
    · exact ⟨0, (nbSearch_spec _ _ _).mpr (Or.inl ⟨rfl, h⟩)⟩
  let finish := fun (x n : ℕ) => if n = 0 then x else n.pred
  have hfinish : Primrec₂ finish := Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    Primrec.fst (Primrec.pred.comp Primrec.snd)
  refine (comp₂ hfinish (prim Primrec.id) (least (nbSearchRel m) hex)).of_eq fun x => ?_
  obtain ⟨hzero, hnone⟩ | ⟨hnz, hn⟩ := (nbSearch_spec _ _ _).mp (Nat.find_spec (hex x))
  · simp [finish, hzero, mate, hnone]
  · simp [finish, hnz, mate_of_edge hn]

end OMA.Mo456572.MarkedCover
open OMA.S_mo_456572 OMA.R_mo_456572_R1
open OMA.Mo456572.Orbit OMA.Mo456572.Adequacy OMA.Mo456572.Matching OMA.Mo456572.MarkedModel
open Encodable

namespace OMA.Mo456572.MarkedCover

private noncomputable def kind (m : Marking) (x : ℕ) : ℕ :=
  if mate m x = x then 0 else if x % 2 = 0 then 1 else 2

private theorem kindRel (m : Marking) : Rel m.answer (kind m) := by
  let getKind := fun x y : ℕ => if x = y then 0 else if x % 2 = 0 then 1 else 2
  have h : Primrec₂ getKind := Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd)
    (Primrec.const 0)
    (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.fst (Primrec.const 2))
      (Primrec.const 0)) (Primrec.const 1) (Primrec.const 2))
  exact (comp₂ h (prim Primrec.id) (computedMate m)).of_eq fun x => by simp [kind, getKind, eq_comm]

private theorem sameKind_of_kind (m : Marking) (x y : ℕ) (h : kind m x = kind m y) :
    sameKind (model m) x y := by
  change (mate m x = x ↔ mate m y = y) ∧ color m x = color m y
  have facts (a : ℕ) : (mate m a = a ↔ kind m a = 0) ∧
      (color m a = true ↔ kind m a = 1) := by
    constructor
    · unfold kind
      split_ifs <;> simp_all
    · rw [color_iff]
      constructor
      · rintro ⟨b, hb⟩
        have h₁ : mate m a ≠ a := by
          rw [mate_of_edge (.inl hb)]
          exact (neighbor_ne (.inl hb)).symm
        simp [kind, h₁, out_even hb]
      · intro hb
        have hneq : mate m a ≠ a := by
          intro h
          simp [kind, h] at hb
        have hev : a % 2 = 0 := by
          by_contra h
          simp [kind, hneq, h] at hb
        rcases mate_neighbor hneq with h | h
        · exact ⟨_, h⟩
        · have ho := in_odd h
          omega
  refine ⟨(facts x).1.trans (h ▸ (facts y).1.symm), ?_⟩
  apply Bool.eq_iff_iff.mpr
  exact (facts x).2.trans (h ▸ (facts y).2.symm)

private def supportEnv (n : ℕ) := 0 :: env n

private theorem supportPrim : Primrec supportEnv :=
  Primrec.list_cons.comp (Primrec.const 0)
    (Primrec.option_getD.comp Primrec.decode (Primrec.const []))

private noncomputable def outside (m : Marking) (p : ℕ) : ℕ :=
  if p.unpair.2 ∈ supportEnv p.unpair.1 ∨ mate m p.unpair.2 ∈ supportEnv p.unpair.1 then 0 else 1

private theorem outsideRel (m : Marking) : Rel m.answer (outside m) := by
  let check := fun a b : ℕ =>
    flag ((supportEnv a.unpair.1).contains a.unpair.2 || (supportEnv a.unpair.1).contains b)
  have contained : Primrec₂ fun (L : List ℕ) x => L.contains x := by
    apply ((Primrec.nat_lt.comp (Primrec.list_idxOf.comp Primrec.snd Primrec.fst)
      (Primrec.list_length.comp Primrec.fst)).decide).of_eq
    intro p
    apply Bool.eq_iff_iff.mpr
    simp [List.idxOf_lt_length_iff]
  have hcheck : Primrec₂ check :=
    flagPrim.comp (Primrec.or.comp (contained.comp
      (supportPrim.comp (leftPrim.comp Primrec.fst)) (rightPrim.comp Primrec.fst))
      (contained.comp (supportPrim.comp (leftPrim.comp Primrec.fst)) Primrec.snd))
  refine (comp (prim invertPrim) (comp₂ hcheck (prim Primrec.id)
    (comp (computedMate m) (prim rightPrim)))).of_eq fun n => ?_
  by_cases h₁ : n.unpair.2 ∈ supportEnv n.unpair.1 <;>
    by_cases h₂ : mate m n.unpair.2 ∈ supportEnv n.unpair.1 <;>
      simp [check, invert, flag, outside, h₁, h₂]


private theorem outside_spec (m : Marking) (n a : ℕ) :
    outside m (Nat.pair n a) = 1 ↔ ¬ Touches (model m) (env n) a := by
  simp [outside, Touches, model, supportEnv]

private noncomputable def closureCheck (m : Marking) (k n : ℕ) : ℕ :=
  boundAll (fun p => let a := (supportEnv p.unpair.1.unpair.2).getD p.unpair.2 0
    if max a (mate m a) < p.unpair.1.unpair.1 then 1 else 0)
    (Nat.pair k n) (supportEnv n).length

private theorem closureRel (m : Marking) : Rel m.answer (fun p => closureCheck m p.unpair.1 p.unpair.2) := by
  let get := fun p : ℕ => (supportEnv p.unpair.1.unpair.2).getD p.unpair.2 0
  have hget : Primrec get := (Primrec.list_getD 0).comp
    (supportPrim.comp (rightPrim.comp leftPrim)) rightPrim
  have hm := comp₂ Primrec.nat_max (prim hget) (comp (computedMate m) (prim hget))
  let op := fun a b : ℕ => if a < b then 1 else 0
  have hop : Primrec₂ op := Primrec.ite (Primrec.nat_lt.comp Primrec.fst Primrec.snd)
    (Primrec.const 1) (Primrec.const 0)
  have htest := comp₂ hop hm (prim (leftPrim.comp leftPrim))
  have harg : Primrec fun p : ℕ => Nat.pair p (supportEnv p.unpair.2).length :=
    Primrec₂.natPair.comp Primrec.id (Primrec.list_length.comp (supportPrim.comp rightPrim))
  exact (comp (boundAllRel htest) (prim harg)).of_eq fun p => by simp [op, get, closureCheck]

private theorem closure_spec (m : Marking) (k n : ℕ) :
    closureCheck m k n = 1 ↔ ∀ a ∈ supportEnv n, max a (mate m a) < k := by
  simp only [closureCheck, all_spec, Nat.unpair_pair, ite_eq_left_iff, Nat.zero_ne_one,
    imp_false, Decidable.not_not]
  constructor
  · intro h a ha
    obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp ha
    simpa only [List.getD_eq_getElem (supportEnv n) 0 hj, hj'] using h j hj
  · intro h j hj
    rw [List.getD_eq_getElem (supportEnv n) 0 hj]
    exact h _ (List.getElem_mem hj)

private noncomputable def spareCheck (m : Marking) (k n t : ℕ) : ℕ :=
  boundAny (fun q =>
    combine (outside m (Nat.pair q.unpair.1.unpair.1 q.unpair.2))
      (if kind m q.unpair.2 = q.unpair.1.unpair.2 then 1 else 0))
    (Nat.pair n t) k

private theorem spareRel (m : Marking) :
    Rel m.answer (fun p => spareCheck m p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2) := by
  have ho := comp (outsideRel m) (prim (Primrec₂.natPair.comp (leftPrim.comp leftPrim) rightPrim))
  have hk := comp (kindRel m) (prim rightPrim)
  let op := fun a b : ℕ => if a = b then 1 else 0
  have hop : Primrec₂ op := Primrec.ite (Primrec.eq.comp Primrec.fst Primrec.snd)
    (Primrec.const 1) (Primrec.const 0)
  have hij := comp₂ hop hk (prim (rightPrim.comp leftPrim))
  have htest := comp₂ combinePrim ho hij
  have harg : Primrec fun p : ℕ => Nat.pair p.unpair.2 p.unpair.1 :=
    Primrec₂.natPair.comp rightPrim leftPrim
  exact (comp (boundAnyRel htest) (prim harg)).of_eq fun p => by simp [op, spareCheck, Nat.pair_unpair]

private theorem spare_spec (m : Marking) (k n t : ℕ) :
    spareCheck m k n t = 1 ↔ ∃ a < k, (¬ Touches (model m) (env n) a) ∧ kind m a = t := by
  simp [spareCheck, any_spec, combine, outside_spec, ite_eq_left_iff]

private noncomputable def allSpares (m : Marking) (types : List ℕ) (k n : ℕ) : ℕ :=
  boundAll (fun p => spareCheck m p.unpair.1.unpair.1 p.unpair.1.unpair.2
    (types.getD p.unpair.2 0)) (Nat.pair k n) types.length

private theorem allSparesRel (m : Marking) (types : List ℕ) :
    Rel m.answer (fun p => allSpares m types p.unpair.1 p.unpair.2) := by
  have ht : Primrec fun p : ℕ => types.getD p.unpair.2 0 :=
    (Primrec.list_getD 0).comp (Primrec.const types) rightPrim
  have hp : Primrec fun p : ℕ => Nat.pair p.unpair.1.unpair.1
    (Nat.pair p.unpair.1.unpair.2 (types.getD p.unpair.2 0)) :=
    Primrec₂.natPair.comp (leftPrim.comp leftPrim)
      (Primrec₂.natPair.comp (rightPrim.comp leftPrim) ht)
  exact (comp (boundAllRel (comp (spareRel m) (prim hp)))
    (prim (Primrec₂.natPair.comp Primrec.id (Primrec.const types.length)))).of_eq
    fun p => by simp [allSpares, Nat.pair_unpair, Function.comp_def]

private theorem allSpares_spec (m : Marking) (types : List ℕ) (k n : ℕ) :
    allSpares m types k n = 1 ↔ ∀ t ∈ types, ∃ a < k, (¬ Touches (model m) (env n) a) ∧ kind m a = t := by
  simp only [allSpares, all_spec, Nat.unpair_pair, spare_spec]
  constructor
  · intro h t ht
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ht
    rw [← List.getD_eq_getElem types 0 hj]
    exact h j hj
  · intro h j hj
    rw [List.getD_eq_getElem types 0 hj]
    exact h _ (List.getElem_mem hj)

private noncomputable def checkCut (m : Marking) (types : List ℕ) (base : ℕ) (p : ℕ) : ℕ :=
  if base ≤ p.unpair.2 then invert
    (combine (closureCheck m p.unpair.2 p.unpair.1) (allSpares m types p.unpair.2 p.unpair.1)) else 1

private theorem checkCutRel (m : Marking) (types : List ℕ) (base : ℕ) :
    Rel m.answer (checkCut m types base) := by
  have hs : Primrec fun p : ℕ => Nat.pair p.unpair.2 p.unpair.1 :=
    Primrec₂.natPair.comp rightPrim leftPrim
  let op := fun p : ℕ => if base ≤ p.unpair.1 then invert p.unpair.2 else 1
  have hop : Primrec op :=
    Primrec.ite (Primrec.nat_le.comp (Primrec.const base) leftPrim)
      (invertPrim.comp rightPrim) (Primrec.const 1)
  refine (comp (prim hop) (paired (prim rightPrim)
    (comp (comp₂ combinePrim (closureRel m) (allSparesRel m types)) (prim hs)))).of_eq ?_
  intro p
  simp [checkCut, op]

private theorem checkCut_spec (m : Marking) (types : List ℕ) (base n k : ℕ) :
    checkCut m types base (Nat.pair n k) = 0 ↔
      base ≤ k ∧ (∀ a ∈ supportEnv n, max a (mate m a) < k) ∧
        (∀ t ∈ types, ∃ a < k, (¬ Touches (model m) (env n) a) ∧ kind m a = t) := by
  simp only [checkCut, Nat.unpair_pair]
  rw [← closure_spec, ← allSpares_spec]
  by_cases hk : base ≤ k <;>
    by_cases hcl : closureCheck m k n = 1 <;> by_cases hsp : allSpares m types k n = 1 <;>
      simp [hk, invert, combine, hcl, hsp]

theorem coverMarking (m : Marking) : EffectiveCover m.presentation m.answer := by
  classical
  let small := fun t => ∃ k, ∀ x, kind m x = t → x < k
  let bound := fun t => if h : small t then Classical.choose h else 0
  let types := ([0, 1, 2] : List ℕ).filter (fun t => decide (¬ small t))
  let base := max (bound 0) (max (bound 1) (bound 2))
  have htypes (t : ℕ) (ht : t ≤ 2) : t ∈ types ↔ ¬ small t := by
    have hh : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    simp [types, hh]
  have hbase (t : ℕ) (ht : t ≤ 2) (hs : small t) (x : ℕ) (hx : kind m x = t) : x < base := by
    have h := Classical.choose_spec hs x hx
    have hb : bound t ≤ base := by
      have hh : t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hh with rfl | rfl | rfl <;> simp [base]
    exact lt_of_lt_of_le h (by simpa [bound, dif_pos hs] using hb)
  have hv (n t : ℕ) (ht : t ∈ types) : ∃ a, (¬ Touches (model m) (env n) a) ∧ kind m a = t := by
    have hsmall : ¬ small t := (List.mem_filter.mp ht).2 |> of_decide_eq_true
    let l := supportEnv n ++ (supportEnv n).map (mate m)
    have hl (a : ℕ) (h : Touches (model m) (env n) a) : a ∈ l := by
      rcases h with h | h
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, h, mate_inv _ _⟩)
    by_contra h
    apply hsmall
    refine ⟨l.sum + 1, fun a ha => ?_⟩
    have htouch : Touches (model m) (env n) a := by
      by_contra hn
      exact h ⟨a, hn, ha⟩
    exact Nat.lt_succ_of_le (List.le_sum_of_mem (hl _ htouch))
  have hex (n : ℕ) : ∃ k, checkCut m types base (Nat.pair n k) = 0 := by
    have h (t : ℕ) : t ∈ types → ∃ a, (¬ Touches (model m) (env n) a) ∧ kind m a = t := hv n t
    let w (t : ℕ) := if ht : t ∈ types then Classical.choose (h t ht) else 0
    let l := supportEnv n ++ (supportEnv n).map (mate m) ++ types.map w
    refine ⟨max base (l.sum + 1), (checkCut_spec _ _ _ _ _).mpr ⟨le_max_left .., ?_, ?_⟩⟩
    · intro a ha
      have h₁ : a ≤ l.sum :=
        List.le_sum_of_mem (List.mem_append_left _ (List.mem_append_left _ ha))
      have h₂ : mate m a ≤ l.sum :=
        List.le_sum_of_mem (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ha)))
      exact lt_of_lt_of_le (Nat.lt_succ_of_le (max_le h₁ h₂)) (le_max_right ..)
    · intro t ht
      have h₁ : w t ≤ l.sum := List.le_sum_of_mem (List.mem_append_right _ (List.mem_map_of_mem ht))
      have h₂ : ¬ Touches (model m) (env n) (w t) ∧ kind m (w t) = t := by
        simpa [w, dif_pos ht] using Classical.choose_spec (h t ht)
      exact ⟨w t, lt_of_lt_of_le (Nat.lt_succ_of_le h₁) (le_max_right ..), h₂⟩
  let cutoff : ℕ → ℕ := fun n => Nat.find (hex n)
  refine ⟨fun n => encode (List.range (cutoff n)),
    comp (prim (Primrec.encode.comp Primrec.list_range)) (least (checkCutRel m types base) hex), ?_⟩
  intro n
  have hc := (checkCut_spec _ _ _ _ _).mp (Nat.find_spec (hex n))
  have envRange : env (encode (List.range (cutoff n))) = List.range (cutoff n) := by simp [env]
  rw [envRange]
  apply cover_of_reps (model m)
  · intro a ha
    apply List.mem_range.mpr
    rcases ha with ha | ha
    · exact lt_of_le_of_lt (le_max_left ..) (hc.2.1 _ ha)
    · have hh := hc.2.1 _ ha
      change max (mate m a) (mate m (mate m a)) < cutoff n at hh
      rw [mate_inv] at hh
      exact lt_of_le_of_lt (le_max_right ..) hh
  · intro a ha
    have ht : kind m a ≤ 2 := by unfold kind; split_ifs <;> omega
    by_cases hs : small (kind m a)
    · exact ⟨a, List.mem_range.mpr (lt_of_lt_of_le (hbase _ ht hs a rfl) hc.1),
        ha, sameKind_of_kind _ _ _ rfl⟩
    · obtain ⟨y, hy, hn, he⟩ := hc.2.2 _ ((htypes _ ht).mpr hs)
      exact ⟨y, List.mem_range.mpr hy, hn, sameKind_of_kind _ _ _ he.symm⟩

end OMA.Mo456572.MarkedCover

theorem OMA.P_mo_456572.leaf2 : OMA.R_mo_456572_R1.H2 := by
  exact OMA.Mo456572.MarkedCover.coverMarking


-- Credit: @bigdegenenergy

open OMA.S_mo_456572

namespace OMA.Mo456572.OracleSound

open Encodable
universe u

private theorem liftPrim {O : Set (ℕ →. ℕ)} {g : ℕ → ℕ} (h : Primrec g) :
    Nat.RecursiveIn O (fun x => Part.some (g x)) :=
  (Primrec.nat_iff.1 h).recursiveIn

private theorem some_seq {α β : Type u} (g : α → β) (v : Part α) :
    Part.some g <*> v = g <$> v := by
  rw [show Part.some g = pure g from rfl, pure_seq]

private theorem prefixRecursive (f : ℕ → ℕ) :
    Nat.RecursiveIn {fun x => Part.some (f x)}
      (fun n => Part.some (encode (List.ofFn fun i : Fin n => f i))) := by
  let O : Set (ℕ →. ℕ) := {fun x => Part.some (f x)}
  let appendCode : ℕ → ℕ := fun p =>
    encode (((decode (α := List ℕ) p.unpair.1).getD []) ++ [p.unpair.2])
  have appendix : Primrec appendCode :=
    Primrec.encode.comp (Primrec.list_concat.comp
      (Primrec.option_getD.comp (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
        (Primrec.const [])) (Primrec.snd.comp Primrec.unpair))
  have oracle : Nat.RecursiveIn O (fun x => Part.some (f x)) := .oracle _ (Set.mem_singleton _)
  have step : Nat.RecursiveIn O
      (fun p => Part.some (appendCode (Nat.pair p.unpair.2.unpair.2 (f p.unpair.2.unpair.1)))) := by
    apply (liftPrim appendix).comp
      (Nat.RecursiveIn.pair (.comp .right .right) (oracle.comp (.comp .left .right)))
      |>.of_eq
    intro p
    simp only [Part.bind_eq_bind, Part.coe_some, Part.bind_some, Part.map_some, some_seq, Part.map_eq_map]
  have aux := (Nat.RecursiveIn.prec (liftPrim (O := O) (Primrec.const (encode ([] : List ℕ)))) step).comp
    (liftPrim (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id))
  apply aux.of_eq
  intro n
  simp only [Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair, id_eq]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ih, Part.bind_some]
    simp only [appendCode, Nat.unpair_pair, Encodable.encodek, Option.getD_some]
    rw [List.ofFn_succ']
    simp [List.concat_eq_append]

private theorem stageRecursive (f : ℕ → ℕ) (c : Nat.Partrec.Code) :
    Nat.RecursiveIn {fun x => Part.some (f x)} (fun p =>
      Part.some (encode (c.evaln p.unpair.2.unpair.2
        (Nat.pair p.unpair.1 (encode (List.ofFn fun i : Fin p.unpair.2.unpair.1 => f i)))))) := by
  let stageCode : ℕ → ℕ := fun w =>
    encode (c.evaln w.unpair.1 (Nat.pair w.unpair.2.unpair.1 w.unpair.2.unpair.2))
  have stagePrim : Primrec stageCode := by
    let fst : Primrec fun x : ℕ => x.unpair.1 := Primrec.fst.comp Primrec.unpair
    let snd : Primrec fun x : ℕ => x.unpair.2 := Primrec.snd.comp Primrec.unpair
    exact Primrec.encode.comp (Nat.Partrec.Code.primrec_evaln.comp
      ((fst.pair (Primrec.const c)).pair (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd))))
  apply (liftPrim stagePrim).comp (Nat.RecursiveIn.pair (.comp .right .right)
    (Nat.RecursiveIn.pair .left ((prefixRecursive f).comp (.comp .left .right)))) |>.of_eq
  intro p
  simp only [stageCode, Part.bind_eq_bind, Part.bind_some, Part.map_some, some_seq, Part.map_eq_map, Part.coe_some, Nat.unpair_pair]

theorem evalRecursive (f : ℕ → ℕ) (e : ℕ) :
    Nat.RecursiveIn {fun x => Part.some (f x)} (oracleEval e f) := by
  cases e with
  | zero => exact liftPrim Primrec.id
  | succ e =>
    let c := Nat.Partrec.Code.ofNatCode e
    let stage : ℕ → ℕ → Option ℕ := fun x s =>
      c.evaln s.unpair.2 (Nat.pair x (encode (List.ofFn fun i : Fin s.unpair.1 => f i)))
    let ready : ℕ → ℕ := fun n => if n = 0 then 1 else 0
    have readyPrim : Primrec ready :=
      Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 0)
    have hfind := Nat.RecursiveIn.rfind ((liftPrim readyPrim).comp (stageRecursive f c))
    have hpair := Nat.RecursiveIn.pair
      (liftPrim (g := id) Primrec.id) hfind
    have hres := (liftPrim Primrec.pred).comp ((stageRecursive f c).comp hpair)
    refine hres.of_eq ?_
    intro x
    have check : ∀ s : ℕ, (decide (ready (encode (stage x s)) = 0)) = (stage x s).isSome := by
      intro s
      cases stage x s <;> simp [ready]
    have hcheck : (fun s : ℕ => (fun z : ℕ => decide (z = 0)) <$>
        (Part.some (ready (encode (stage x s))))) =
        fun s => (Part.some (stage x s).isSome : Part Bool) := by
      funext s
      simp only [Part.map_eq_map, Part.map_some]
      apply congrArg Part.some
      exact check s
    simp only [Part.bind_eq_bind, Part.bind_some, Nat.unpair_pair, Fin.val_cast, id_eq, oracleEval]
    change (do
      let y ← (do
        let p ← Nat.pair <$> Part.some x <*> Nat.rfind (fun s =>
          (fun z : ℕ => decide (z = 0)) <$> (Part.some (ready (encode (stage x s)))))
        Part.some (encode (stage p.unpair.1 p.unpair.2)))
      Part.some (Nat.pred y)) = Nat.rfindOpt (stage x)
    rw [hcheck]
    simp only [some_seq, Part.map_some, Part.map_eq_map, Part.bind_eq_bind, Part.bind_some, Part.bind_assoc,
      Nat.rfindOpt]
    apply Part.ext
    intro v
    simp only [Part.mem_bind_iff]
    constructor
    · rintro ⟨p, hp, hv⟩
      obtain ⟨s, hs, rfl⟩ := (Part.mem_map_iff _).1 hp
      simp only [Nat.unpair_pair] at hv
      refine ⟨s, hs, ?_⟩
      have hz := Nat.rfind_spec hs
      cases h : stage x s with
      | none => simp [h, Part.mem_some_iff] at hz
      | some a => simpa [h] using hv
    · rintro ⟨s, hs, hv⟩
      refine ⟨Nat.pair x s, (Part.mem_map_iff _).2 ⟨s, hs, rfl⟩, ?_⟩
      simp only [Nat.unpair_pair]
      cases h : stage x s with
      | none => simp [h] at hv
      | some a => simpa [h] using hv

end OMA.Mo456572.OracleSound

open OMA.R_mo_456572_R1

theorem OMA.P_mo_456572.leaf3 : OMA.R_mo_456572_R1.H3 := by
  intro f e
  exact OMA.Mo456572.OracleSound.evalRecursive f e


-- Credit: @bigdegenenergy

open OMA.Mo456572.Orbit (Symmetry Cover)
open OMA.Mo456572.Adequacy (Rel env EffectiveCover)

open OMA.S_mo_456572

namespace OMA.Mo456572.OracleCompiler

open Encodable Filter

private def prefixCode (f : ℕ → ℕ) (l : ℕ) : ℕ :=
  encode (List.ofFn fun i : Fin l => f i)

private structure Approx (f : ℕ → ℕ) (g : ℕ →. ℕ) where
  run : ℕ × ℕ →. ℕ
  partrec_run : Partrec run
  sound : ∀ x l d, d ∈ run (x, prefixCode f l) → d ∈ g x
  complete : ∀ x d, d ∈ g x → ∀ᶠ l in atTop, d ∈ run (x, prefixCode f l)

private def Approx.ignore {f : ℕ → ℕ} {g : ℕ →. ℕ} (h : Partrec g) :
    Approx f g where
  run := fun p => g p.1
  partrec_run := h.comp Computable.fst
  sound := fun _ _ _ hd => hd
  complete := fun _ _ hd => .of_forall fun _ => hd

private def Approx.query (f : ℕ → ℕ) : Approx f (fun x => Part.some (f x)) where
  run := fun p => ((decode (α := List ℕ) p.2).bind fun L => L[p.1]? : Option ℕ)
  partrec_run := Computable.ofOption (Primrec.option_bind
    (Primrec.decode.comp Primrec.snd)
    (Primrec.list_getElem?.comp₂ Primrec₂.right (Primrec.fst.comp₂ Primrec₂.left))).to_comp
  sound := by
    intro x l d hd
    have h : x < l ∧ f x = d := by
      simpa [prefixCode, Part.mem_coe, Option.mem_def, List.getElem?_eq_some_iff] using hd
    exact Part.mem_some_iff.mpr h.2.symm
  complete := by
    intro x d hd
    filter_upwards [eventually_gt_atTop x] with l hl
    have he := Part.mem_some_iff.mp hd
    simp [prefixCode, hl, he]

private theorem pairForm (u v : Part ℕ) :
    (Nat.pair <$> u <*> v) = u.bind (fun x => v.map (Nat.pair x)) := by
  apply Part.ext
  intro d
  simp only [seq_eq_bind_map, Part.bind_eq_bind, Part.map_eq_map,
    Part.mem_bind_iff, Part.mem_map_iff]
  constructor
  · rintro ⟨funx, ⟨x, hx, rfl⟩, y, hy, he⟩
    exact ⟨x, hx, y, hy, he⟩
  · rintro ⟨x, hx, y, hy, he⟩
    exact ⟨Nat.pair x, ⟨x, hx, rfl⟩, y, hy, he⟩

private def Approx.pair {f : ℕ → ℕ} {g h : ℕ →. ℕ} (a : Approx f g) (b : Approx f h) :
    Approx f (fun n => Nat.pair <$> g n <*> h n) where
  run := fun p => Nat.pair <$> a.run p <*> b.run p
  partrec_run := by
    have hg : Partrec₂ fun (p : ℕ × ℕ) x => (b.run p).map (Nat.pair x) :=
      (b.partrec_run.comp Computable.fst |>.map
        (Primrec₂.natPair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp.to₂).to₂
    exact (a.partrec_run.bind hg).of_eq fun p => (pairForm _ _).symm
  sound := by
    intro x l d hd
    rw [pairForm] at hd ⊢
    obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
    obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).mp hy'
    exact Part.mem_bind_iff.mpr ⟨y, a.sound _ _ _ hy,
      (Part.mem_map_iff _).mpr ⟨z, b.sound _ _ _ hz, rfl⟩⟩
  complete := by
    intro x d hd
    rw [pairForm] at hd
    obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
    obtain ⟨z, hz, rfl⟩ := (Part.mem_map_iff _).mp hy'
    filter_upwards [a.complete _ _ hy, b.complete _ _ hz] with l hyl hzl
    rw [pairForm]
    exact Part.mem_bind_iff.mpr ⟨y, hyl, (Part.mem_map_iff _).mpr ⟨z, hzl, rfl⟩⟩

private def Approx.comp {f : ℕ → ℕ} {g h : ℕ →. ℕ} (a : Approx f g) (b : Approx f h) :
    Approx f (fun n => h n >>= g) where
  run := fun p => (b.run p).bind fun y => a.run (y, p.2)
  partrec_run := b.partrec_run.bind (a.partrec_run.comp
    (Computable.snd.pair (Computable.snd.comp Computable.fst))).to₂
  sound := by
    intro x l d hd
    obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
    exact Part.mem_bind_iff.mpr ⟨y, b.sound _ _ _ hy, a.sound _ _ _ hy'⟩
  complete := by
    intro x d hd
    obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
    filter_upwards [b.complete _ _ hy, a.complete _ _ hy'] with l hyl hdl
    exact Part.mem_bind_iff.mpr ⟨y, hyl, hdl⟩

private def recur (g h : ℕ →. ℕ) (x n : ℕ) : Part ℕ :=
  n.rec (g x) fun y ih => ih.bind fun z => h (Nat.pair x (Nat.pair y z))

private def Approx.prec {f : ℕ → ℕ} {g h : ℕ →. ℕ} (a : Approx f g) (b : Approx f h) :
    Approx f (fun p => recur g h p.unpair.1 p.unpair.2) where
  run := fun p => recur (fun x => a.run (x, p.2)) (fun x => b.run (x, p.2))
    p.1.unpair.1 p.1.unpair.2
  partrec_run := by
    have hstep : Partrec₂ fun (p : ℕ × ℕ) (v : ℕ × ℕ) =>
        b.run (Nat.pair p.1.unpair.1 (Nat.pair v.1 v.2), p.2) :=
      (b.partrec_run.comp
        ((Primrec₂.natPair.comp (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).pair
          (Primrec.snd.comp Primrec.fst)).to_comp).to₂
    exact Partrec.nat_rec ((Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to_comp)
      (a.partrec_run.comp
        ((Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)).pair Primrec.snd).to_comp) hstep
  sound := by
    intro p l d
    change d ∈ recur (fun x => a.run (x, prefixCode f l))
      (fun x => b.run (x, prefixCode f l)) p.unpair.1 p.unpair.2 →
      d ∈ recur g h p.unpair.1 p.unpair.2
    generalize p.unpair.2 = n
    induction n generalizing d with
    | zero => exact a.sound _ _ _
    | succ n ih =>
      intro hd
      obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
      exact Part.mem_bind_iff.mpr ⟨y, ih _ hy, b.sound _ _ _ hy'⟩
  complete := by
    intro p d
    change d ∈ recur g h p.unpair.1 p.unpair.2 → ∀ᶠ l in atTop,
      d ∈ recur (fun x => a.run (x, prefixCode f l)) (fun x => b.run (x, prefixCode f l))
        p.unpair.1 p.unpair.2
    generalize p.unpair.2 = n
    induction n generalizing d with
    | zero => exact a.complete _ _
    | succ n ih =>
      intro hd
      obtain ⟨y, hy, hy'⟩ := Part.mem_bind_iff.mp hd
      filter_upwards [ih _ hy, b.complete _ _ hy'] with l hyl hdl
      exact Part.mem_bind_iff.mpr ⟨y, hyl, hdl⟩

private noncomputable def Approx.rfind {f : ℕ → ℕ} {g : ℕ →. ℕ} (a : Approx f g) :
    Approx f (fun x => Nat.rfind fun n => (fun m => decide (m = 0)) <$> g (Nat.pair x n)) where
  run := fun p => Nat.rfind fun n => (fun m => decide (m = 0)) <$> a.run (Nat.pair p.1 n, p.2)
  partrec_run := by
    have test : Computable₂ fun (_ : (ℕ × ℕ) × ℕ) (m : ℕ) => decide (m = 0) :=
      (Primrec.eq.comp (Primrec.snd : Primrec fun p : ((ℕ × ℕ) × ℕ) × ℕ => p.2)
        (Primrec.const 0)).decide.to_comp.to₂
    exact Partrec.rfind <| Partrec.to₂ <| (a.partrec_run.comp
      ((Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
        (Primrec.snd.comp Primrec.fst)).to_comp).map test
  sound := by
    intro x l d hd
    obtain ⟨hy, hm⟩ := Nat.mem_rfind.mp hd
    apply Nat.mem_rfind.mpr
    constructor
    · obtain ⟨y, hy, he⟩ := (Part.mem_map_iff _).mp hy
      exact (Part.mem_map_iff _).mpr ⟨y, a.sound _ _ _ hy, he⟩
    · intro n hn
      obtain ⟨z, hz, he⟩ := (Part.mem_map_iff _).mp (hm hn)
      exact (Part.mem_map_iff _).mpr ⟨z, a.sound _ _ _ hz, he⟩
  complete := by
    intro x d hd
    obtain ⟨hy, hm⟩ := Nat.mem_rfind.mp hd
    obtain ⟨y, hy, he⟩ := (Part.mem_map_iff _).mp hy
    have ha : ∀ i : Fin d, ∀ᶠ l in atTop,
        false ∈ (fun m : ℕ => decide (m = 0)) <$> a.run (Nat.pair x i, prefixCode f l) := by
      intro i
      obtain ⟨z, hz, hne⟩ := (Part.mem_map_iff _).mp (hm i.isLt)
      filter_upwards [a.complete _ _ hz] with l hzl
      exact (Part.mem_map_iff _).mpr ⟨z, hzl, hne⟩
    have hall := Filter.eventually_all.mpr ha
    filter_upwards [a.complete _ _ hy, hall] with l hyl hl
    exact Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨y, hyl, he⟩, fun {n} hn => hl ⟨n, hn⟩⟩

private theorem compileAux (f : ℕ → ℕ) {g : ℕ →. ℕ}
    (hg : Nat.RecursiveIn {fun x => Part.some (f x)} g) : Nonempty (Approx f g) := by
  induction hg with
  | zero => exact ⟨.ignore (Computable.const 0).partrec⟩
  | succ => exact ⟨.ignore Primrec.succ.to_comp.partrec⟩
  | left => exact ⟨.ignore (Primrec.fst.comp Primrec.unpair).to_comp.partrec⟩
  | right => exact ⟨.ignore (Primrec.snd.comp Primrec.unpair).to_comp.partrec⟩
  | oracle g h =>
    have he : g = (fun x => Part.some (f x)) := h
    subst g
    exact ⟨.query f⟩
  | pair _ _ a b => exact ⟨a.some.pair b.some⟩
  | comp _ _ a b => exact ⟨a.some.comp b.some⟩
  | prec _ _ a b => exact ⟨a.some.prec b.some⟩
  | rfind _ a => exact ⟨a.some.rfind⟩

private theorem eval_eq_of_approx {f : ℕ → ℕ} {g : ℕ →. ℕ} (a : Approx f g)
    (c : Nat.Partrec.Code) (x input : ℕ)
    (evalEq : ∀ l, c.eval (Nat.pair input (prefixCode f l)) = a.run (x, prefixCode f l)) :
    oracleEval (encode c + 1) f input = g x := by
  let stages := fun s : ℕ => c.evaln s.unpair.2 (Nat.pair input (prefixCode f s.unpair.1))
  change Nat.rfindOpt (fun s : ℕ => (Nat.Partrec.Code.ofNatCode (encode c)).evaln s.unpair.2
    (Nat.pair input (prefixCode f s.unpair.1))) = g x
  rw [← Nat.Partrec.Code.ofNatCode_eq, Denumerable.ofNat_encode]
  change Nat.rfindOpt stages = g x
  have sound : ∀ d ∈ Nat.rfindOpt stages, d ∈ g x := by
    intro d hd
    obtain ⟨s, hs⟩ := Nat.rfindOpt_spec hd
    have hs' := Nat.Partrec.Code.evaln_sound hs
    change d ∈ c.eval (Nat.pair input (prefixCode f s.unpair.1)) at hs'
    exact a.sound _ _ _ (evalEq _ ▸ hs')
  apply Part.ext
  intro d
  refine ⟨sound d, fun hd => ?_⟩
  obtain ⟨l, hl⟩ := (a.complete _ _ hd).exists
  obtain ⟨t, ht⟩ := Nat.Partrec.Code.evaln_complete.mp ((evalEq l).symm ▸ hl)
  have dh : (Nat.rfindOpt stages).Dom :=
    Nat.rfindOpt_dom.mpr ⟨Nat.pair l t, d, by simpa [stages] using ht⟩
  have hv := Part.get_mem dh
  rwa [Part.mem_unique (sound _ hv) hd] at hv


theorem exists_index_factory (f : ℕ → ℕ) {g : ℕ →. ℕ}
    (hg : Nat.RecursiveIn {fun x => Part.some (f x)} g) :
    ∃ idx : ℕ → ℕ, Computable idx ∧
      ∀ v x, oracleEval (idx v) f x = g (Nat.pair v x) := by
  obtain ⟨a⟩ := compileAux f hg
  let program : ℕ →. ℕ := fun n =>
    a.run (Nat.pair n.unpair.1 n.unpair.2.unpair.1, n.unpair.2.unpair.2)
  let leftProj : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
  let rightProj : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hprog : Partrec program := a.partrec_run.comp
    ((Primrec₂.natPair.comp leftProj (leftProj.comp rightProj)).pair (rightProj.comp rightProj)).to_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hprog)
  refine ⟨fun v => encode (c.curry v) + 1, ?_, fun v x => ?_⟩
  · exact (Primrec.succ.comp (Primrec.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.id))).to_comp
  · apply eval_eq_of_approx a
    intro l
    rw [Nat.Partrec.Code.eval_curry, hc]
    simp [program]

end OMA.Mo456572.OracleCompiler
open OMA.S_mo_456572

namespace OMA.Mo456572.Adequacy

open Encodable


private theorem rel_prim (f : ℕ → ℕ) {g : ℕ → ℕ} (hg : Primrec g) : Rel f g :=
  (Primrec.nat_iff.1 hg).recursiveIn

private theorem rel_comp {f g h : ℕ → ℕ} (hg : Rel f g) (hh : Rel f h) :
    Rel f (g ∘ h) := (hg.comp hh).of_eq fun _ => by simp []

private theorem rel_pair {f g h : ℕ → ℕ} (hg : Rel f g) (hh : Rel f h) :
    Rel f (fun n => Nat.pair (g n) (h n)) := (hg.pair hh).of_eq fun _ => by
  rw [Part.map_eq_map, Part.map_some, show Part.some (Nat.pair _) = pure (Nat.pair _) from rfl,
    pure_seq, Part.map_eq_map, Part.map_some]


private def addVar (w : ℕ) (n : ℕ) : ℕ := encode (w :: env n)

private theorem addVar_prim : Primrec₂ addVar :=
  Primrec.encode.comp (Primrec.list_cons.comp Primrec.fst
    (Primrec.option_getD.comp (Primrec.decode.comp Primrec.snd) (Primrec.const [])))

private theorem env_addVar (w n : ℕ) : env (addVar w n) = w :: env n := by
  simp [env, addVar]

private noncomputable def truthTag (A : Presentation) (p : Formula) (n : ℕ) : ℕ :=
  open Classical in if p.holds A (env n) then 1 else 2

def LocalDecisions (A : Presentation) (f : ℕ → ℕ) : Prop :=
  (∀ p : Formula, Rel f (truthTag A p)) ∧
    ∀ p : Formula, ∃ w : ℕ → ℕ, Rel f w ∧
      ∀ n, (∃ a : ℕ, p.holds A (a :: env n)) → p.holds A (w n :: env n)

private theorem rel_apply₂ {f g h : ℕ → ℕ} {k : ℕ → ℕ → ℕ} (hk : Primrec₂ k)
    (hg : Rel f g) (hh : Rel f h) : Rel f (fun n => k (g n) (h n)) :=
  (rel_comp (rel_prim f (Primrec₂.unpaired.mpr hk)) (rel_pair hg hh)).of_eq
    fun n => by simp [Nat.unpaired]

private def disjCode (tag l r : ℕ) : ℕ :=
  if tag = 1 then Nat.pair 1 l else Nat.pair 2 r


private theorem disj_code_rel {f t g h : ℕ → ℕ}
    (ht : Rel f t) (hg : Rel f g) (hh : Rel f h) :
    Rel f (fun n => disjCode (t n) (g n) (h n)) := by
  let join := fun p : ℕ => disjCode p.unpair.1 p.unpair.2.unpair.1 p.unpair.2.unpair.2
  have hp : Primrec join := Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
    (Primrec₂.natPair.comp (Primrec.const 1)
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
    (Primrec₂.natPair.comp (Primrec.const 2)
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  exact (rel_comp (rel_prim f hp) (rel_pair ht (rel_pair hg hh))).of_eq
    fun n => by simp [join]

private theorem strategies {A : Presentation} {f : ℕ → ℕ} (hA : LocalDecisions A f)
    (p : Formula) : ∃ g : ℕ → ℕ, Rel f g ∧
    ∀ n, p.holds A (env n) → p.realizes A f (env n) (g n) := by
  induction p with
  | atom a => exact ⟨fun _ => 0, rel_prim f (Primrec.const 0), fun _ hp => hp⟩
  | negAtom a => exact ⟨fun _ => 0, rel_prim f (Primrec.const 0), fun _ hp => hp⟩
  | conj p q hp hq =>
    obtain ⟨g, hg, hg'⟩ := hp
    obtain ⟨h, hh, hh'⟩ := hq
    refine ⟨fun n => Nat.pair (g n) (h n), rel_pair hg hh, fun n hn => ?_⟩
    simpa [Formula.realizes] using And.intro (hg' n hn.1) (hh' n hn.2)
  | disj p q hp hq =>
    classical
    obtain ⟨g, hg, hg'⟩ := hp
    obtain ⟨h, hh, hh'⟩ := hq
    refine ⟨fun n => disjCode (truthTag A p n) (g n) (h n),
      disj_code_rel (hA.1 p) hg hh, fun n hn => ?_⟩
    by_cases ht : p.holds A (env n)
    · simp [truthTag, disjCode, ht, Formula.realizes, hg' n ht]
    · have hq' : q.holds A (env n) := hn.resolve_left ht
      simp [truthTag, disjCode, ht, Formula.realizes, hh' n hq']
  | ex p hp =>
    obtain ⟨g, hg, hg'⟩ := hp
    obtain ⟨w, hw, hw'⟩ := hA.2 p
    have he := rel_apply₂ addVar_prim hw (rel_prim f Primrec.id)
    refine ⟨fun n => Nat.pair (g (addVar (w n) n)) (w n), rel_pair (rel_comp hg he) hw,
      fun n hn => ?_⟩
    have hh : p.holds A (env (addVar (w n) n)) := by
      rw [env_addVar]
      exact hw' n hn
    simpa [Formula.realizes, env_addVar] using hg' _ hh
  | all p hp =>
    obtain ⟨g, hg, hg'⟩ := hp
    have hbuild : Primrec fun z : ℕ => addVar z.unpair.2 z.unpair.1 :=
      addVar_prim.comp (Primrec.snd.comp Primrec.unpair) (Primrec.fst.comp Primrec.unpair)
    obtain ⟨idx, hi, he⟩ := OMA.Mo456572.OracleCompiler.exists_index_factory f (rel_comp hg (rel_prim f hbuild))
    refine ⟨idx, hi.partrec.recursiveIn |> RecursiveIn.iff_nat.mp, fun n hn a => ?_⟩
    have hh : p.holds A (env (addVar a n)) := by rw [env_addVar]; exact hn a
    refine ⟨g (addVar a n), ?_, ?_⟩
    · rw [he n a]
      simp [Nat.unpair_pair]
    · simpa [env_addVar] using hg' _ hh

theorem adequate_of_localDecisions {A : Presentation} {f : ℕ → ℕ} (hA : LocalDecisions A f)
    {p : Formula} (hp : p.holds A []) : ∃ e, p.realizes A f [] e := by
  obtain ⟨g, _, hg⟩ := strategies hA p
  have hnil : env (encode ([] : List ℕ)) = [] := by simp [env]
  refine ⟨g (encode ([] : List ℕ)), ?_⟩
  have h := hg (encode ([] : List ℕ)) (hnil.symm ▸ hp)
  rw [hnil] at h
  exact h

end OMA.Mo456572.Adequacy
open OMA.S_mo_456572

namespace OMA.Mo456572.Orbit

def termParams : Term → List ℕ
  | .var _ => []
  | .param a => [a]
  | .app _ _ ts => (List.ofFn fun i => termParams (ts i)).flatten

def atomParams : Atom → List ℕ
  | .equal t u => termParams t ++ termParams u
  | .relation _ _ ts => (List.ofFn fun i => termParams (ts i)).flatten

def params : Formula → List ℕ
  | .atom a | .negAtom a => atomParams a
  | .conj p q | .disj p q => params p ++ params q
  | .ex p | .all p => params p

private theorem ofFn_map_eq {α β : Type*} {k : ℕ} (g : α → β) (v : Fin k → α) :
    List.ofFn (fun i => g (v i)) = (List.ofFn v).map g := by
  simp [List.map_ofFn, Function.comp_def]

private theorem termMap (A : Presentation) (s : Symmetry A) (t : Term) (v : List ℕ)
    (h : ∀ x ∈ termParams t, s.perm x = x) :
    t.value A (v.map s.perm) = s.perm (t.value A v) := by
  induction t with
  | var i =>
    simp only [Term.value, List.getElem?_map]
    cases v[i]? with
    | none => simpa using s.zero.symm
    | some a => rfl
  | param x => exact (h x (by simp [termParams])).symm
  | app a k ts ih =>
    simp only [Term.value]
    have hs (i : Fin k) : ∀ x ∈ termParams (ts i), s.perm x = x := by
      intro x hx
      apply h
      exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩
    simp_rw [ih _ (hs _)]
    rw [ofFn_map_eq, s.act]

private theorem atomMap {A : Presentation} (s : Symmetry A) (a : Atom) (v : List ℕ)
    (h : ∀ x ∈ atomParams a, s.perm x = x) :
    a.holds A (v.map s.perm) ↔ a.holds A v := by
  cases a with
  | equal t u =>
    simp only [Atom.holds, termMap A s t v (fun x hx => h x (List.mem_append_left _ hx)),
      termMap A s u v (fun x hx => h x (List.mem_append_right _ hx)), Equiv.apply_eq_iff_eq]
  | relation r k ts =>
    simp only [Atom.holds]
    have hs (i : Fin k) : ∀ x ∈ termParams (ts i), s.perm x = x := by
      intro x hx
      apply h
      exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, hx⟩
    simp_rw [termMap A s _ v (hs _)]
    rw [ofFn_map_eq, s.test]

theorem holdsMap {A : Presentation} (s : Symmetry A) (p : Formula) (v : List ℕ)
    (h : ∀ x ∈ params p, s.perm x = x) :
    p.holds A (v.map s.perm) ↔ p.holds A v := by
  induction p generalizing v with
  | atom a => exact atomMap s a v h
  | negAtom a => exact not_congr (atomMap s a v h)
  | conj p q hp hq =>
    exact and_congr (hp v (fun x hx => h x (List.mem_append_left _ hx)))
      (hq v (fun x hx => h x (List.mem_append_right _ hx)))
  | disj p q hp hq =>
    exact or_congr (hp v (fun x hx => h x (List.mem_append_left _ hx)))
      (hq v (fun x hx => h x (List.mem_append_right _ hx)))
  | ex p ih =>
    change (∃ a, p.holds A (a :: v.map s.perm)) ↔ ∃ a, p.holds A (a :: v)
    constructor
    · rintro ⟨a, ha⟩
      obtain ⟨b, rfl⟩ := s.perm.surjective a
      exact ⟨b, (ih (b :: v) h).mp ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨s.perm a, (ih (a :: v) h).mpr ha⟩
  | all p ih =>
    change (∀ a, p.holds A (a :: v.map s.perm)) ↔ ∀ a, p.holds A (a :: v)
    constructor
    · exact fun ha b => (ih (b :: v) h).mp (ha (s.perm b))
    · intro ha a
      obtain ⟨b, rfl⟩ := s.perm.surjective a
      exact (ih (b :: v) h).mpr (ha b)


theorem map_fixed (v : List ℕ) (g : ℕ → ℕ) (h : ∀ x ∈ v, g x = x) :
    v.map g = v := by
  simpa using (List.map_congr_left (g := id) h : v.map g = v.map id)

theorem exists_cover {A : Presentation} {p : Formula} {v l : List ℕ}
    (hc : Cover A (params p ++ v) l) :
    (∃ x, p.holds A (x :: v)) ↔ ∃ y ∈ l, p.holds A (y :: v) := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, s, hs, he⟩ := hc x
    have hv : v.map s.perm = v :=
      map_fixed _ _ fun a ha => hs a (List.mem_append_right _ ha)
    have hp := (holdsMap s p (x :: v) (fun a ha => hs a (List.mem_append_left _ ha))).mpr hx
    exact ⟨y, hy, by simpa [hv, he] using hp⟩
  · rintro ⟨y, _, hy⟩
    exact ⟨y, hy⟩

theorem forall_cover {A : Presentation} {p : Formula} {v l : List ℕ}
    (hc : Cover A (params p ++ v) l) :
    (∀ x, p.holds A (x :: v)) ↔ ∀ y ∈ l, p.holds A (y :: v) := by
  constructor
  · exact fun h y _ => h y
  · intro h x
    obtain ⟨y, hy, s, hs, he⟩ := hc x
    have hv : v.map s.perm = v :=
      map_fixed _ _ fun a ha => hs a (List.mem_append_right _ ha)
    apply (holdsMap s p (x :: v) (fun a ha => hs a (List.mem_append_left _ ha))).mp
    simpa [hv, he] using h y hy

end OMA.Mo456572.Orbit
open OMA.S_mo_456572
open Encodable

namespace OMA.Mo456572.Aux

theorem valueComputable {A : Presentation} (t : Term) :
    Computable (t.value A) := by
  induction t with
  | var i =>
    exact (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.id (Primrec.const i))
      (Primrec.const 0)).to_comp
  | param x => exact Computable.const x
  | app r k ts ih =>
    exact A.computable_act.comp (Computable.const r) (Computable.list_ofFn ih)

def atomBool (A : Presentation) (a : Atom) (v : List ℕ) : Bool :=
  match a with
  | .equal t u => t.value A v == u.value A v
  | .relation r k ts => A.test r (List.ofFn fun i : Fin k => (ts i).value A v)

theorem atomBoolComputable (A : Presentation) (a : Atom) : Computable (atomBool A a) := by
  cases a with
  | equal t u => exact Primrec.beq.to_comp.comp (valueComputable t) (valueComputable u)
  | relation s k ts =>
    exact A.computable_test.comp (Computable.const s) (Computable.list_ofFn fun i => valueComputable (ts i))

theorem atomBool_spec (A : Presentation) (a : Atom) (v : List ℕ) :
    atomBool A a v = true ↔ a.holds A v := by
  cases a <;> simp [atomBool, Atom.holds]

end OMA.Mo456572.Aux

namespace OMA.Mo456572.Adequacy

open OMA.Mo456572.Orbit

private theorem rel_comp' (f : ℕ → ℕ) {g : ℕ → ℕ} (h : Computable g) :
    Rel f g := (RecursiveIn.iff_nat.mp h.partrec.recursiveIn)

private theorem envPrim : Primrec env :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private theorem rel_rec {f g h : ℕ → ℕ} (hg : Rel f g) (hh : Rel f h) :
    Rel f (fun p => p.unpair.2.rec (g p.unpair.1) fun y z => h (Nat.pair p.unpair.1 (Nat.pair y z))) := by
  apply (Nat.RecursiveIn.prec hg hh).of_eq
  intro p
  dsimp only
  generalize p.unpair = q
  rcases q with ⟨a, k⟩
  dsimp only
  let G (n : ℕ) : Part ℕ := Nat.rec (motive := fun _ => Part ℕ) (Part.some (g a))
    (fun y (ih : Part ℕ) => ih.bind fun z => Part.some (h (Nat.pair a (Nat.pair y z)))) n
  change G k = _
  induction k with
  | zero => rfl
  | succ k ih =>
    change (G k).bind _ = _
    rw [ih, Part.bind_some]


private def scan (tag : ℕ) (g : ℕ → ℕ) (v : ℕ) (l : List ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    let d := l.getD k 0
    if g (addVar d v) = tag then d + 1 else scan tag g v l k

private theorem scan_spec (tag : ℕ) (g : ℕ → ℕ) (v : ℕ) (l : List ℕ) (k : ℕ) :
    (scan tag g v l k ≠ 0 ↔ ∃ j < k, g (addVar (l.getD j 0) v) = tag) ∧
      (scan tag g v l k ≠ 0 → g (addVar ((scan tag g v l k) - 1) v) = tag) := by
  induction k with
  | zero => simp [scan]
  | succ k ih =>
    by_cases h : g (addVar (l.getD k 0) v) = tag
    · simp only [scan, if_pos h]
      exact ⟨⟨fun _ => ⟨k, Nat.lt_succ_self _, h⟩, fun _ => by omega⟩,
        fun _ => by simpa using h⟩
    · simp only [scan, if_neg h]
      refine ⟨ih.1.trans ?_, ih.2⟩
      constructor
      · rintro ⟨j, hj, he⟩
        exact ⟨j, by omega, he⟩
      · rintro ⟨j, hj, he⟩
        have hj' : j < k := by
          by_contra hn
          have hjk : j = k := by omega
          subst j
          exact h he
        exact ⟨j, hj', he⟩

private theorem scanRel {f g : ℕ → ℕ} (tag : ℕ) (hg : Rel f g) :
    Rel f (fun p => scan tag g p.unpair.1 (env p.unpair.2) (env p.unpair.2).length) := by
  let read : ℕ → ℕ := fun n => (env n.unpair.1.unpair.2).getD n.unpair.2.unpair.1 0
  let step : ℕ → ℕ := fun n =>
    if g (addVar (read n) n.unpair.1.unpair.1) = tag then read n + 1 else n.unpair.2.unpair.2
  let fst : Primrec fun n : ℕ => n.unpair.1 := Primrec.fst.comp Primrec.unpair
  let snd : Primrec fun n : ℕ => n.unpair.2 := Primrec.snd.comp Primrec.unpair
  have hread : Primrec read := (Primrec.list_getD 0).comp
    (envPrim.comp (snd.comp fst)) (fst.comp snd)
  have hcall := rel_comp hg (rel_prim f (addVar_prim.comp hread (fst.comp fst)))
  let stepOp := fun p : ℕ => if p.unpair.1 = tag then p.unpair.2.unpair.1 + 1 else p.unpair.2.unpair.2
  have hstepOp : Primrec stepOp := Primrec.ite (Primrec.eq.comp fst (Primrec.const tag))
    (Primrec.succ.comp (fst.comp snd)) (snd.comp snd)
  have hstep : Rel f step :=
    (rel_comp (rel_prim f hstepOp) (rel_pair hcall
      (rel_pair (rel_prim f hread) (rel_prim f (snd.comp snd))))).of_eq fun n => by
      simp [stepOp, step]
  have hloop := rel_rec (rel_prim f (Primrec.const 0)) hstep
  have hprep := rel_prim f (Primrec₂.natPair.comp Primrec.id (Primrec.list_length.comp (envPrim.comp snd)))
  refine (rel_comp hloop hprep).of_eq ?_
  intro p
  simp only [Function.comp_def, Nat.unpair_pair, id_eq]
  induction (env p.unpair.2).length with
  | zero => rfl
  | succ n ih =>
    change Part.some (step (Nat.pair p (Nat.pair n _))) = _
    simp only [step, read, Nat.unpair_pair, scan]
    by_cases hh : g (addVar ((env p.unpair.2).getD n 0) p.unpair.1) = tag
    · rw [if_pos hh, if_pos hh]
    · rw [if_neg hh, if_neg hh]
      simpa only [step, read, Nat.unpair_pair] using ih


private theorem scanCover {A : Presentation} {f : ℕ → ℕ} (hc : EffectiveCover A f)
    (p : Formula) (hp : Rel f (truthTag A p)) (tag : ℕ) :
    ∃ r : ℕ → ℕ, Rel f r ∧
      ∀ n, (r n ≠ 0 ↔ ∃ a, truthTag A p (addVar a n) = tag) ∧
        (r n ≠ 0 → truthTag A p (addVar (r n - 1) n) = tag) := by
  obtain ⟨c, hcr, hcover⟩ := hc
  let input := fun n => encode (params p ++ env n)
  let scanInput := fun n => Nat.pair n (c (input n))
  have hi : Primrec input :=
    Primrec.encode.comp (Primrec.list_append.comp (Primrec.const (params p)) envPrim)
  refine ⟨(fun q => scan tag (truthTag A p) q.unpair.1 (env q.unpair.2) (env q.unpair.2).length)
    ∘ scanInput, rel_comp (scanRel tag hp) (rel_pair (rel_prim f Primrec.id)
      (rel_comp hcr (rel_prim f hi))), fun n => ?_⟩
  simp only [Function.comp_def, scanInput, Nat.unpair_pair]
  let l := env (c (input n))
  have hl : Cover A (params p ++ env n) l := by
    simpa [l, input, env] using hcover (input n)
  refine ⟨(scan_spec _ _ _ _ _).1.trans ?_, (scan_spec _ _ _ _ _).2⟩
  have hex : (∃ j < l.length, truthTag A p (addVar (l.getD j 0) n) = tag) ↔
      ∃ x ∈ l, truthTag A p (addVar x n) = tag := by
    constructor
    · rintro ⟨j, hj, he⟩
      rw [List.getD_eq_getElem l 0 hj] at he
      exact ⟨_, List.getElem_mem hj, he⟩
    · rintro ⟨x, hx, he⟩
      obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.mp hx
      refine ⟨j, hj, ?_⟩
      rw [List.getD_eq_getElem l 0 hj, hjx]
      exact he
  rw [hex]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy, s, hs, hxy⟩ := hl x
    have hv : (env n).map s.perm = env n :=
      map_fixed _ _ fun a ha => hs a (List.mem_append_right _ ha)
    have hiff := holdsMap s p (x :: env n) (fun a ha => hs a (List.mem_append_left _ ha))
    have hiff' : p.holds A (y :: env n) ↔ p.holds A (x :: env n) := by
      simpa [hxy, hv] using hiff
    refine ⟨y, hy, ?_⟩
    unfold truthTag at hx ⊢
    rw [env_addVar] at hx ⊢
    by_cases he : p.holds A (x :: env n)
    · simpa [he, hiff'.mpr he] using hx
    · have hn : ¬ p.holds A (y :: env n) := fun hh => he (hiff'.mp hh)
      simpa only [if_neg hn, if_neg he] using hx

theorem localDecisionsOfCover {A : Presentation} {f : ℕ → ℕ} (hc : EffectiveCover A f) :
    LocalDecisions A f := by
  classical
  have truth (p : Formula) : Rel f (truthTag A p) := by
    induction p with
    | atom a =>
      exact (rel_comp' f ((Primrec.dom_bool fun b => if b then 1 else 2).to_comp.comp
        ((OMA.Mo456572.Aux.atomBoolComputable A a).comp envPrim.to_comp))).of_eq
        (fun n => by
          by_cases ht : OMA.Mo456572.Aux.atomBool A a (env n) = true <;>
            simp [truthTag, Formula.holds, ← OMA.Mo456572.Aux.atomBool_spec, ht])
    | negAtom a =>
      exact (rel_comp' f ((Primrec.dom_bool fun b => if b then 2 else 1).to_comp.comp
        ((OMA.Mo456572.Aux.atomBoolComputable A a).comp envPrim.to_comp))).of_eq
        (fun n => by
          by_cases ht : OMA.Mo456572.Aux.atomBool A a (env n) = true <;>
            simp [truthTag, Formula.holds, ← OMA.Mo456572.Aux.atomBool_spec, ht])
    | conj p q hp hq =>
      have hprim : Primrec₂ fun a b : ℕ => if a = 1 ∧ b = 1 then 1 else 2 :=
        Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).and
          (Primrec.eq.comp Primrec.snd (Primrec.const 1))) (Primrec.const 1) (Primrec.const 2)
      exact (rel_apply₂ hprim hp hq).of_eq fun n => by
        by_cases h1 : p.holds A (env n) <;> by_cases h2 : q.holds A (env n) <;>
          simp [truthTag, Formula.holds, h1, h2]
    | disj p q hp hq =>
      have hprim : Primrec₂ fun a b : ℕ => if a = 1 ∨ b = 1 then 1 else 2 :=
        Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 1)).or
          (Primrec.eq.comp Primrec.snd (Primrec.const 1))) (Primrec.const 1) (Primrec.const 2)
      exact (rel_apply₂ hprim hp hq).of_eq fun n => by
        by_cases h1 : p.holds A (env n) <;> by_cases h2 : q.holds A (env n) <;>
          simp [truthTag, Formula.holds, h1, h2]
    | ex p hp =>
      obtain ⟨r, hr, hs⟩ := scanCover hc p hp 1
      have hprim : Primrec fun n : ℕ => if n = 0 then 2 else 1 :=
        Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 2) (Primrec.const 1)
      refine (rel_comp (rel_prim f hprim) hr).of_eq fun n => ?_
      have he (a : ℕ) : truthTag A p (addVar a n) = 1 ↔ p.holds A (a :: env n) := by
        simp [truthTag, env_addVar]
      simp only [Function.comp_def, truthTag, Formula.holds]
      by_cases hn : r n = 0
      · have hx : ¬ ∃ a, p.holds A (a :: env n) := by simpa [hn, he] using (hs n).1.symm
        simp [hn, hx]
      · have hx : ∃ a, p.holds A (a :: env n) := by simpa [he] using (hs n).1.mp hn
        simp [hn, hx]
    | all p hp =>
      obtain ⟨r, hr, hs⟩ := scanCover hc p hp 2
      have hprim : Primrec fun n : ℕ => if n = 0 then 1 else 2 :=
        Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0)) (Primrec.const 1) (Primrec.const 2)
      refine (rel_comp (rel_prim f hprim) hr).of_eq fun n => ?_
      have he (a : ℕ) : truthTag A p (addVar a n) = 2 ↔ ¬p.holds A (a :: env n) := by
        simp [truthTag, env_addVar]
      have hall : r n = 0 ↔ ∀ a, p.holds A (a :: env n) := by
        rw [← not_ne_iff, (hs n).1]
        simp [he]
      by_cases hn : r n = 0 <;> simp [truthTag, Formula.holds, ← hall, hn]
  refine ⟨truth, fun p => ?_⟩
  obtain ⟨r, hr, hs⟩ := scanCover hc p (truth p) 1
  refine ⟨fun n => (r n).pred, rel_comp (rel_prim f Primrec.pred) hr, fun n hn => ?_⟩
  have he (a : ℕ) : truthTag A p (addVar a n) = 1 ↔ p.holds A (a :: env n) := by
    simp [truthTag, env_addVar]
  have hr' : r n ≠ 0 := (hs n).1.mpr (hn.imp fun a ha => (he a).mpr ha)
  exact (he _).mp ((hs n).2 hr')

end OMA.Mo456572.Adequacy

open OMA.R_mo_456572_R1

theorem OMA.P_mo_456572.leaf4 : OMA.R_mo_456572_R1.H4 := by
  intro A f h p _ hp
  exact OMA.Mo456572.Adequacy.adequate_of_localDecisions
    (OMA.Mo456572.Adequacy.localDecisionsOfCover h) hp

theorem OMA.solution : type_of% @OMA.S_mo_456572.main :=
  OMA.R_mo_456572_R1.main OMA.P_mo_456572.leaf1 OMA.P_mo_456572.leaf2
    OMA.P_mo_456572.leaf3 OMA.P_mo_456572.leaf4
