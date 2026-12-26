import OMAStatements.S_mo_453634

/-!
The atoms are pairs (i, b) with i in an uncountable index set and b a bit.  The group of all functions g
from the index set to bits acts by flipping the bits.  The model consists of the hereditarily symmetric
sets, where symmetric means fixed by all g vanishing on some countable set.
-/

open OMA.S_mo_453634

namespace P453634

/-- An uncountable index set. -/
abbrev I : Type := ℕ → Bool

inductive Pre : Type 1
  | atom (a : I × Bool) : Pre
  | set (ι : Type) (f : ι → Pre) : Pre

def Eqv : Pre → Pre → Prop
  | .atom a, .atom b => a = b
  | .set _ f, .set _ g => (∀ i, ∃ j, Eqv (f i) (g j)) ∧ ∀ j, ∃ i, Eqv (f i) (g j)
  | .atom _, .set _ _ => False
  | .set _ _, .atom _ => False

lemma Eqv.refl (x : Pre) : Eqv x x := by
  induction x with
  | atom a => rfl
  | set ι f ih => exact ⟨fun i => ⟨i, ih i⟩, fun i => ⟨i, ih i⟩⟩

lemma Eqv.symm {x : Pre} : ∀ {y : Pre}, Eqv x y → Eqv y x := by
  induction x with
  | atom a =>
    rintro (b | ⟨κ, g⟩) h
    · exact Eq.symm h
    · exact h.elim
  | set ι f ih =>
    rintro (b | ⟨κ, g⟩) h
    · exact h.elim
    · exact ⟨fun j => (h.2 j).imp fun i hi => ih i hi, fun i => (h.1 i).imp fun j hj => ih i hj⟩

lemma Eqv.trans {x : Pre} : ∀ {y z : Pre}, Eqv x y → Eqv y z → Eqv x z := by
  induction x with
  | atom a =>
    rintro (b | ⟨κ, g⟩) (c | ⟨l, k⟩) h h'
    · exact Eq.trans h h'
    · exact h'.elim
    · exact h.elim
    · exact h.elim
  | set ι f ih =>
    rintro (b | ⟨κ, g⟩) (c | ⟨l, k⟩) h h'
    · exact h.elim
    · exact h.elim
    · exact h'.elim
    · refine ⟨fun i => ?_, fun j => ?_⟩
      · obtain ⟨j, hj⟩ := h.1 i
        obtain ⟨t, ht⟩ := h'.1 j
        exact ⟨t, ih i hj ht⟩
      · obtain ⟨t, ht⟩ := h'.2 j
        obtain ⟨i, hi⟩ := h.2 t
        exact ⟨i, ih i hi ht⟩

instance stp : Setoid Pre := ⟨Eqv, Eqv.refl, Eqv.symm, Eqv.trans⟩

/-- The universe of all sets over the atoms. -/
def U : Type 1 := Quotient stp

def memP (x : Pre) : Pre → Prop
  | .atom _ => False
  | .set _ f => ∃ i, Eqv x (f i)

lemma memP_congr {x x' y y' : Pre} (hx : Eqv x x') (hy : Eqv y y') : memP x y ↔ memP x' y' := by
  rcases y with a | ⟨ι, f⟩ <;> rcases y' with b | ⟨κ, g⟩
  · exact Iff.rfl
  · exact hy.elim
  · exact hy.elim
  · constructor
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hy.1 i
      exact ⟨j, (hx.symm.trans hi).trans hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi⟩ := hy.2 j
      exact ⟨i, (hx.trans hj).trans hi.symm⟩

/-- Membership. -/
def Mem (x y : U) : Prop :=
  Quotient.liftOn₂ x y memP fun _ _ _ _ h h' => propext (memP_congr h h')

def isAtomP : Pre → Prop
  | .atom _ => True
  | .set _ _ => False

/-- The predicate of being an atom. -/
def IsAt (x : U) : Prop := Quotient.liftOn x isAtomP fun a b h => by
  rcases a with a | ⟨ι, f⟩ <;> rcases b with b | ⟨κ, g⟩
  · rfl
  · exact h.elim
  · exact h.elim
  · rfl

def mkAt (a : I × Bool) : U := Quotient.mk stp (.atom a)

lemma mkAt_inj {a b : I × Bool} (h : mkAt a = mkAt b) : a = b := Quotient.exact h

lemma isAt_iff (x : U) : IsAt x ↔ ∃ a, x = mkAt a := by
  constructor
  · induction x using Quotient.inductionOn with
    | _ x =>
    rcases x with a | ⟨ι, f⟩
    · exact fun _ => ⟨a, rfl⟩
    · exact fun h => h.elim
  · rintro ⟨a, rfl⟩
    exact trivial

lemma atom_empty {x y : U} (h : IsAt y) : ¬ Mem x y := by
  obtain ⟨a, rfl⟩ := (isAt_iff y).mp h
  induction x using Quotient.inductionOn with
  | _ x => exact fun h => h

lemma ext_U {x y : U} (hx : ¬ IsAt x) (hy : ¬ IsAt y) (h : ∀ z, Mem z x ↔ Mem z y) : x = y := by
  induction x using Quotient.inductionOn with
  | _ x =>
  induction y using Quotient.inductionOn with
  | _ y =>
  rcases x with a | ⟨ι, f⟩
  · exact absurd trivial hx
  rcases y with b | ⟨κ, g⟩
  · exact absurd trivial hy
  apply Quotient.sound
  refine ⟨fun i => ?_, fun j => ?_⟩
  · exact (h (Quotient.mk stp (f i))).mp ⟨i, Eqv.refl _⟩
  · obtain ⟨i, hi⟩ := (h (Quotient.mk stp (g j))).mpr ⟨j, Eqv.refl _⟩
    exact ⟨i, hi.symm⟩

lemma small_mem (x : U) : Small.{0} {y | Mem y x} := by
  induction x using Quotient.inductionOn with
  | _ x =>
  rcases x with a | ⟨ι, f⟩
  · have : {y | Mem y (Quotient.mk stp (.atom a))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun y => atom_empty (y := mkAt a) trivial
    rw [this]; infer_instance
  · let F : ι → U := fun i => Quotient.mk stp (f i)
    have hsm : Small.{0} (Set.range F) := small_range F
    have : {y | Mem y (Quotient.mk stp (.set ι f))} ⊆ Set.range F := by
      intro y hy
      induction y using Quotient.inductionOn with
      | _ y =>
      obtain ⟨i, hi⟩ := hy
      exact ⟨i, (Quotient.sound hi).symm⟩
    exact small_subset this

lemma exists_set (S : Set U) [Small.{0} S] : ∃ x : U, ¬ IsAt x ∧ ∀ y, Mem y x ↔ y ∈ S := by
  let e := equivShrink.{0} S
  refine ⟨Quotient.mk stp (.set (Shrink.{0} S) fun i => Quotient.out (e.symm i : U)), fun h => h, ?_⟩
  intro y
  induction y using Quotient.inductionOn with
  | _ y =>
  constructor
  · rintro ⟨i, hi⟩
    have : (Quotient.mk stp y : U) = (e.symm i : U) := by
      rw [← Quotient.out_eq (e.symm i : U)]
      exact Quotient.sound hi
    rw [this]; exact (e.symm i).2
  · intro hy
    refine ⟨e ⟨_, hy⟩, ?_⟩
    have h1 : ((e.symm (e ⟨_, hy⟩)) : U) = Quotient.mk stp y := congrArg Subtype.val (e.symm_apply_apply _)
    exact Quotient.exact (h1.symm.trans (Quotient.out_eq (s := stp) _).symm)

lemma mem_wf : WellFounded Mem := by
  constructor
  intro x
  induction x using Quotient.inductionOn with
  | _ x =>
  induction x with
  | atom a => exact ⟨_, fun y hy => absurd hy (atom_empty (y := mkAt a) trivial)⟩
  | set ι f ih =>
    refine ⟨_, fun y hy => ?_⟩
    induction y using Quotient.inductionOn with
    | _ y =>
    obtain ⟨i, hi⟩ := hy
    have : (Quotient.mk stp y : U) = Quotient.mk stp (f i) := Quotient.sound hi
    rw [this]; exact ih i

/-! ### The group action -/

def actP (g : I → Bool) : Pre → Pre
  | .atom a => .atom (a.1, xor a.2 (g a.1))
  | .set ι f => .set ι fun i => actP g (f i)

lemma actP_congr (g : I → Bool) {x : Pre} : ∀ {y : Pre}, Eqv x y → Eqv (actP g x) (actP g y) := by
  induction x with
  | atom a =>
    rintro (b | ⟨κ, k⟩) h
    · have : a = b := h
      subst this; exact Eqv.refl _
    · exact h.elim
  | set ι f ih =>
    rintro (b | ⟨κ, k⟩) h
    · exact h.elim
    · exact ⟨fun i => (h.1 i).imp fun j hj => ih i hj, fun j => (h.2 j).imp fun i hi => ih i hi⟩

def act (g : I → Bool) (x : U) : U :=
  Quotient.liftOn x (fun p => (Quotient.mk stp (actP g p) : U)) fun _ _ h => Quotient.sound (actP_congr g h)

lemma actP_actP (g h : I → Bool) (x : Pre) : actP g (actP h x) = actP h (actP g x) := by
  induction x with
  | atom a => simp [actP, Bool.xor_comm (h a.1)]
  | set ι f ih => simp only [actP, ih]

lemma actP_inv (g : I → Bool) (x : Pre) : actP g (actP g x) = x := by
  induction x with
  | atom a => simp [actP]
  | set ι f ih => simp only [actP, ih]

lemma act_comm (g h : I → Bool) (x : U) : act g (act h x) = act h (act g x) := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk stp) (actP_actP g h x)

lemma act_inv (g : I → Bool) (x : U) : act g (act g x) = x := by
  induction x using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk stp) (actP_inv g x)

lemma act_mkAt (g : I → Bool) (a : I × Bool) : act g (mkAt a) = mkAt (a.1, xor a.2 (g a.1)) := rfl

lemma act_mem' (g : I → Bool) {x y : U} (h : Mem x y) : Mem (act g x) (act g y) := by
  induction x using Quotient.inductionOn with
  | _ x =>
  induction y using Quotient.inductionOn with
  | _ y =>
  rcases y with a | ⟨ι, f⟩
  · exact h.elim
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, actP_congr g hi⟩

lemma act_mem (g : I → Bool) (x y : U) : Mem (act g x) (act g y) ↔ Mem x y := by
  refine ⟨fun h => ?_, act_mem' g⟩
  have := act_mem' g h
  rwa [act_inv, act_inv] at this

lemma act_isAt (g : I → Bool) (x : U) : IsAt (act g x) ↔ IsAt x := by
  have : ∀ x, IsAt x → IsAt (act g x) := by
    intro x hx
    obtain ⟨a, rfl⟩ := (isAt_iff x).mp hx
    exact (isAt_iff _).mpr ⟨_, act_mkAt g a⟩
  refine ⟨fun h => ?_, this x⟩
  have := this _ h
  rwa [act_inv] at this

/-! ### Hereditarily symmetric sets -/

def Sym (x : U) : Prop := ∃ A : Set I, A.Countable ∧ ∀ g : I → Bool, (∀ i ∈ A, g i = false) → act g x = x

inductive HS : U → Prop
  | intro (x : U) : Sym x → (∀ y, Mem y x → HS y) → HS x

lemma HS.sym {x : U} (h : HS x) : Sym x := by cases h; assumption

lemma HS.mem {x y : U} (h : HS x) (hy : Mem y x) : HS y := by
  cases h with
  | intro _ _ h => exact h y hy

lemma HS.act {x : U} (h : HS x) (g : I → Bool) : HS (act g x) := by
  induction h with
  | intro x hs _ ih =>
    refine HS.intro _ ?_ fun y hy => ?_
    · obtain ⟨A, hA, hf⟩ := hs
      exact ⟨A, hA, fun k hk => by rw [act_comm, hf k hk]⟩
    · have h1 : Mem (P453634.act g y) x := by
        rw [← act_mem g, act_inv]; exact hy
      have := ih _ h1
      rwa [act_inv] at this

/-- The model. -/
def M : Type 1 := {x : U // HS x}

def E (x y : M) : Prop := Mem x.1 y.1

def At (x : M) : Prop := IsAt x.1

def actM (g : I → Bool) (x : M) : M := ⟨act g x.1, x.2.act g⟩

lemma actM_inv (g : I → Bool) (x : M) : actM g (actM g x) = x := Subtype.ext (act_inv g x.1)

lemma actM_E (g : I → Bool) (x y : M) : E (actM g x) (actM g y) ↔ E x y := act_mem g x.1 y.1

lemma actM_At (g : I → Bool) (x : M) : At (actM g x) ↔ At x := act_isAt g x.1

/-- A countable support. -/
lemma supp (x : M) : ∃ A : Set I, A.Countable ∧ ∀ g : I → Bool, (∀ i ∈ A, g i = false) → actM g x = x := by
  obtain ⟨A, hA, h⟩ := x.2.sym
  exact ⟨A, hA, fun g hg => Subtype.ext (h g hg)⟩

lemma ext_M {x y : M} (hx : ¬ At x) (hy : ¬ At y) (h : ∀ z, E z x ↔ E z y) : x = y := by
  refine Subtype.ext (ext_U hx hy fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
  · exact (h ⟨z, x.2.mem hz⟩).mp hz
  · exact (h ⟨z, y.2.mem hz⟩).mpr hz

lemma notAt {x y : M} (h : E x y) : ¬ At y := fun hy => atom_empty hy h

/-- The inclusion of the model. -/
def val (x : M) : U := x.1

/-- Small symmetric classes are sets of the model. -/
lemma comp (S : Set M) [hS : Small.{0} S] (A : Set I) (hA : A.Countable)
    (h : ∀ g : I → Bool, (∀ i ∈ A, g i = false) → ∀ x ∈ S, actM g x ∈ S) :
    ∃ z : M, ¬ At z ∧ ∀ w, E w z ↔ w ∈ S := by
  have : Small.{0} (val '' S) := small_image _ _
  obtain ⟨z, hz, hm⟩ := exists_set (val '' S)
  have hs : HS z := by
    refine HS.intro _ ⟨A, hA, fun g hg => ?_⟩ fun y hy => ?_
    · refine ext_U ((act_isAt g z).not.mpr hz) hz fun y => ?_
      have key : ∀ y, y ∈ val '' S → act g y ∈ val '' S := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨actM g x, h g hg x hx, rfl⟩
      rw [← act_mem g, act_inv, hm, hm]
      refine ⟨fun hy => ?_, key y⟩
      have := key _ hy
      rwa [act_inv] at this
    · obtain ⟨x, -, rfl⟩ := (hm y).mp hy
      exact x.2
  refine ⟨⟨z, hs⟩, hz, fun w => ?_⟩
  change Mem w.1 z ↔ _
  rw [hm]
  constructor
  · rintro ⟨x, hx, hxw⟩
    rwa [← Subtype.ext hxw]
  · exact fun hw => ⟨w, hw, rfl⟩

lemma small_E (x : M) : Small.{0} {y | E y x} := by
  have := small_mem x.1
  exact small_of_injective (f := fun y : {y | E y x} => (⟨y.1.1, y.2⟩ : {y | Mem y x.1}))
    fun y y' h => Subtype.ext (Subtype.ext (congrArg (fun z => z.1) h))

/-- Countable subsets of the model belong to the model. -/
lemma comp_seq (s : ℕ → M) : ∃ z : M, ¬ At z ∧ ∀ w, E w z ↔ ∃ n, s n = w := by
  choose A hA hf using supp
  obtain ⟨z, hz, h⟩ := comp (Set.range s) (⋃ n, A (s n)) (Set.countable_iUnion fun n => hA _) (by
    rintro g hg _ ⟨n, rfl⟩
    rw [hf (s n) g fun i hi => hg i (Set.mem_iUnion.mpr ⟨n, hi⟩)]
    exact ⟨n, rfl⟩)
  exact ⟨z, hz, h⟩

lemma upair (x y : M) : ∃ z, IsUpair E z x y := by
  obtain ⟨z, -, h⟩ := comp_seq fun n => if n = 0 then x else y
  refine ⟨z, fun w => (h w).trans ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    by_cases hn : n = 0 <;> simp [hn]
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

lemma upair_unique {z z' x y : M} (h : IsUpair E z x y) (h' : IsUpair E z' x y) : z = z' :=
  ext_M (notAt ((h x).mpr (Or.inl rfl))) (notAt ((h' x).mpr (Or.inl rfl))) fun w => (h w).trans (h' w).symm

lemma pair (x y : M) : ∃ p, IsPair E p x y := by
  obtain ⟨s, hs⟩ := upair x x
  obtain ⟨d, hd⟩ := upair x y
  obtain ⟨p, hp⟩ := upair s d
  exact ⟨p, s, d, hs, hd, hp⟩

lemma pair_unique {p p' x y : M} (h : IsPair E p x y) (h' : IsPair E p' x y) : p = p' := by
  obtain ⟨s, d, hs, hd, hp⟩ := h
  obtain ⟨s', d', hs', hd', hp'⟩ := h'
  rw [← upair_unique hs hs', ← upair_unique hd hd'] at hp'
  exact upair_unique hp hp'

lemma pair_inj {p x y x' y' : M} (h : IsPair E p x y) (h' : IsPair E p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, d, hs, hd, hp⟩ := h
  obtain ⟨s', d', hs', hd', hp'⟩ := h'
  have hx : x = x' := by
    rcases (hp' s).mp ((hp s).mpr (Or.inl rfl)) with h | h
    · subst h
      rcases (hs' x).mp ((hs x).mpr (Or.inl rfl)) with h | h <;> exact h
    · subst h
      rcases (hs x').mp ((hd' x').mpr (Or.inl rfl)) with h | h <;> exact h.symm
  subst hx
  refine ⟨rfl, ?_⟩
  rw [← upair_unique hs hs'] at hp'
  have h1 : y = x ∨ y = y' := by
    rcases (hp' d).mp ((hp d).mpr (Or.inr rfl)) with h | h
    · subst h
      rcases (hs y).mp ((hd y).mpr (Or.inr rfl)) with h | h <;> exact Or.inl h
    · subst h
      exact (hd' y).mp ((hd y).mpr (Or.inr rfl))
  have h2 : y' = x ∨ y' = y := by
    rcases (hp d').mp ((hp' d').mpr (Or.inr rfl)) with h | h
    · subst h
      rcases (hs y').mp ((hd' y').mpr (Or.inr rfl)) with h | h <;> exact Or.inl h
    · subst h
      exact (hd y').mp ((hd' y').mpr (Or.inr rfl))
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · rw [h1, h2]
    · exact h2.symm
  · exact h1

/-! ### Natural numbers of the model -/

lemma succ_exists (x : M) : ∃ y, ¬ At y ∧ IsSucc E y x := by
  obtain ⟨A, hA, hf⟩ := supp x
  have := small_E x
  have : Small.{0} (insert x {y | E y x} : Set M) := small_insert _ _
  obtain ⟨z, hz, h⟩ := comp (insert x {y | E y x}) A hA (by
    rintro g hg y (rfl | hy)
    · left; exact hf g hg
    · right
      change E _ _
      rw [← hf g hg, actM_E]; exact hy)
  exact ⟨z, hz, fun w => (h w).trans or_comm⟩

lemma emp_exists : ∃ e : M, IsEmp E At e := by
  obtain ⟨z, hz, h⟩ := comp (∅ : Set M) ∅ Set.countable_empty (by simp)
  exact ⟨z, hz, fun w hw => (h w).mp hw⟩

/-- The numerals. -/
noncomputable def num : ℕ → M
  | 0 => emp_exists.choose
  | n + 1 => (succ_exists (num n)).choose

lemma num_zero : IsEmp E At (num 0) := emp_exists.choose_spec

lemma num_succ (n : ℕ) : IsSucc E (num (n + 1)) (num n) := (succ_exists (num n)).choose_spec.2

lemma succ_unique {x y y' : M} (h : IsSucc E y x) (h' : IsSucc E y' x) : y = y' :=
  ext_M (notAt ((h x).mpr (Or.inr rfl))) (notAt ((h' x).mpr (Or.inr rfl))) fun w => (h w).trans (h' w).symm

lemma emp_unique {e e' : M} (h : IsEmp E At e) (h' : IsEmp E At e') : e = e' :=
  ext_M h.1 h'.1 fun z => ⟨fun hz => absurd hz (h.2 z), fun hz => absurd hz (h'.2 z)⟩

lemma E_wf : WellFounded E := InvImage.wf (fun x : M => x.1) mem_wf

lemma E_irrefl (x : M) : ¬ E x x := fun h => E_wf.asymmetric _ _ h h

lemma num_lt {m n : ℕ} (h : m < n) : E (num m) (num n) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rw [num_succ n]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · exact Or.inl (ih h)
    · exact Or.inr rfl

lemma num_inj {m n : ℕ} (h : num m = num n) : m = n := by
  rcases lt_trichotomy m n with hl | hl | hl
  · exact absurd (h ▸ num_lt hl) (E_irrefl _)
  · exact hl
  · exact absurd (h ▸ num_lt hl) (E_irrefl _)

lemma num_ind {w : M} (h : IsInd E At w) (n : ℕ) : E (num n) w := by
  induction n with
  | zero =>
    obtain ⟨e, he, hw⟩ := h.1
    rwa [emp_unique num_zero he]
  | succ n ih =>
    obtain ⟨y, hy, hw⟩ := h.2 _ ih
    rwa [succ_unique (num_succ n) hy]

lemma omega_exists : ∃ w : M, IsOmega E At w := by
  obtain ⟨w, -, h⟩ := comp_seq num
  refine ⟨w, ⟨⟨num 0, num_zero, (h _).mpr ⟨0, rfl⟩⟩, fun x hx => ?_⟩, fun w' hw' x hx => ?_⟩
  · obtain ⟨n, rfl⟩ := (h x).mp hx
    exact ⟨num (n + 1), num_succ n, (h _).mpr ⟨n + 1, rfl⟩⟩
  · obtain ⟨n, rfl⟩ := (h x).mp hx
    exact num_ind hw' n

lemma omega_mem {w : M} (hw : IsOmega E At w) (x : M) : E x w ↔ ∃ n, x = num n := by
  constructor
  · intro hx
    obtain ⟨w', -, h⟩ := comp_seq num
    have hi : IsInd E At w' := by
      refine ⟨⟨num 0, num_zero, (h _).mpr ⟨0, rfl⟩⟩, fun x hx => ?_⟩
      obtain ⟨n, rfl⟩ := (h x).mp hx
      exact ⟨num (n + 1), num_succ n, (h _).mpr ⟨n + 1, rfl⟩⟩
    obtain ⟨n, hn⟩ := (h x).mp (hw.2 w' hi x hx)
    exact ⟨n, hn.symm⟩
  · rintro ⟨n, rfl⟩
    exact num_ind hw.1 n

/-- Every sequence of elements of the model is a function of the model. -/
lemma seq_fun (s : ℕ → M) : ∃ f : M, ∀ x y, App E f x y ↔ ∃ n, x = num n ∧ y = s n := by
  choose p hp using fun n => pair (num n) (s n)
  obtain ⟨f, -, hf⟩ := comp_seq p
  refine ⟨f, fun x y => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hqf⟩
    obtain ⟨n, rfl⟩ := (hf q).mp hqf
    exact ⟨n, pair_inj hq (hp n)⟩
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨p n, hp n, (hf _).mpr ⟨n, rfl⟩⟩

lemma seq_unique {s : ℕ → M} {f : M} (hf : ∀ x y, App E f x y ↔ ∃ n, x = num n ∧ y = s n) (n : ℕ) (y : M) :
    App E f (num n) y ↔ y = s n := by
  rw [hf]
  constructor
  · rintro ⟨m, h1, h2⟩
    rw [num_inj h1]; exact h2
  · exact fun h => ⟨n, rfl, h⟩

lemma dc : DC E At := by
  intro a r ⟨x0, hx0⟩ hr
  have : Nonempty M := ⟨x0⟩
  choose! nx h1 h2 using hr
  let s : ℕ → M := fun n => nx^[n] x0
  have hs : ∀ n, E (s n) a := by
    intro n
    induction n with
    | zero => exact hx0
    | succ n ih =>
      have : s (n + 1) = nx (s n) := Function.iterate_succ_apply' _ _ _
      rw [this]; exact h1 _ ih
  obtain ⟨w, hw⟩ := omega_exists
  obtain ⟨f, hf⟩ := seq_fun s
  refine ⟨w, f, hw, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨n, rfl⟩ := (omega_mem hw n).mp hn
    exact ⟨s n, (seq_unique hf n _).mpr rfl, fun y hy => (seq_unique hf n y).mp hy⟩
  · intro n x h
    obtain ⟨n, rfl, rfl⟩ := (hf _ _).mp h
    exact ⟨(omega_mem hw _).mpr ⟨n, rfl⟩, hs n⟩
  · intro n m x y hn hm hx hy
    obtain ⟨n, rfl⟩ := (omega_mem hw n).mp hn
    rw [succ_unique hm (num_succ n)] at hy
    rw [(seq_unique hf _ _).mp hx, (seq_unique hf _ _).mp hy]
    have : s (n + 1) = nx (s n) := Function.iterate_succ_apply' _ _ _
    rw [this]; exact h2 _ (hs n)

lemma cc : CountableChoice E At := by
  intro w F hw hF hne
  have h1 : ∀ n, ∃ x, ∀ X, App E F (num n) X → E x X := by
    intro n
    have hn : E (num n) w := (omega_mem hw _).mpr ⟨n, rfl⟩
    obtain ⟨X, hX, hu⟩ := hF _ hn
    obtain ⟨x, hx⟩ := hne _ X hn hX
    exact ⟨x, fun X' hX' => by rw [hu X' hX']; exact hx⟩
  choose s hs using h1
  obtain ⟨g, hg⟩ := seq_fun s
  refine ⟨g, ?_, ?_⟩
  · intro n hn
    obtain ⟨n, rfl⟩ := (omega_mem hw n).mp hn
    exact ⟨s n, (seq_unique hg n _).mpr rfl, fun y hy => (seq_unique hg n y).mp hy⟩
  · intro n X x hn hX hx
    obtain ⟨n, rfl⟩ := (omega_mem hw n).mp hn
    rw [(seq_unique hg n x).mp hx]
    exact hs n X hX

/-! ### Failure of choice -/

lemma HS_atom (a : I × Bool) : HS (mkAt a) := by
  refine HS.intro _ ⟨{a.1}, Set.countable_singleton _, fun g hg => ?_⟩
    fun y hy => absurd hy (atom_empty (y := mkAt a) trivial)
  rw [act_mkAt, hg a.1 rfl, Bool.xor_false]

def atm (a : I × Bool) : M := ⟨mkAt a, HS_atom a⟩

lemma atm_inj {a b : I × Bool} (h : atm a = atm b) : a = b := mkAt_inj (congrArg (fun z => z.1) h)

lemma act_atm (g : I → Bool) (a : I × Bool) : actM g (atm a) = atm (a.1, xor a.2 (g a.1)) := rfl

lemma noAC : ¬ ChoiceForPairs E := by
  intro h
  choose q hq using fun i : I => upair (atm (i, false)) (atm (i, true))
  have hq' : ∀ i b, E (atm (i, b)) (q i) := by
    intro i b
    rw [hq i]
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hq2 : ∀ i x, E x (q i) → ∃ b, x = atm (i, b) := by
    intro i x hx
    rcases (hq i x).mp hx with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have hfix : ∀ g i, actM g (q i) = q i := by
    intro g i
    refine ext_M ((actM_At g _).not.mpr (notAt (hq' i true))) (notAt (hq' i true)) fun z => ?_
    have key : ∀ z, E z (q i) → E (actM g z) (q i) := by
      intro z hz
      obtain ⟨b, rfl⟩ := hq2 i z hz
      rw [act_atm]; exact hq' i _
    rw [← actM_E g, actM_inv]
    refine ⟨fun hz => ?_, key z⟩
    have := key _ hz
    rwa [actM_inv] at this
  obtain ⟨P, -, hP⟩ := comp (Set.range q) ∅ Set.countable_empty (by
    rintro g - _ ⟨i, rfl⟩
    rw [hfix]; exact ⟨i, rfl⟩)
  obtain ⟨C, hC⟩ := h P (by
    intro p hp
    obtain ⟨i, rfl⟩ := (hP p).mp hp
    exact ⟨_, _, fun h => absurd (congrArg Prod.snd (atm_inj h)) (by simp), hq i⟩) (by
    intro p p' z hp hp' hz hz'
    obtain ⟨i, rfl⟩ := (hP p).mp hp
    obtain ⟨j, rfl⟩ := (hP p').mp hp'
    obtain ⟨b, rfl⟩ := hq2 i z hz
    obtain ⟨b', hb'⟩ := hq2 j _ hz'
    have : i = j := congrArg Prod.fst (atm_inj hb')
    rw [this])
  obtain ⟨A, hA, hf⟩ := supp C
  obtain ⟨i, hi⟩ : ∃ i, i ∉ A := by
    by_contra hcon
    push Not at hcon
    have h1 : (Set.univ : Set I).Countable := hA.mono fun i _ => hcon i
    have h2 : Countable I := Set.countable_univ_iff.mp h1
    exact absurd h2 (by
      rw [← Cardinal.mk_le_aleph0_iff]
      simp only [Cardinal.mk_pi, Cardinal.mk_bool, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mk_nat]
      exact not_le_of_gt (Cardinal.cantor _))
  classical
  let g : I → Bool := fun j => decide (j = i)
  have hg : actM g C = C := hf g fun j hj => decide_eq_false fun h => hi (h ▸ hj)
  obtain ⟨x, ⟨hxC, hxq⟩, hu⟩ := hC (q i) ((hP _).mpr ⟨i, rfl⟩)
  obtain ⟨b, rfl⟩ := hq2 i x hxq
  have h1 : E (actM g (atm (i, b))) C := by
    rw [← hg, actM_E]; exact hxC
  have h2 := hu _ ⟨h1, by rw [act_atm]; exact hq' i _⟩
  have h3 := congrArg Prod.snd (atm_inj ((act_atm g (i, b)).symm.trans h2))
  have h4 : g i = true := decide_eq_true rfl
  simp only [h4] at h3
  cases b <;> simp at h3

/-! ### The axioms of ZFA -/

lemma sat_act (g : I → Bool) (p : Fm) : ∀ v : ℕ → M, Sat E At p (fun n => actM g (v n)) ↔ Sat E At p v := by
  have hinj : Function.Injective (actM g) := fun x y h => by
    rw [← actM_inv g x, h, actM_inv]
  have hup : ∀ (v : ℕ → M) (i : ℕ) (x : M),
      Function.update (fun n => actM g (v n)) i (actM g x) = fun n => actM g (Function.update v i x n) := by
    intro v i x
    funext n
    by_cases h : n = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  induction p with
  | mem i j => exact fun v => actM_E g _ _
  | eq i j => exact fun v => hinj.eq_iff
  | atom i => exact fun v => actM_At g _
  | neg p ih => exact fun v => not_congr (ih v)
  | and p q ih1 ih2 => exact fun v => and_congr (ih1 v) (ih2 v)
  | all i p ih =>
    intro v
    constructor
    · intro h x
      rw [← ih, ← hup]; exact h _
    · intro h x
      have := h (actM g x)
      rw [← ih, ← hup, actM_inv] at this
      exact this

lemma sat_fix {g : I → Bool} {v : ℕ → M} (hv : ∀ n, actM g (v n) = v n) (p : Fm) (i : ℕ) (x : M) :
    Sat E At p (Function.update v i (actM g x)) ↔ Sat E At p (Function.update v i x) := by
  rw [← sat_act g p (Function.update v i x)]
  have : Function.update v i (actM g x) = fun n => actM g (Function.update v i x n) := by
    funext n
    by_cases h : n = i
    · subst h; simp
    · simp [Function.update_of_ne h, hv]
  rw [this]

lemma supp_seq (v : ℕ → M) (x : M) : ∃ A : Set I, A.Countable ∧ ∀ g : I → Bool, (∀ i ∈ A, g i = false) →
    (∀ n, actM g (v n) = v n) ∧ actM g x = x := by
  choose A hA hf using supp
  refine ⟨A x ∪ ⋃ n, A (v n), (hA x).union (Set.countable_iUnion fun n => hA _), fun g hg => ⟨?_, ?_⟩⟩
  · exact fun n => hf _ g fun i hi => hg i (Or.inr (Set.mem_iUnion.mpr ⟨n, hi⟩))
  · exact hf _ g fun i hi => hg i (Or.inl hi)

lemma zfa : IsZFA E At where
  atoms := fun a ha x => atom_empty ha
  atomSet := by
    have hs : {x : M | At x} = Set.range atm := by
      ext x
      constructor
      · intro hx
        obtain ⟨a, ha⟩ := (isAt_iff x.1).mp hx
        exact ⟨a, Subtype.ext ha.symm⟩
      · rintro ⟨a, rfl⟩
        exact (isAt_iff _).mpr ⟨a, rfl⟩
    have : Small.{0} {x : M | At x} := by rw [hs]; exact small_range _
    obtain ⟨z, -, h⟩ := comp {x : M | At x} ∅ Set.countable_empty fun g _ x hx => (actM_At g x).mpr hx
    exact ⟨z, h⟩
  ext := fun x y hx hy h => ext_M hx hy h
  pairing := upair
  union := by
    intro x
    obtain ⟨A, hA, hf⟩ := supp x
    have := small_E x
    have : ∀ y : {y | E y x}, Small.{0} {w | E w y.1} := fun y => small_E y.1
    have hs : {w | ∃ y, E y x ∧ E w y} = ⋃ y : {y | E y x}, {w | E w y.1} := by
      ext w; simp
    have : Small.{0} {w | ∃ y, E y x ∧ E w y} := by rw [hs]; exact small_iUnion _
    exact comp {w | ∃ y, E y x ∧ E w y} A hA (by
      rintro g hg w ⟨y, h1, h2⟩
      refine ⟨actM g y, ?_, (actM_E g _ _).mpr h2⟩
      rw [← hf g hg, actM_E]; exact h1)
  power := by
    intro x
    obtain ⟨A, hA, hf⟩ := supp x
    have := small_E x
    have : Small.{0} {w | ¬ At w ∧ ∀ z, E z w → E z x} := by
      refine small_of_injective (β := Set {y | E y x})
        (f := fun w : {w | ¬ At w ∧ ∀ z, E z w → E z x} => {y : {y | E y x} | E y.1 w.1}) ?_
      intro w w' h
      refine Subtype.ext (ext_M w.2.1 w'.2.1 fun z => ⟨fun hz => ?_, fun hz => ?_⟩)
      · exact (Set.ext_iff.mp h ⟨z, w.2.2 z hz⟩).mp hz
      · exact (Set.ext_iff.mp h ⟨z, w'.2.2 z hz⟩).mpr hz
    exact comp {w | ¬ At w ∧ ∀ z, E z w → E z x} A hA (by
      rintro g hg w ⟨h1, h2⟩
      refine ⟨(actM_At g w).not.mpr h1, fun z hz => ?_⟩
      rw [← actM_inv g z, actM_E] at hz
      have := h2 _ hz
      rwa [← actM_E g, actM_inv, hf g hg] at this)
  infinity := by
    obtain ⟨w, hw⟩ := omega_exists
    exact ⟨w, hw.1⟩
  foundation := by
    rintro x ⟨y, hy⟩
    obtain ⟨m, hm, h⟩ := E_wf.has_min {y | E y x} ⟨y, hy⟩
    exact ⟨m, hm, fun z hz => h z hz⟩
  separation := by
    intro p v x
    obtain ⟨A, hA, hf⟩ := supp_seq v x
    have := small_E x
    have hsub : {z | E z x ∧ Sat E At p (Function.update v 0 z)} ⊆ {z | E z x} := fun z hz => hz.1
    have : Small.{0} {z | E z x ∧ Sat E At p (Function.update v 0 z)} := small_subset hsub
    exact comp {z | E z x ∧ Sat E At p (Function.update v 0 z)} A hA (by
      rintro g hg z ⟨h1, h2⟩
      refine ⟨?_, (sat_fix (hf g hg).1 p 0 z).mpr h2⟩
      rw [← (hf g hg).2, actM_E]; exact h1)
  replacement := by
    intro p v x hx
    obtain ⟨A, hA, hf⟩ := supp_seq v x
    have := small_E x
    let S : Set M := {w | ∃ z, E z x ∧ Sat E At p (Function.update (Function.update v 0 z) 1 w)}
    have : Small.{0} S := by
      have : S ⊆ Set.range fun z : {z | E z x} => (hx z.1 z.2).choose := by
        rintro w ⟨z, hz, hw⟩
        exact ⟨⟨z, hz⟩, ((hx z hz).choose_spec.2 w hw).symm⟩
      exact small_subset this
    exact comp S A hA (by
      rintro g hg w ⟨z, h1, h2⟩
      refine ⟨actM g z, ?_, ?_⟩
      · rw [← (hf g hg).2, actM_E]; exact h1
      · have hv := (hf g hg).1
        rw [← sat_act g p] at h2
        have : (fun n => actM g (Function.update (Function.update v 0 z) 1 w n)) =
            Function.update (Function.update v 0 (actM g z)) 1 (actM g w) := by
          funext n
          by_cases h : n = 1
          · subst h; simp
          · by_cases h0 : n = 0
            · subst h0; simp
            · simp [Function.update_of_ne h, Function.update_of_ne h0, hv]
        rwa [this] at h2)

end P453634

theorem OMA.solution : type_of% @OMA.S_mo_453634.main :=
  ⟨P453634.M, P453634.E, P453634.At, P453634.zfa, P453634.dc, P453634.cc, P453634.noAC⟩
